import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s40878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 10671579287) (lf 126450951569419) (lf 10671579287) (lf 10671579287)) (node (lf 14564335813) (lf 8855392020763685584954) (lf 14564335813) (lf 14564335813)) (node (lf 123710025113761) (lf 7969714092754625363980) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9740061023700435124228) (lf 3375481) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 819750800901554310) (lf 1080983764853276696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 1080981566367072342) (lf 6375989323) (lf 6375989323)) (node (lf 61030076604459) (lf 999900283084193824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 105562176487464) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 1008892086491807772) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510599237781) (lf 1103472078725873686) (lf 121510599237781) (lf 121510599237781)) (lf 7986798679)) (node (node (lf 48929945329673) (lf 102263910498362) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732417495893935505438) (lf 123153356161064) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1558295504352788506) (lf 1103500669115629636) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244315))) (node (node (node (lf 1335429) (lf 3227993) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 3489988632) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 963875881427320896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15369789635) (lf 7969687075554907602964) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000833945388945089052676) (lf 9060024344) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747488291) (lf 837755296490520604) (lf 32438747488291) (lf 32438747488291)) (node (lf 62128917192783) (lf 125352379498596) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 1071957877524906022) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 9060679720) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 126450682724392) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 1103492970118201376) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2015470)) (node (node (lf 120409073885339) (lf 1080976068271767563) (lf 120409073885339) (lf 120409073885339)) (node (lf 6644359235) (lf 963875879145439284) (lf 6644359235) (lf 6644359235)) (node (lf 14832853149) (lf 5903624711100845686792) (lf 14832853149) (lf 14832853149)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 123151745187864) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 8486529206778466173004) (lf 44535388872717) (lf 44535388872717)) (node (lf 1099008066820014244) (lf 972878684514615316) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 647199) (lf 125351036649483) (lf 647199) (lf 647199)) (node (lf 15906250893) (lf 1026906483658752028) (lf 15906250893) (lf 15906250893)) (node (lf 132506252353741) (lf 1103492968507588616) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792661942320) (lf 972891881070067792) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 954848892909928580) (lf 126450682724363) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 1035930175722176552) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1103478676869480486) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 18143888187405) (lf 1008923970718318599) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565911115702276) (lf 117655797940276) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 12913153249393756454942) (lf 828753600028393480) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 112158239719448) (lf 15369281699) (lf 15369281699)) (node (lf 121510062301325) (lf 8486529211176512684116) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071983720075411622) (lf 7674755344256643710998) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695919) (lf 954848891969896476) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 8412580074508629049372) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1103500665357533196) (lf 14698586323) (lf 14698586323)) (lf 2007267)) (node (node (lf 118208171532435) (lf 100064618807350) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550815898) (lf 1008922871206674472) (lf 12550815898) (lf 12550815898)) (node (lf 66526426865689) (lf 1103496269726875696) (lf 66526426865689) (lf 66526426865689)) (lf 3178773)) (node (node (lf 990878240020267148) (lf 1080983764853276683) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 7896161326730020814902) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 14967038111) (lf 666609714825691148) (lf 14967038111) (lf 14967038111)) (lf 3211591)))) (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 131948912394251) (lf 1318945) (lf 1318945)) (node (lf 118761216065732) (lf 981886981401952314) (lf 118761216065732) (lf 118761216065732)) (node (lf 123709622460577) (lf 7453250294686092181516) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 79174032212100) (lf 3506553) (lf 79174032212100) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 123152416636952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 1035947769116541018) (lf 7449862223) (lf 7449862223)) (node (lf 1630361895557480490) (lf 7453250307880231714852) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879587985) (lf 116557561364520) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 8855473069064303984668) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406036) (lf 1103489670912180246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023639)) (node (node (lf 10330573015638421438472) (lf 981890281211904064) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356162593) (lf 1080990361923141672) (lf 35738356162593) (lf 35738356162593)) (node (lf 121510733373595) (lf 1103500669249847366) (lf 121510733373595) (lf 121510733373595)) (lf 3211553))) (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 123708011454623) (lf 116553870016536) (lf 123708011454623) (lf 123708011454623)) (node (lf 120410416455883) (lf 8855464081656258527296) (lf 120410416455883) (lf 120410416455883)) (node (lf 1035953273856082082) (lf 7453205263087864905748) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112710479126669) (lf 102263641554968) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550791339) (lf 1008892084880736284) (lf 12550791339) (lf 12550791339)) (node (lf 101553901350691461298487312) (lf 131949449314410) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194343) (lf 909828291610361904) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 102263909990452) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 954863182198259752) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748119) (lf 1103473179177041956) (lf 119311441748119) (lf 119311441748119)) (lf 3162371)) (node (node (lf 120409073868947) (lf 1008922871206674443) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 105560230330420) (lf 15235326147) (lf 15235326147)) (node (lf 14832804045) (lf 828743704423596040) (lf 14832804045) (lf 14832804045)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 963870381587218456) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920055308) (lf 1035940072535146572) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 6912794663) (lf 7674755343157132083220) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187975) (lf 131950455947288) (lf 1187975) (lf 1187975)) (node (lf 129754184630412) (lf 85769960456220) (lf 129754184630412) (lf 129754184630412)) (node (lf 15101206673) (lf 1103512759717183496) (lf 15101206673) (lf 15101206673)) (lf 132507057660081)) (node (node (lf 116558702747780) (lf 131950724382772) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076626847213796245654) (lf 918839882200645672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1103490771497566246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178765)) (node (node (lf 88521223397525) (lf 1035945571099918422) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 125351439925300) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025195727) (lf 909828288926007304) (lf 123710025195727) (lf 123710025195727)) (lf 3211583))) (node (node (node (lf 188423) (lf 3260783) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 1026937269984591896) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132676) (lf 1035944470581657684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121016421) (lf 828753601236353050) (lf 8121016421) (lf 8121016421))) (node (node (lf 2214731789) (lf 1026906483658555403) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 8412634117704157593628) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 1103466581033435156) (lf 14430134467) (lf 14430134467)) (lf 2023635)) (node (node (lf 963857191810515078) (lf 954865384644313146) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 532539) (lf 116556286296104) (lf 532539) (lf 532539)) (node (lf 12691900407449987498008) (lf 16443179070) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3326229)) (node (node (lf 2214846487) (lf 1026943867054456843) (lf 2214846487) (lf 2214846487)) (node (lf 14430036163) (lf 963870383869182006) (lf 14430036163) (lf 14430036163)) (node (lf 53332690018337) (lf 7674512144379207122956) (lf 53332690018337) (lf 53332690018337)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 53328528777241) (lf 85764591550488) (lf 53328528777241) (lf 53328528777241)) (node (lf 118761216065672) (lf 8855464078357723643962) (lf 118761216065672) (lf 118761216065672)) (node (lf 1013431976446263456) (lf 936849886958714892) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 352267) (lf 3416479) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 1080989262411497496) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 8855464099248444571744) (lf 16040730831) (lf 16040730831)) (node (lf 15906676941) (lf 828759099599880230) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 123151745089543) (lf 1204243) (lf 1204243)) (node (lf 16174817457) (lf 100059182432296) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 1103500666297057306) (lf 1761367) (lf 1761367)) (lf 16577650871)) (node (node (lf 85232590831888008332066826) (lf 1035933474257109003) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953518256) (lf 131949449314344) (lf 12953518256) (lf 12953518256)) (node (lf 999920078253867210) (lf 1103500669518282826) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 123708011454609) (lf 125351036780568) (lf 123708011454609) (lf 123708011454609)) (node (lf 927853687049044106) (lf 105561170198592) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130307497681093) (lf 828752501322055700) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 13758472325) (lf 116557292929048) (lf 13758472325) (lf 13758472325)) (node (lf 11879669925) (lf 85769960357916) (lf 11879669925) (lf 11879669925)) (node (lf 123709085573325) (lf 1103469878763061256) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 122058139484222) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190542357) (lf 112159514787892) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 1080963973643681832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 134701180764196) (lf 119311441649815) (lf 119311441649815)) (lf 3260675)) (node (node (lf 8043618171440365453450) (lf 1035944469373550603) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161633475) (lf 963886874261880884) (lf 14161633475) (lf 14161633475)) (node (lf 1826911) (lf 7969669054559328321544) (lf 1826911) (lf 1826911)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 102262634922008) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 8412679184486756958292) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407143526567) (lf 7305658333195195957270) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 9329115160) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 7084387479601361141788) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1103472078054785036) (lf 1728595) (lf 1728595)) (lf 132507124760752)) (node (node (lf 47830836387863) (lf 837769595309211702) (lf 47830836387863) (lf 47830836387863)) (node (lf 12886417590) (lf 1026926274868150312) (lf 12886417590) (lf 12886417590)) (node (lf 53332287348821) (lf 1103512761730449446) (lf 53332287348821) (lf 53332287348821)) (lf 3293453)) (node (node (lf 121506572230805) (lf 1080981565829988363) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369674949) (lf 1080990361923141684) (lf 15369674949) (lf 15369674949)) (node (lf 15101321423) (lf 5534689831825006821388) (lf 15101321423) (lf 15101321423)) (lf 3350935))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 981902372551442456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 8412724221582542372950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121016361) (lf 828752502127362080) (lf 8121016361) (lf 8121016361))) (node (node (lf 3288473609) (lf 85769960259595) (lf 3288473609) (lf 3288473609)) (node (lf 1071953480082866342) (lf 8412670146501176623132) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1744981) (lf 1103478675661520916) (lf 1744981) (lf 1744981)) (lf 1728691)) (node (node (lf 18143619768341) (lf 1026922978682372154) (lf 18143619768341) (lf 18143619768341)) (node (lf 532509) (lf 1080981565829988392) (lf 532509) (lf 532509)) (node (lf 15101272279) (lf 134704134553680) (lf 15101272279) (lf 15101272279)) (lf 3277079)) (node (node (lf 4228112411) (lf 1080987064931844192) (lf 4228112411) (lf 4228112411)) (node (lf 15503909063) (lf 8855464076158700388406) (lf 15503909063) (lf 15503909063)) (node (lf 1585320401457315872) (lf 7305586270103599759372) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 981870486713761816) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829174317131) (lf 1080966173204283450) (lf 58829174317131) (lf 58829174317131)) (node (lf 7181475939) (lf 6051225691885624573972) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 119855827861515) (lf 1400971) (lf 1400971)) (node (lf 3288670245) (lf 8053932056) (lf 3288670245) (lf 3288670245)) (node (lf 14966972615) (lf 123153356243040) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929895) (lf 909828290939273254) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 126452897726504) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 117653515960360) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 1103478676466827296) (lf 52232641470535) (lf 52232641470535)) (lf 1941725)) (node (node (lf 102815008792731) (lf 954875280248963148) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 1008908577555300404) (lf 1597507) (lf 1597507)) (node (lf 999919527894007962) (lf 5460866824533992112136) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3293535) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624773776) (lf 100059182432280) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1679437) (lf 954875279242330188) (lf 1679437) (lf 1679437)) (node (lf 1099008066820260036) (lf 882806691967041556) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 385041) (lf 119856096296984) (lf 385041) (lf 385041)) (node (lf 15906201765) (lf 954848888547082268) (lf 15906201765) (lf 15906201765)) (node (lf 132506252353743) (lf 134702523547656) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211025) (lf 999907981276201030) (lf 7584211025) (lf 7584211025))) (node (node (lf 83418980732527781374738436) (lf 119855827861556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 963872580610506792) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1103496268921569316) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 18143888236557) (lf 116557293224020) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 1080980466318344244) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690001951) (lf 6493992579054663139336) (lf 53332690001951) (lf 53332690001951)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 963882476215304216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793849485) (lf 8412724220483030745172) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407143297191) (lf 1071957876451164182) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 819740903148535836) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 7822284264148849655836) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 1103489670241091596) (lf 6107619411) (lf 6107619411)) (lf 811059)) (node (node (lf 84023517438318590189256710) (lf 981884783385329718) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 1026932871938015272) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 134701986070576) (lf 53332287348761) (lf 53332287348761)) (lf 3244303)) (node (node (lf 121506572181645) (lf 1026940568519524363) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182341) (lf 131949449314356) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610245099679) (lf 6124985642184786214924) (lf 122610245099679) (lf 122610245099679)) (lf 3227973))) (node (node (node (lf 22541666164741) (lf 3391859) (lf 22541666164741) (lf 22541666164741)) (node (lf 88859811120685952352403462) (lf 117654858416152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 8855464093750886432854) (lf 5436465223) (lf 5436465223)) (node (lf 8121098281) (lf 882806692772347936) (lf 8121098281) (lf 8121098281))) (node (node (lf 5436219409) (lf 100064618266664) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446959) (lf 963856090218020892) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544182333624451366932) (lf 1103496267847827476) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2023543)) (node (node (lf 48930482233367) (lf 1080966172666970123) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244511) (lf 119854821228584) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 134703328297022) (lf 52232909840411) (lf 52232909840411)) (lf 3490073)) (node (node (lf 6375858207) (lf 1035953265466703883) (lf 6375858207) (lf 6375858207)) (node (lf 13356277897) (lf 1080963974181027894) (lf 13356277897) (lf 13356277897)) (node (lf 123710025212113) (lf 6051252709085342334988) (lf 123710025212113) (lf 123710025212113)) (lf 3391821))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 1080990361923141643) (lf 14966579355) (lf 14966579355)) (node (lf 14027366537) (lf 954865383637680186) (lf 14027366537) (lf 14027366537)) (node (lf 123709890961617) (lf 7231862344203410636812) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9740061028098481635332) (lf 3408249) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1035923583015338118) (lf 119854821228568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 1008926171352268890) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545429098570) (lf 6494001601647080685604) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805715081) (lf 105562444922920) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 8486529180390187106332) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307415701) (lf 1103473178237517846) (lf 119311307415701) (lf 119311307415701)) (lf 7986798647)) (node (node (lf 48930482233353) (lf 954868679756480523) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732417495893667069982) (lf 1035953265466703912) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12765570287405265141786) (lf 1103512763743715396) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277083))) (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972785569808) (lf 102258474024984) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 99740291179273090748661770) (lf 981890279936835648) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369789603) (lf 6051252713483388846100) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887797105876965343236) (lf 9060122648) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10994520702000933650442) (lf 864776894657396764) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192781) (lf 1080989262948466788) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666798638) (lf 972878685991010346) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12013723795) (lf 9329115176) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 7113965608) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 1103496268653133856) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2015454)) (node (node (lf 102815008776339) (lf 112159246712908) (lf 102815008776339) (lf 102815008776339)) (node (lf 13356277955) (lf 981890277923356724) (lf 13356277955) (lf 13356277955)) (node (lf 15101305045) (lf 6051198663690790535176) (lf 15101305045) (lf 15101305045)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 125351036878872) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104516) (lf 8855464088253328293964) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1892455) (lf 999900282278887444) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 126452897726488) (lf 647215) (lf 647215)) (node (lf 15906152589) (lf 1035913683047710748) (lf 15906152589) (lf 15906152589)) (node (lf 123709085556881) (lf 1103496267042521096) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107217) (lf 1071975470918910040) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 116558702747794) (lf 9329000500) (lf 116558702747794) (lf 116558702747794)) (node (lf 828762948696850582) (lf 102261695397928) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076798002144061571270) (lf 134702523793446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260681)) (node (node (lf 2214830101) (lf 1008923973335646294) (lf 2214830101) (lf 2214830101)) (node (lf 14295802051) (lf 119854821228596) (lf 14295802051) (lf 14295802051)) (node (lf 12913153249393488019486) (lf 8781397851398063046664) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 3506539) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 963886874261880856) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323533) (lf 8855464092651374805076) (lf 130306155323533) (lf 130306155323533)) (node (lf 1108012517094375590) (lf 6051252716781923729434) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7600842271574581133446) (lf 954848892238331932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 864776897476165660) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1103503963892465676) (lf 14295916739) (lf 14295916739)) (lf 2007251)) (node (node (lf 118209782145171) (lf 864793392096739386) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550750362) (lf 1026937269984591912) (lf 12550750362) (lf 12550750362)) (node (lf 66526963769369) (lf 1103500667773452336) (lf 66526963769369) (lf 66526963769369)) (lf 3195157)) (node (node (lf 990879889489035404) (lf 119855828107354) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736550504384708614) (lf 954863184614424630) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8265145767599913156766) (lf 7231790286609372577804) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227975)))) (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 53328528793625) (lf 8053932043) (lf 53328528793625) (lf 53328528793625)) (node (lf 972891882010476680) (lf 8855446063959214129210) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1013431976714764496) (lf 7674638245168773726220) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 26940786663461) (lf 1080987063388209176) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 119854821359706) (lf 14027448523) (lf 14027448523)) (node (lf 16175177957) (lf 828759099465662500) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027071633) (lf 117656804573224) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 1035913684256079900) (lf 16174686383) (lf 16174686383)) (node (lf 9002984002601856041108) (lf 1103490770423824406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023607)) (node (node (lf 1269787) (lf 1026926274868150283) (lf 1269787) (lf 1269787)) (node (lf 4362477601) (lf 126451891093544) (lf 4362477601) (lf 4362477601)) (node (lf 122610245066955) (lf 1103503967784779846) (lf 122610245066955) (lf 122610245066955)) (lf 3244321))) (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 106113677893777) (lf 117653515862040) (lf 106113677893777) (lf 106113677893777)) (node (lf 120410282221763) (lf 1026926276210622528) (lf 120410282221763) (lf 120410282221763)) (node (lf 1876069) (lf 7969714097152671875092) (lf 1876069) (lf 1876069))) (node (node (lf 13758505101) (lf 105557411430407) (lf 13758505101) (lf 13758505101)) (node (lf 12550758563) (lf 1026906483658653724) (lf 12550758563) (lf 12550758563)) (node (lf 12396716473473078771728) (lf 1103458883646619656) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192058031) (lf 972878686393663536) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 105562176487476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 1008906378532012072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881991) (lf 1103475378200330276) (lf 122610110881991) (lf 122610110881991)) (lf 3187075)) (node (node (lf 6862900449933387776138) (lf 1026937272333533268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 105561169854516) (lf 13624729795) (lf 13624729795)) (node (lf 14832803997) (lf 7969660047360073564168) (lf 14832803997) (lf 14832803997)) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 100063611633688) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 112158239965260) (lf 114912724082885) (lf 114912724082885)) (node (lf 56631493189671) (lf 828750302432985110) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 131948911722507) (lf 1302673) (lf 1302673)) (node (lf 129753781928076) (lf 7822239228152575868956) (lf 129753781928076) (lf 129753781928076)) (node (lf 16174948497) (lf 1103463281961631756) (lf 16174948497) (lf 16174948497)) (lf 132507124990160)) (node (node (lf 1237015) (lf 9060679732) (lf 1237015) (lf 1237015)) (node (lf 1107986675685179542) (lf 963875879145439272) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076798002144061472918) (lf 1103492970520854566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195149)) (node (node (lf 88521223397517) (lf 1035945568885194763) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295867589) (lf 1080989262411497524) (lf 14295867589) (lf 14295867589)) (node (lf 15101321435) (lf 972878683709308936) (lf 15101321435) (lf 15101321435)) (lf 3244351))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 1035944469373550616) (lf 56628003282983) (lf 56628003282983)) (node (lf 8117504253868195217548) (lf 1080980466855444564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 6913040425) (lf 7453250302382673575962) (lf 6913040425) (lf 6913040425))) (node (node (lf 3288473613) (lf 1035913683047514123) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 918820093944234012) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 1103469879568367636) (lf 14430134419) (lf 14430134419)) (lf 2023603)) (node (node (lf 963870385950048390) (lf 963872583899070522) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 483381) (lf 1008923970718318632) (lf 483381) (lf 483381)) (node (lf 12691900407449987481624) (lf 134703329247300) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3162391)) (node (node (lf 4228128799) (lf 1035951068658057312) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 981884782378696758) (lf 15503777987) (lf 15503777987)) (node (lf 53332689952801) (lf 7969660049559096819724) (lf 53332689952801) (lf 53332689952801)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (node (lf 53328528777233) (lf 85765396856856) (lf 53328528777233) (lf 53328528777233)) (node (lf 118761216049288) (lf 1026922977675739194) (lf 118761216049288) (lf 118761216049288)) (node (lf 1013430876934635680) (lf 6051207677487115059220) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411)) (node (lf 3288670247) (lf 125352379449368) (lf 3288670247) (lf 3288670247)) (node (lf 13893198023) (lf 1026943868396666976) (lf 13893198023) (lf 13893198023)) (node (lf 1941733) (lf 101166210334758) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 123154362794024) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 105557411659816) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721031) (lf 1103472079396962336) (lf 52232775721031) (lf 52232775721031)) (lf 206716307161176)) (node (node (lf 85232590957989897477251082) (lf 105560230330379) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953518240) (lf 954863182198259764) (lf 12953518240) (lf 12953518240)) (node (lf 999920078253867162) (lf 1103512764146368586) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 864779649745649808) (lf 126450682626072) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 981897982156300426) (lf 1080969471739166784) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 130307497681061) (lf 6494001592850987663380) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 13758603405) (lf 116557561364504) (lf 13758603405) (lf 13758603405)) (node (lf 11879669901) (lf 819740897712701468) (lf 11879669901) (lf 11879669901)) (node (lf 132505178595533) (lf 1103472077786349576) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911023) (lf 909834889216999492) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 116557292929076) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512780695877238806) (lf 100063611633704) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804250415255) (lf 1103489671851704356) (lf 135804250415255) (lf 135804250415255)) (lf 3318163)) (node (node (lf 8043618172539877081226) (lf 116555346771979) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 981901273039798324) (lf 15235375299) (lf 15235375299)) (node (lf 53332690034775) (lf 828750301493461000) (lf 53332690034775) (lf 53332690034775)) (lf 3260721))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 963875879145439256) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849541) (lf 8855401042256591503444) (lf 121509793849541) (lf 121509793849541)) (node (lf 127008828350631) (lf 891813891356016662) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 85770966990876) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 8043618171436002656284) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 1103473177566429196) (lf 5839167571) (lf 5839167571)) (lf 132506990543024)) (node (node (lf 47832447000599) (lf 918834388602028086) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515702) (lf 1035933474257109032) (lf 1515702) (lf 1515702)) (node (lf 66526426882133) (lf 1103478677137915946) (lf 66526426882133) (lf 66526426882133)) (lf 3326221)) (node (node (lf 88521223348365) (lf 117656804851798) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295801989) (lf 126451891093556) (lf 14295801989) (lf 14295801989)) (node (lf 15101321375) (lf 5682263784414951669772) (lf 15101321375) (lf 15101321375)) (lf 3547567))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 1008923970718318616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898083468) (lf 8855446079352376918102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121098341) (lf 828753601639006240) (lf 8121098341) (lf 8121098341))) (node (node (lf 5435957257) (lf 9060122664) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 8855392004271011168284) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 134702523645972) (lf 48933972254741) (lf 48933972254741)) (lf 1108019663920054450)) (node (node (lf 13745439023113) (lf 1035930177937129530) (lf 13745439023113) (lf 13745439023113)) (node (lf 434205) (lf 117655797940264) (lf 434205) (lf 434205)) (node (lf 15101272277) (lf 134704671424600) (lf 15101272277) (lf 15101272277)) (lf 3293463)) (node (node (lf 6375596059) (lf 123153356161031) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 8855473083357955145782) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1585320401457250336) (lf 6051225687487578062860) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 1008892084880637976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 50032947060803) (lf 918839885153534016) (lf 50032947060803) (lf 50032947060803)) (node (lf 7181492323) (lf 6125012668180596998164) (lf 7181492323) (lf 7181492323))) (node (node (lf 1663115) (lf 126452897726475) (lf 1663115) (lf 1663115)) (node (lf 2751766537) (lf 131949449314328) (lf 2751766537) (lf 2751766537)) (node (lf 16040714439) (lf 1080987063925211232) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929871) (lf 936849888703545382) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 131948911853575) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 119852807651368) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 134702523744288) (lf 47834326425623) (lf 47834326425623)) (lf 16376496348)) (node (node (lf 120407194837147) (lf 963882479503720524) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 1080966172666970164) (lf 4765294659) (lf 4765294659)) (node (lf 15101305051) (lf 7231754255613330292744) (lf 15101305051) (lf 15101305051)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 1008911880453079184) (lf 105557411659800) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388921925) (lf 963882478497087564) (lf 44535388921925) (lf 44535388921925)) (node (lf 1099008066820260004) (lf 891813891221798932) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 647185) (lf 123151744958471) (lf 647185) (lf 647185)) (node (lf 15906201741) (lf 963856087936040988) (lf 15906201741) (lf 15906201741)) (node (lf 15101206733) (lf 134699301715976) (lf 15101206733) (lf 15101206733)) (node (lf 7584210993) (lf 1071965575314260038) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108525670547) (lf 119856096297012) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 981886979388424232) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 1103500666968145956) (lf 135804653068487) (lf 135804653068487)) (lf 3547567)) (node (node (lf 2214830107) (lf 116556286296075) (lf 2214830107) (lf 2214830107)) (node (lf 11953868503918561476612) (lf 116556286296116) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 52232909938767) (lf 828752500516749320) (lf 52232909938767) (lf 52232909938767)) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3359083) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 1008918473160097816) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 8486511196778003169364) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805189808295) (lf 891795194289569814) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 837755301658050588) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 7896071240443822080028) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 1103490769752735756) (lf 5839151171) (lf 5839151171)) (lf 679987)) (node (node (lf 84023517546408279848181766) (lf 1035927978913873974) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 1035940071326973992) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882073) (lf 1103489672657010736) (lf 66526426882073) (lf 66526426882073)) (lf 3260687)) (node (node (lf 720662262378037388) (lf 1035947770123173978) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670172895966150788) (lf 837769594302578742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967070927) (lf 6272559594774731063308) (lf 14967070927) (lf 14967070927)) (lf 3260741))) (node (node (node (lf 22541666230281) (lf 3424627) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059360931) (lf 1080981565829988376) (lf 100617059360931) (lf 100617059360931)) (node (lf 6376005711) (lf 1026938370838528086) (lf 6376005711) (lf 6376005711)) (node (lf 1621357445350457384) (lf 891813892027105312) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 9731940489) (lf 100059182333963) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446953) (lf 981870488727535644) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531270608053633044) (lf 1103500665894404116) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8121147495)) (node (node (lf 48929945346057) (lf 1080966174479351866) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211759) (lf 1026943867054456872) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558297154224275530) (lf 134703462531134) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522841)) (node (node (lf 10805829787) (lf 125351439925259) (lf 10805829787) (lf 10805829787)) (node (lf 14564335815) (lf 8265006138411358617658) (lf 14564335815) (lf 14564335815)) (node (lf 123710025212065) (lf 828750301761896460) (lf 123710025212065) (lf 123710025212065)) (lf 3440973))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 126451891093515) (lf 14966579351) (lf 14966579351)) (node (lf 14564237449) (lf 8043744288718243676218) (lf 14564237449) (lf 14564237449)) (node (lf 123709890961569) (lf 7453223273088327909388) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9740061028098951421958) (lf 3424633) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1035927981061849222) (lf 1026943867054456856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 8855464095949909688410) (lf 6375989319) (lf 6375989319)) (node (lf 1630363545429098538) (lf 828753601907441700) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456905) (lf 112155286634507) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491159056) (lf 8855464061865049227292) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510330671253) (lf 1103478675795738646) (lf 121510330671253) (lf 121510330671253)) (lf 7986667575)) (node (node (lf 10330573015638421454868) (lf 963875882433953856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11732412989545260630046) (lf 1080989262411497512) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610379350219) (lf 1103492972668338246) (lf 122610379350219) (lf 122610379350219)) (lf 3293467))) (node (node (node (lf 1204359) (lf 3342681) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 105557411561496) (lf 106113677910173) (lf 106113677910173)) (node (lf 99740291233317385788735498) (lf 1008911877701107776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504007363) (lf 6125039689778361270292) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887797112474236461066) (lf 9328558104) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 10994736874783047434250) (lf 954848888546983964) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396644407632502292496) (lf 126451891126374) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13503521126143398363182) (lf 999900283755282474) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161207443) (lf 100064618266676) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 131948911951912) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 1103500666699710496) (lf 122610110882003) (lf 122610110882003)) (lf 1949918)) (node (node (lf 120407194820755) (lf 963886877550231636) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 1008911876090232884) (lf 13624713411) (lf 13624713411)) (node (lf 15101305037) (lf 6124985639985762959368) (lf 15101305037) (lf 15101305037)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 8053489688) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104460) (lf 1026932873280389196) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7449927751) (lf 7453367392674450538516) (lf 7449927751) (lf 7449927751))) (node (node (lf 81605370723245044590002182) (lf 9060565016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768433094796) (lf 85769020932124) (lf 96768433094796) (lf 96768433094796)) (node (lf 132505178579089) (lf 1103500665089097736) (lf 132505178579089) (lf 132505178579089)) (lf 132507192107185)) (node (node (lf 116558232961156) (lf 131950455947316) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107986675685277862) (lf 1080966172666970152) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8191327264458147414166) (lf 134701314981926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293449)) (node (node (lf 2214830093) (lf 1008923970718318603) (lf 2214830093) (lf 2214830093)) (node (lf 15369543875) (lf 123153356161076) (lf 15369543875) (lf 15369543875)) (node (lf 12913148743045081579550) (lf 828759097586614280) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522871))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 981901273039798296) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793800333) (lf 1026937271326900308) (lf 121509793800333) (lf 121509793800333)) (node (lf 1108016365720617126) (lf 7453205266386399789082) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187857) (lf 963856091224653852) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 864776898415689756) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 1103512759985618956) (lf 14295916691) (lf 14295916691)) (lf 2007219)) (node (node (lf 118209782210711) (lf 864793392365174842) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816283967642) (lf 1035944469373550632) (lf 102816283967642) (lf 102816283967642)) (node (lf 12691792317210438565912) (lf 1103503966308384816) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3227925)) (node (node (lf 1302559) (lf 119854821228555) (lf 1302559) (lf 1302559)) (node (lf 12027736550504854511622) (lf 8486466144289054965814) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1843297) (lf 7305577262904345001996) (lf 1843297) (lf 1843297)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3375445) (lf 155659) (lf 155659)) (node (lf 18143888220177) (lf 9329115242) (lf 18143888220177) (lf 18143888220177)) (node (lf 114362498449544) (lf 1008908579166224442) (lf 114362498449544) (lf 114362498449544)) (node (lf 1013431976714764448) (lf 882806691430170636) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 123153356161048) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 1080983765390327898) (lf 14027448519) (lf 14027448519)) (node (lf 16175177933) (lf 972878685588357156) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027202705) (lf 119855827861544) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607919) (lf 85769960898588) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002017000365523092) (lf 1103500666028621846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781975)) (node (node (lf 50031738724379) (lf 1026926277485690944) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288670369) (lf 131948912394280) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245066907) (lf 1103512763877933126) (lf 122610245066907) (lf 122610245066907)) (lf 3277089))) (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 123705863938193) (lf 119852807553048) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416439491) (lf 8855473088855513284672) (lf 120410416439491) (lf 120410416439491)) (node (lf 6778560549) (lf 6125057704176870785044) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537246853) (lf 105562176487448) (lf 10537246853) (lf 10537246853)) (node (lf 102816082649251) (lf 1035913683047612444) (lf 102816082649251) (lf 102816082649251)) (node (lf 12396716473473078755344) (lf 1103463281693196296) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175194319) (lf 108863999754302) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 105562444922932) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1026920777309929512) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1103478676735262756) (lf 122610110881943) (lf 122610110881943)) (lf 3195139)) (node (node (lf 8043492070650799079562) (lf 1026937272601968724) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 1026932871938015284) (lf 14161600707) (lf 14161600707)) (node (lf 14832738461) (lf 828744803935240200) (lf 14832738461) (lf 14832738461)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 1008908577555300376) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301387) (lf 1080976068808933452) (lf 121510062301387) (lf 121510062301387)) (node (lf 61029808136231) (lf 7969714098252183502870) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 9060679704) (lf 1433745) (lf 1433745)) (node (lf 129754184581260) (lf 8855256896282189807644) (lf 129754184581260) (lf 129754184581260)) (node (lf 132506252353681) (lf 1103466580496564236) (lf 132506252353681) (lf 132506252353681)) (lf 132507124990128)) (node (node (lf 30238247673875) (lf 8053489675) (lf 30238247673875) (lf 30238247673875)) (node (lf 1107986125593821334) (lf 981890277923356712) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 1103496269055787046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244301)) (node (node (lf 121506840682651) (lf 117656804737110) (lf 121506840682651) (lf 121506840682651)) (node (lf 15369609413) (lf 125352379449396) (lf 15369609413) (lf 15369609413)) (node (lf 123710025195679) (lf 999900281473581064) (lf 123710025195679) (lf 123710025195679)) (lf 3277119))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 1080980466318344216) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707800064226900869260) (lf 8855419057754612645974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121098343) (lf 7674611231267590848538) (lf 8121098343) (lf 8121098343))) (node (node (lf 5435957261) (lf 85769020735499) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8043735265026314502172) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1103472078591655956) (lf 14698569923) (lf 14698569923)) (lf 1859795)) (node (node (lf 963870386419851398) (lf 981886982408585274) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 483357) (lf 1026938369496236072) (lf 483357) (lf 483357)) (node (lf 123709622509781) (lf 134703463465030) (lf 123709622509781) (lf 123709622509781)) (lf 3211543)) (node (node (lf 6375612447) (lf 1035951066443415563) (lf 6375612447) (lf 6375612447)) (node (lf 14430101703) (lf 8486511180285328752694) (lf 14430101703) (lf 14430101703)) (node (lf 53332287299617) (lf 8191020978444014092300) (lf 53332287299617) (lf 53332287299617)) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 819740897712504856) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 1035930176930496570) (lf 1663051) (lf 1663051)) (node (lf 1859683) (lf 828744804740546580) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 9060024331) (lf 1155211) (lf 1155211)) (node (lf 2751782921) (lf 1080990361923141656) (lf 2751782921) (lf 2751782921)) (node (lf 14966972619) (lf 8855473106447699329120) (lf 14966972619) (lf 14966972619)) (node (lf 1941709) (lf 882806693175001126) (lf 1941709) (lf 1941709))) (node (node (lf 1812111379) (lf 123151745089547) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 112155286732840) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775720983) (lf 1103473178908606496) (lf 52232775720983) (lf 52232775720983)) (lf 2007277)) (node (node (lf 85232590957989897410068490) (lf 105562176946240) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953452704) (lf 100063611633716) (lf 12953452704) (lf 12953452704)) (node (lf 999920078253801626) (lf 1103500669920936016) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3244383) (lf 1597603) (lf 1597603)) (node (lf 1008894837821505680) (lf 131948911853592) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 981896882577490058) (lf 8265096220299510841420) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 125909316706469) (lf 828753600833699860) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7526974222789667537028) (lf 117656804573208) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15906250923) (lf 837755296490618908) (lf 15906250923) (lf 15906250923)) (node (lf 15101206735) (lf 1103473177297993736) (lf 15101206735) (lf 15101206735)) (node (lf 1080995317645164718) (lf 936856486981271620) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801187861) (lf 116557561364532) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 918836583665713192) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 1103490771363348516) (lf 122609976631495) (lf 122609976631495)) (lf 3326211)) (node (node (lf 1286173) (lf 1080980467862077524) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 1008922871206674484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034719) (lf 7969714090555602108424) (lf 53332690034719) (lf 53332690034719)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 1026926274868150296) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871749) (lf 963886876543598676) (lf 130305886871749) (lf 130305886871749)) (node (lf 135805726941383) (lf 972878684648833046) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 85770967089180) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 8855274910680699322396) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1103478675124649996) (lf 6107603027) (lf 6107603027)) (lf 974931)) (node (node (lf 47832446984211) (lf 954863185621057590) (lf 47832446984211) (lf 47832446984211)) (node (lf 12886417590) (lf 1080969471201902632) (lf 12886417590) (lf 12886417590)) (node (lf 48934106603545) (lf 134702523826218) (lf 48934106603545) (lf 48934106603545)) (lf 3162383)) (node (node (lf 121506840682645) (lf 117655797940235) (lf 121506840682645) (lf 121506840682645)) (node (lf 15369543813) (lf 131948912394292) (lf 15369543813) (lf 15369543813)) (node (lf 122610245099727) (lf 5903624713299868942348) (lf 122610245099727) (lf 122610245099727)) (lf 3178821))) (node (node (node (lf 1630343) (lf 3506545) (lf 1630343) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 1026938369496236056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 1008923972329013334) (lf 1695823) (lf 1695823)) (node (lf 7584129065) (lf 7674593220167616217120) (lf 7584129065) (lf 7584129065))) (node (node (lf 3288604689) (lf 3489988619) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622121) (lf 954848890963263516) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531272257522516036) (lf 1103489670777962516) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2007269)) (node (node (lf 48929945346069) (lf 1035930175722176523) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356244535) (lf 1026940568519524392) (lf 35738356244535) (lf 35738356244535)) (node (lf 123159866687700) (lf 134705074077790) (lf 123159866687700) (lf 123159866687700)) (lf 3326231)) (node (node (lf 4228112407) (lf 123154362990688) (lf 4228112407) (lf 4228112407)) (node (lf 14027382981) (lf 1035927977907241014) (lf 14027382981) (lf 14027382981)) (node (lf 1585320401054597152) (lf 7453178237092054122508) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342667)))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 1138821) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 1026906483658555416) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 8855392024062220468288) (lf 58829979623499) (lf 58829979623499)) (node (lf 6913024035) (lf 828747003763834900) (lf 6913024035) (lf 6913024035))) (node (node (lf 1155085) (lf 85770966892568) (lf 1155085) (lf 1155085)) (node (lf 3288670217) (lf 85765396955164) (lf 3288670217) (lf 3288670217)) (node (lf 16040845519) (lf 8855473108646722584676) (lf 16040845519) (lf 16040845519)) (node (lf 62129856897071) (lf 972878685722574886) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013707411) (lf 131950455947304) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 123151745187880) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1103489671583268896) (lf 52232641372183) (lf 52232641372183)) (lf 16577847519)) (node (node (lf 102814874558611) (lf 1026932871938015243) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 102262634922036) (lf 5033730115) (lf 5033730115)) (node (lf 14832853205) (lf 7674476113383164837896) (lf 14832853205) (lf 14832853205)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880453062800) (lf 117653515960344) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535388921869) (lf 981896877006602316) (lf 44535388921869) (lf 44535388921869)) (node (lf 1099004218327990436) (lf 909828289731313684) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385035) (lf 123154631229464) (lf 385035) (lf 385035)) (node (lf 11879620749) (lf 981870486713958428) (lf 11879620749) (lf 11879620749)) (node (lf 16174948557) (lf 1103489669972656136) (lf 16174948557) (lf 16174948557)) (node (lf 62129856716849) (lf 936859785516154954) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670533) (lf 125353654517812) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 1008908577555300392) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 1103512761596231716) (lf 122609976533143) (lf 122609976533143)) (lf 3178761)) (node (node (lf 15944730714125) (lf 116557561659476) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940561512599404548) (lf 1008923970718318644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12913153249393756520526) (lf 8781388844198808289288) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3391851) (lf 11074183301) (lf 11074183301)) (node (lf 55528894308389) (lf 1026932871938015256) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323589) (lf 8855446078252865290324) (lf 130306155323589) (lf 130306155323589)) (node (lf 1108016365720846534) (lf 7305793441184017317910) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433759) (lf 864776899422322716) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 8043645193033766928412) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1103492968776024076) (lf 5839151123) (lf 5839151123)) (lf 1666396739890462770)) (node (node (lf 84023517546408279781031942) (lf 100064618692662) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816351084699) (lf 112158239719464) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769429) (lf 1103490772168654896) (lf 66526963769429) (lf 66526963769429)) (lf 3293455)) (node (node (lf 990879889489084564) (lf 1035947767908483083) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 864791192066850870) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 6493920523659648335884) (lf 14967070879) (lf 14967070879)) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 3506547) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 117655797940248) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 1035945570093285462) (lf 7449747535) (lf 7449747535)) (node (lf 1621361843396968488) (lf 909828290536620064) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 10805715085) (lf 102263641554984) (lf 10805715085) (lf 10805715085)) (node (lf 62125695639569) (lf 8412724189696705167388) (lf 62125695639569) (lf 62125695639569)) (node (lf 1531272257522401300) (lf 1103512760522489876) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8121147479)) (node (node (lf 18143619751945) (lf 102263642062906) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576148527) (lf 1035951066443415592) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224275482) (lf 134704670638142) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162395)) (node (node (lf 10805829783) (lf 1080989262411497483) (lf 10805829783) (lf 10805829783)) (node (lf 14027382921) (lf 864793391090106426) (lf 14027382921) (lf 14027382921)) (node (lf 123710025179345) (lf 7231844329804901122060) (lf 123710025179345) (lf 123710025179345)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 999887088878043286) (lf 126453166309478) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14564335753) (lf 963872582892437562) (lf 14564335753) (lf 14564335753)) (node (lf 123709890896033) (lf 828753600296828940) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9731907717) (lf 3449251) (lf 9731907717) (lf 9731907717)) (node (lf 1035927981531652230) (lf 1035951066443415576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 1026940569861783642) (lf 7449731143) (lf 7449731143)) (node (lf 1630363545428901930) (lf 8781397866791225835556) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14026940553) (lf 116557292929064) (lf 14026940553) (lf 14026940553)) (node (lf 11216124835161333628944) (lf 1026906485001322524) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9003002018649834406084) (lf 134702523662358) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023655)) (node (node (lf 10330573011789929414664) (lf 981890280943468608) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581121) (lf 125352379449384) (lf 1581121) (lf 1581121)) (node (lf 122610379350171) (lf 1103496271203270726) (lf 122610379350171) (lf 122610379350171)) (lf 3178785))) (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 123705863954589) (lf 112155286634520) (lf 123705863954589) (lf 123705863954589)) (node (lf 113813212455107) (lf 8486529200181396406336) (lf 113813212455107) (lf 113813212455107)) (node (lf 15504007331) (lf 828750302298767380) (lf 15504007331) (lf 15504007331))) (node (node (lf 10537279629) (lf 100064618266648) (lf 10537279629) (lf 10537279629)) (node (lf 90068884532267569981440010) (lf 963856087935942684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716465226540220432) (lf 1080990362460094566) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13503516619794991923246) (lf 8781541985277836836906) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013756563) (lf 102263641554996) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8053489704) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1103512761327796256) (lf 119311441748167) (lf 119311441748167)) (lf 16510730462)) (node (node (lf 120409073901723) (lf 1008922873824018516) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 1026926274868150324) (lf 14161584323) (lf 14161584323)) (node (lf 15101304989) (lf 6493920521460625080328) (lf 15101304989) (lf 15101304989)) (lf 3260715))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 954863182198259736) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 8855473095452583051340) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449927719) (lf 7674728321559367811092) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187979) (lf 7113736203) (lf 1187979) (lf 1187979)) (node (lf 129754184630436) (lf 1080949679992504348) (lf 129754184630436) (lf 129754184630436)) (node (lf 16175079633) (lf 1103503963624030216) (lf 16175079633) (lf 16175079633)) (lf 132507191877809)) (node (node (lf 954848892909928580) (lf 131948911951883) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675685277846) (lf 102262634922024) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076798002144061571222) (lf 1103489671985922086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217)) (node (node (lf 1946329101) (lf 1026938371845161046) (lf 1946329101) (lf 1946329101)) (node (lf 117111747289283) (lf 1035953265466703924) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025195735) (lf 891813890416492552) (lf 123710025195735) (lf 123710025195735)) (lf 3162431))) (node (node (node (lf 73735) (lf 3244399) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 1008922871206674456) (lf 30239321546787) (lf 30239321546787)) (node (lf 130305886822541) (lf 8855473099850629562452) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584145509) (lf 7969714100451206758426) (lf 7584145509) (lf 7584145509))) (node (node (lf 1140957193) (lf 1008892084880637963) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 8265060165114212745244) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1103464382010146836) (lf 14698602707) (lf 14698602707)) (lf 2023651)) (node (node (lf 819742003734659206) (lf 918836587893719098) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816283967642) (lf 1080980466318344232) (lf 102816283967642) (lf 102816283967642)) (node (lf 12691900403601495457816) (lf 1103512762401538096) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3277077)) (node (node (lf 2214846491) (lf 119856096542810) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 8855401025763917086774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332690018385) (lf 7453151215494289850380) (lf 53332690018385) (lf 53332690018385)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3391829) (lf 286731) (lf 286731)) (node (lf 35736342732825) (lf 131949449314315) (lf 35736342732825) (lf 35736342732825)) (node (lf 118760544960648) (lf 8486529196882861523002) (lf 118760544960648) (lf 118760544960648)) (node (lf 1013431976714698912) (lf 909828289194442764) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 1035953265466703896) (lf 2751782949) (lf 2751782949)) (node (lf 14966989007) (lf 8486529217773582450784) (lf 14966989007) (lf 14966989007)) (node (lf 1974509) (lf 828755801064947750) (lf 1974509) (lf 1974509))) (node (node (lf 7674638256168252833928) (lf 119852807553035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460881) (lf 1080949680529866780) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834291348) (lf 134702523695130) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577781943)) (node (node (lf 85231410240267290920763402) (lf 1035933476472012864) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115221553312) (lf 8053932072) (lf 106115221553312) (lf 106115221553312)) (node (lf 122610245001371) (lf 1103496271471706186) (lf 122610245001371) (lf 122610245001371)) (lf 3326241))) (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 123708011454621) (lf 123151745089560) (lf 123708011454621) (lf 123708011454621)) (node (lf 8043708269824413548682) (lf 1035933475465379904) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1603336999258325028) (lf 6493992585651732906004) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112710479093893) (lf 112159246352408) (lf 112710479093893) (lf 112710479093893)) (node (lf 837765199679471754) (lf 1080949679992406044) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448525) (lf 1103464381204840456) (lf 14027448525) (lf 14027448525)) (node (lf 16175194287) (lf 118759604551742) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004497941) (lf 112159246352436) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 1035927976698888232) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 134702523777060) (lf 135804250415303) (lf 135804250415303)) (lf 3252619)) (node (node (lf 8043618172539944263818) (lf 1035944471588290644) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235342531) (lf 112158239719476) (lf 15235342531) (lf 15235342531)) (node (lf 8265136760400524181660) (lf 7305586267904576503816) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 1035930175722176536) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323595) (lf 8265105231896812109908) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407143526599) (lf 828753600967917590) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 8053260299) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 819740902141902876) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 1103469879031496716) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1085498367919390896)) (node (node (lf 30238650343447) (lf 9329115188) (lf 30238650343447) (lf 30238650343447)) (node (lf 12886417590) (lf 1008911876090232872) (lf 12886417590) (lf 12886417590)) (node (lf 1777753) (lf 1103500667102363686) (lf 1777753) (lf 1777753)) (lf 3260685)) (node (node (lf 86322065875085) (lf 117654858416139) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931077) (lf 126450951569460) (lf 13758931077) (lf 13758931077)) (node (lf 15101321431) (lf 7674755336560062316552) (lf 15101321431) (lf 15101321431)) (lf 3309887))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 116556286296088) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132620) (lf 981902374564741206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584145449) (lf 999900282681540634) (lf 7584145449) (lf 7584145449))) (node (node (lf 2214731785) (lf 1080949679992307723) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 8265096193911231774748) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1103473178103300116) (lf 14698569875) (lf 14698569875)) (lf 1859763)) (node (node (lf 7896026205551422750854) (lf 1008908577555300363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532533) (lf 1035945568885194792) (lf 532533) (lf 532533)) (node (lf 14564384981) (lf 134703731900490) (lf 14564384981) (lf 14564384981)) (lf 3227927)) (node (node (lf 2080595991) (lf 123152416636939) (lf 2080595991) (lf 2080595991)) (node (lf 15503843527) (lf 1008906380142968886) (lf 15503843527) (lf 15503843527)) (node (lf 1585320401457315920) (lf 8781316788803793485836) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3539285) (lf 548899) (lf 548899)) (node (lf 53328528744465) (lf 954848888546885656) (lf 53328528744465) (lf 53328528744465)) (node (lf 50033081294923) (lf 102262635315258) (lf 50033081294923) (lf 50033081294923)) (node (lf 6913040483) (lf 7969669061156398088212) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 116557292929035) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 126451891093528) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 1035951067651424352) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 891813892429758502) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 125353386082344) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564880016) (lf 116553870114856) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48934106488855) (lf 1103475377931894816) (lf 48934106488855) (lf 48934106488855)) (lf 2007261)) (node (node (lf 87421711769747) (lf 105561169854475) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115221553312) (lf 864793387331960884) (lf 106115221553312) (lf 106115221553312)) (node (lf 990912328639266970) (lf 1103512764549021776) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008911880453079196) (lf 8053391384) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 981897982089117834) (lf 8412670172889455689804) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 130307497435301) (lf 828759098391920660) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 253969) (lf 119855827861528) (lf 253969) (lf 253969)) (node (lf 11476967565) (lf 864776894657495068) (lf 11476967565) (lf 11476967565)) (node (lf 16174948559) (lf 1103478674856214536) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 972886383511928902) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 117656804573236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 954865381221548072) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 1103492970386636836) (lf 122609976631447) (lf 122609976631447)) (lf 3350935)) (node (node (lf 18143888236565) (lf 1080980466318344203) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 1026937269984591924) (lf 1613893) (lf 1613893)) (node (lf 53332690001999) (lf 6125057697579801018376) (lf 53332690001999) (lf 53332690001999)) (lf 3326257))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 105561169854488) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 981901275053113428) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805726941351) (lf 999900282413105174) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 85771235524636) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 837755300651417628) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 134702523580428) (lf 5704933443) (lf 5704933443)) (lf 811091)) (node (node (lf 84022336846697872777953286) (lf 963870384875814966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1573049) (lf 105561169854504) (lf 1573049) (lf 1573049)) (node (lf 66526963769431) (lf 134702523875376) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 121506840682637) (lf 1008926169741606923) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289221) (lf 8053932084) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070935) (lf 6051198665889813790732) (lf 14967070935) (lf 14967070935)) (lf 3195205))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 1035945568885194776) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 8486529212276024311894) (lf 5436465227) (lf 5436465227)) (node (lf 8120999977) (lf 828759099197227040) (lf 8120999977) (lf 8120999977))) (node (node (lf 5436088337) (lf 9328558120) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688745) (lf 8855401011470265925660) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531272257522515988) (lf 1103490770289606676) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007253)) (node (node (lf 18143619768329) (lf 102261695397899) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244527) (lf 1080983764853276712) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 134706147819630) (lf 1794139) (lf 1794139)) (lf 3424537)) (node (node (lf 6375596055) (lf 123153356161035) (lf 6375596055) (lf 6375596055)) (node (lf 14564253893) (lf 100063612059702) (lf 14564253893) (lf 14564253893)) (node (lf 123710025212121) (lf 7969687071156861091852) (lf 123710025212121) (lf 123710025212121)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 85769960259608) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979639883) (lf 8043744292016778559552) (lf 58829979639883) (lf 58829979639883)) (node (lf 15504023779) (lf 7453178241490100633620) (lf 15504023779) (lf 15504023779))) (node (node (lf 9887580933094851559428) (lf 85771235328024) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1400875) (lf 819740897712603164) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1035953266674679908) (lf 1712209) (lf 1712209)) (node (lf 61030076833839) (lf 999900283486847014) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161191059) (lf 131948911853579) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 125351036878888) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 1103490771094913056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16510730462)) (node (node (lf 120407060603027) (lf 1035940071326973963) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 954868679756480564) (lf 5033746499) (lf 5033746499)) (node (lf 14832853197) (lf 5682263782215928414216) (lf 14832853197) (lf 14832853197)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 119852807651352) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 1008918474770874444) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074083391570215076) (lf 936849887495585812) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385055) (lf 125353386082328) (lf 385055) (lf 385055)) (node (lf 15906250917) (lf 1008892084880834588) (lf 15906250917) (lf 15906250917)) (node (lf 14027432081) (lf 1103490769484300296) (lf 14027432081) (lf 14027432081)) (node (lf 7583965233) (lf 972888582535184458) (lf 7583965233) (lf 7583965233))) (node (node (lf 85771907383428) (lf 126452897726516) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 1026922976333217832) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 1103475378334548006) (lf 135804653068439) (lf 135804653068439)) (lf 3211529)) (node (node (lf 1946378253) (lf 981902375571374166) (lf 1946378253) (lf 1946378253)) (node (lf 11953940565910645915652) (lf 1080981565829988404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 105784551419033653416149022) (lf 6494001586253917896712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3441003) (lf 13221666949) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 1035940071326973976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724033677) (lf 1008922872817385556) (lf 114912724033677) (lf 114912724033677)) (node (lf 1108016365720846502) (lf 7674737329858134196246) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695903) (lf 864776899690758172) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 8265006121918684200988) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1103496267310956556) (lf 14430150867) (lf 14430150867)) (lf 2023669)) (node (node (lf 100615985488019) (lf 1080963975187660854) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550815914) (lf 963886874261880872) (lf 12550815914) (lf 12550815914)) (node (lf 53332287332377) (lf 1103492971191943216) (lf 53332287332377) (lf 53332287332377)) (lf 3326223)) (node (node (lf 990879889489084556) (lf 119853881704459) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027664488512300269574) (lf 918834387595395126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 14967038159) (lf 828743704692031500) (lf 14967038159) (lf 14967038159)) (lf 3162439))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 1008926169741606936) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 117655798104150) (lf 5302214727) (lf 5302214727)) (node (lf 1621361844068073512) (lf 972878685319921696) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 11879456909) (lf 102263909990440) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681310224) (lf 8855446047466539712540) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530389) (lf 1103469879702585366) (lf 119311307530389) (lf 119311307530389)) (lf 8121147447)) (node (node (lf 48930482233365) (lf 102262634921995) (lf 48930482233365) (lf 48930482233365)) (node (lf 96111964126363120197550110) (lf 1080987063388209192) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224209946) (lf 1103496271069052996) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195163)) (node (node (lf 14966595743) (lf 125353654681700) (lf 14966595743) (lf 14966595743)) (node (lf 14564253833) (lf 918836586618650682) (lf 14564253833) (lf 14564253833)) (node (lf 123710025179297) (lf 7453205258689818394636) (lf 123710025179297) (lf 123710025179297)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p40878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2447d450318fbe1cf2817c06701261ccc80b4757818a1fb43ab4fc19f820882816c39f20153e1e7c380c4a0570b647ab47ed911e1fb2814c09905ca038a219c09b08651d5603380c50eaa223439e8081000e3ffa813c31301c53e2608482348fc703147c4815880ff03143aa8759111a21fc39e87e300fe00241ef4437813610da812c07305ce038a042c08520473eb4110501f83e2023c80f50218bca12927b3c32f1ecd407e08b832f1f51407625f80e2a037033c18b50198076028a802c0f108fe401280bc47700ce0e7c1f0501580ce0f82809c0f1090a19248025011818a1d544468801094d403e033800900fd1d7e3af80c4a01b019c0bb8158a0171a042125009865a0a02774c5eb1dd1401e3a08804a00b0a74397c0670e5d3f0e0bb8fc2a0071d540625001818a1d54446873d01013ffe7ac82729fcf3f9c0624879912221e436e4ffd900212927fdc0ef1ff3019c0424ff780ce0a3401f807c9feb1d043d84ff382ee03bc14882d31ecd3fc6033807e9fdf019c020807e9fdb0e241824feb8bd612aa7f4c1e50196037435283830d6e0e1c18b4f6780ce3e5441d879d04e2004c0038f669f2b019c3a287731f293e1e7c382769fcf1d6c3e6c86b0f993db60628f6d04413f967c587809ee300640628f710e591ea641d87a89fc701c4102852d02d13f6e0f8808f1fb51f6643f87d89fc3092416447e98fa21fa27efc34d06a53f760e98c469fb70dfc0c787cf1fb320ec3c247378e6e03127ebc75701893dce1ad80c51ee6063a7eac38d06ad3ba606284ab1dd21d527e9c2e90d953f4601e806701de06dc03f8763026d3f3e03380e7013e01fc7e6c7410e993f2e08b815685470d6c1514fc986ae0d1a2bec4d90b6615f27a7c0731e9d3f1e26a84f49f8b02441514fc380ce03bc0f4821b02ae3f067c5878a9f7f01bc0288f4c9f7b202c3e887529f771ea441d87509f730b9c1404fb78196035c7c84f4589aa15847a247398e7220527a7c2e71e9d20a644888288f4b3e2c3d24f258be23c943894885910e22123aec75d0189203e448880e9f6b08bc1ca47638ec6223c39f4fb38922038a3d1c2a5018a3dc43d147a1911a1e827d8c2450c9a09e27d7c87f0f313eb63c5874190fe1d027d5c17704353ea603480c51f1205727d3c10b0c1208ea3d7c7a30f5e0c023a5c88f0e953e967a983009f33024403582451f320a943cb8fa3911e1e8a7c3cf870f313e0611783968f2b01ac7cc47378eaa22343a447338fd2031439b875e8e571e543ce872b0e661cf43f38f809f431d64062472f818a1d543ac872b0e5e1cf43f18f819f0202027cfc0c507c21d647cec87f0fc53e6e3ce883b0fcd3e6612282729f2f0e7c28e83e69f2b01f400281569f073e0c0624f93813e0bfc3a587af911e1eba7c8c05101113e3e04d8f8d8916038a7c2cf8501893e2e43f876e9f131dbc7c3c87f0eb13e163ad8f0702ad3e0e3ae83030f6b1ccc3da4f8180120f823b5c88d0ed53dfe034803f01de05dc7bec07d1ea303147a8873c8f0721ac3c14f7b84ba31c27b1cf630f293de60f781569eef22343ca477f911e1dfa3efc88d0fbd3dd60628f738efe3dc644787569edf1e1c10e4f6d9ea21e1a0d7c097035d3dae07d80889ed304640b347718ee221ac3cd4f6782ae01f47b2c76b1ec7223439e4f618f123d7e44787629e07026c7814f5d8e661e7242ec89110b93d6e07b821a9eb31e7406287330eb906ce04b81b29eaf091413841b3824206ca7aac2ff1ea703143d68f51911a1d527a7c24705013d3608180889e97025c0d94f498d521c823e2c6f7079616a4283473b8e761f127a3c25104a61bca7a2c4f71e87205438987398e7222227a0c2110be102a605484728f7322443dc4f3f849a00da79ec81109ed1f0644987c09e77203c44888409e73135427b4f378b3e1c6a79ac153066121ee43d86dc9023221c40847798e721de2799c80d104f224c4134f31845e184a797c6dd1056221c43d481991262062796cf290de53cae18a830d01c53ca601880330c51147e382855902a6147a793c5ef1e4b221444388429e471bd431c87190a0d3c8626984f49e3f092c12483649e2712647894f1d8a7a14d40954f1b80de04140444f198b463c5e1c882369e2b047409f454b8756152a789c52b1df53c4604d8493075610da623c119027d31066208c439886199c3398c48988731343348c4698833114621866d18813c3e24c82050a7a178a3e3c88d0f8d3c3606780df04693c2e0048005000211e428b83df02b23c263f28f0790d61dc2782c0d501b600da126c24b049a1bca781c495086d3c0636586d305d212740714eff8b4a11ba77ec48f1df707fc2f14ef9820607f411a4ef782063bd60378088906322344184ef38232050211ec5a508e508de11e80cb046d3bc634a871a9ddf0e3418b4eed894a3bae3ef8ee9911a20022a5c09b092610ba2a2c54b0dd21512773c6070e3517e62fc871a9dcb07fc11a85fb0e353b8e04d83a50896122c2174ee18dfe158c3894edf8b5a1c6a76ec41d0d0d2136448884c9db71b8c76cc6951daf169438d4ed5883a1602769c4b50992038a768c6fd0ab61c4a767c12903593b3637686e90cc61974177828098a7314c62e855318e5314e2ab855d18a53b2e37f871289cb138c27280369d93093c17582889d8f16cc762c4d90af5) (ReplayFast.packedGroup 6 0xcbc0ab50ff89ce166c2e38590a1fb046c0fd81c9035543ee07680470882028a3d7c2430f5d43e639e8080a1ef14540ae46038c061c6a87ac03f010143be17490eea1e700cc08e811f07e643c632786550de543be3638316a1db18a437950eb8212074c02b82c1016a0524874c5a90dee1c6a873c09503c143962d5871a875b0ebc1d686f2a1c71fa41ef4f7381220b6c7b944698b4a11a2870cf6304e53f2e1978fcb0ee209c2230c46103ae02d286fc865105615ea86ec7a5054d436e356871ea1b313542bd50d785d21c827fbc2411fee3e6e7b1827084eb3e6c13a50d589320fca869c1b90435434623d8848a19f180411d50cd8e12173c39150cb80761104864cff1218f3f3405050c58e8e202c25550c3840a059a860c441094d42fe00f8ef49edf1dac7b7504980e2412285ec6c90e3542ee16e8fa0a17315dc0ca42398c0208e285bc35b05b61df43d090b300260a9a85ac68d0e3542ce1ad81f1031d0d9618f8364a1631a3c16550af8ade137c3e250ad8bda1292855c39b07bd42a62888168a14f1d2c3c450a584e6428e00b83e0a1430cb413b4f9b9f360f9284fc7650e9942767d6821ca1371d047f850998e96027a84bc4410141425601a8264a12717b410e473182b23c1c39850918202076423080b4a11f21243af873d0fd2020400483dea11b09cc3cb879f0fae1fa442c83bf07c6154c33e508b8a3a0572844c8491edd421e316825ea10b13cc09c5083836a051a840c1591fca064283fc3a307e541f6288864307e541ee161871aa0f31d04040507780a63bd283ac64920e70e6c1f05071891a0fca837c7090e3d41b626386d2a0bf126c0715053897a1b4a3d7c2d10f5e0a921d4c1d70e350e9e1d483a70de540fe0f98848a07301f47b28f78a06f1c242e7871ea05f014477a502d828a407e2d581de9f2703ac0228f92a0330d2c0b4501582ee3de21a5c71106890d0e1a186eb0695404e13b900d9f360f823acc0730eb1402e0fc905e9fd312247f4408580ce02127c9c08d1f25401604690389fff01ac7ff4f8780d63e1a801c0f9206d3fce04990049fdb0b4c8094feb88fe40ba395c06d0e553dfe0f48f7e8f3301ac3cc42a381220a8a7e8c0f309493f3e23d8fea9f630b547f64f998126402a7cbc0932059171624485c49f230b7c80f4f1980da3ec2449c4811f2d224608a8fd0911f02347e7488d8b563c62443c1e920a521fe03a903e90fb07a4806487b83d23fca43bc479202921ce046901890df0b647cc408180ce020203ec06700f9020e0338082831f023c0c7427180d609c2051c08d01450a9604882a48323023c0c84195811e06521f1c06d07c50f8603683e0813f023404f44238126108a1efc06d07bd0f9e03683e687cb01b41f24193811e064a13ac06b04e909e6035827884e701ac139427780d609da0aec06902b90566034815882b701a40ad415780d2055a210c0930841028604680a0814b0234052486d8946110a153c091054d1096049842490d701c47c84865910e21ea40dc88710351dde4438776909f221c42747f991221fe2410c87f10411e4643f87908ecb21fc3b24849911a400a394c88d0e511fae44688648fa722343f547bf8fa61efa3bdc7d30ef5211e4248846905f21244174815909220523ffc8490ffd218643988608ffb21cc3fe485190e6214239ac8930e69216e449885a8fa31f4443748598fa2216241ec7d1107920963e8882490171f4440547dd8fa21f7241dc83b10d9215e41d88568f2720ec3c9483790d620da411c86b10451e36435878c8e5b223c39647d7911e1f5a36ec87d0db91cd643b86dc80331cd400c47318e620062396c72d00311ca63948018a0d70d6c0f882db06fd40ae035902a9ef3045c0348f78a0cb079c8324fb980e63ee2789c5ff1e253c5602e8f14885f026c217463b8dea18ea140c073050110c604d8430886b026c21a428980e60a22142c07305090a0e0398282850f01cc14342af81320aba284c6f70a11059e038816682db01c40b6416f80e205ba05ac095016905ae038816a82d301c40b446398dea18e2320c6f50c8118f637a863c8c7f1bd431f450f8dee143a285c6f70a15141e37b85068a1b1bdc2864ecf812e3b3a0d6c097035906ae04b81aa8363025c0d84ec980e63b227a6c071009e3d32834c1830439419e0fe8f6980e23da2832c08f022a06dc0c740858bda0212714c07103fa059a6ffcdff037206dc6f34dff9bfe06f4714506385aa03d41c482fe8edf01c40fe876ea0c31a542344fcb83e201ac1978fca9dfb180477e505f8b7605747f3c7730f9e0e122ddc5bb1fce0e1282ec057027d416e0ff85ff046941662ff823687e701d41f94fd99f161f2a7cac50102913d5e7ca87cf90761f3a3cecfd90f391e6616f81f106b63d5c1c2879910fe1f2a3fac7d10fe9415e25e8468a0ab1d243bec88d0ef92b4e1b48ad2a0a7044c0b88156a0a300cc1ed504f812e080c81e504d83860872825c07303fa0ce40b3504983fa038a823c03507b5411612382648eb70fc42a440c58eb603127b5c04f00de3daa821c0531ded3c6e0298f1aa083013c78d503f821a1234071503d821a40ee24780e28113009c0108088a0731cdc0515009898e184a3b7c167003e3d323b3c86b0ecd1d6603380c500ce1d6443f876f2012055a81bc6bd094d40d61c4821aa067)) (q (ReplayFast.packedGroup 6 0x47e4908921f23e619e41b588f6a3e747cc90fd1f912f623fc33c8980a1c343840404f498e0e3d2290ec09b012e16842ca521b8976184a90cc6970e49485e1dc86dd102a13d290ac5ad08dd481e2cd9206a427110421d8e0ea4230dac4a4520f812a026416482c50d26222a906c5730a0d47e604a8099062247e2905c7190591481604a809724091d6e386875aa4131a9441d875c9ee3388c0dc8dd68837105c20d8f70a40f026c04b85cb0b2948162d3822f03bd47f620e857a91c7157c79c48b38136025c2ce91fc913f227c47188a5026a22ca471c131025e24d244fc89f11ae04cc4714f358e0a3cd2901c4d30aaa13da900d1f3130147fe20e8688a05b0254015801d012e40b40ed51fd89c2165a8fdd121059547e634782c8a25b11fc89651f78596222e00e802d04c91cee04d809709ce175c2cc43318dfe0cc4389873b111547d601d8ff11f9a21ca8f9c36b129d47c617986c09c0306f470051ef8e660f7a8f6c2eb049e0a0a8f5cfef23d33d940ab51e785ce477212bc25504ae1bca8f2cec70aae478e2d991e1905221042f851df81220b443ae51dd848e0a0a8edc10d099d476603582410e51475e32683e4a3ab045c3f151d3886210dc2cf917ca3a3024c2408848a39f0b7c0fc8fa0a39b05ec0ad51cb8bce170a8e4c4550e35471e08491c583fe038a8dec07123793c8e2738f22a387186431751c1887a10ec6f15113a2260f7a8dfcdeb02f637428dec0750a8946ee08580fd1bd146e623c912907c91ebe34087aea36f00ec21e80a0a36b15e42104fe5822a05cc7f251b380ba05128d8c09f1f763f128d7c659051146b63c1874f014146ae0f78117031d46a680384a6a34f3f3404f5085809642128d2c6810d45468e7718de6a34313cc2b2476389e61d8c7f8519f8226045c6e947638ec604e28cec4630d1e133a8cdc72d0e7d1f8e03487e29fcb07bc0c78fe502b1466682a809ea32f018401b51958c4a464e38786f2a3230b4412182a4a31f121c32283e0a31b1af4182518b840204840b751898726075438d5187863e0d7a8c2c5ad0166078a8c1d183230a2c9c33a8bcca30b19e43398b1ea3072f64592867717954606269855109ed45fe2d18506a2fb139c2c9517b823606aa0a1c149003e050a8bcc6ed0c7145de2708506a2eb040426751738d161b4a813d027088d45c63fe8446a2df16742708508a2db1384286516b8dea1c6a8b4c7110a99459e38883468a17137c285516587a2143a8b1c1090c1607fc780515d90c21a228acc4df0a11455e1178392a2ab1684791502790b61fda79ec8410bdd3c8e0d08592940b0f447914a01811e024c8a084d51e7a20aa4fcc7d7100527b6441871293bb2104421880f110a13dc36a8712936308642fa49918c46188401b494189c21642475c6e90b2108b6116882d10c223ac4a0871b14021bd48aa4941845a20b4430869322ad23ae4a089ed0b4e457244dc30b204d160e36f871a845b25044f685831406023c049822d136245044ee915911d627e44a089ed0b06264444d808b0b26066c8b0871f0dbe28128b0c6af0d5a038c11384cd0c1d452635780e2845b1bdc5024227845a089c0714a0593f225044f6899113971a3c38d4583811e024c2d885cb0b9e27744e584d90b0527e64a089ed132245244ee89f9136225044f685cb0126024450087250d2e1a1c42f88850e461be438489cb140a154c3894a038dd21c8a4fcc94113da280c2708a050ce627e42b983d10a0d45462e58722a29325044f68991011e024c8a0857f0b0226c42d884d109b2272c384856d0a86182c8a2c3f50a0d264604780930b36168c4ee9141136125d618883949283452404780931402264438d86f70dca1bd44a089b113f20dcc1b5914f11d625d44318361105e06848a089dc932345248a2808f0126454443187ff105e26444ee857f133f16c43914991812602342d0859f11d6267c1b8914d088a2644501849f22bf0c44369515194024514049809122a145768ac88eaa2b71ff4416515986e625028a9c3110d9d45268a4868f140545268a2914922a5455e5009155a29e27e28a6c093011a45328a9c093012228048a8c6870d2e1c828a7c0930122450a8a4c093011a218c3ff914ea28b452438489cb140a155c37c8093011a1c4c44187f910ba4514501914f8d2a267c8a6c4a30889452e0d08360a2931c244e58a050aae1be436f86eb011e45244ee857d228e20aa8a4c9cb229225d41b0871b0342167447589b109a61c4c441880f09ee04d44a051498e3616841b688eaa28f221438951458126024434589f91402450e30c8688a28313542c0513f80d61f9c7ce8f5d1f42003c139513d8126120c424513b812a03f4071513980b602d289bc35b070944d62198437074a08f2899c05d04c908e60858238a2631d2c3f04e0b81e6039c0788e0aa25f0a74896c39f22570f84894d031010140ee0ff810b2075224e034851d11263c240ae5127808601a40749125110e1dac3a451258382027a891c2d507120dfa890c6f504c9447e02080f1223b0a74040511b85aa0e243ae87cf06fd4466075843f008e028a88bc5a703c5445602083e1222740c47f85111809e02d2887c2e90d8e124435a510d8baa139c2c8510b840204840d551098d2a11c2883c58d1d9d44163848720a14f027c853821ca20708040b3510183ea) (q (ReplayFast.packedGroup 6 0x164c4e784d10aa213d243ac8e7120a45343fe897713b21ffc43a8845094627124bbc36b12ed271638c89c50e46082437486eb0bea0d842a781c90a11276647388ec93af1bac1af49c58e4a0e5434b91f093530bcc1ca49a191ea239c38c88c70c1a262e11788ed86e623b2463c8e70ae626cc2b88a0b118e273c48ad2030e723b42487c6fd1e86480a474c69313f5239e349836b06de0dcc482808f0126023404889d90d12218c3ff882f229a111c222849f121e23a448a88e70b0213643918709138923a6474898b13d225be117922891cf1c641dc891511ce25bc4eb89a91307068498f491587721c64307860b122a15cc4c14915845e19cc478490f811e024c2d8857f134219d448a85cb121d2766047809301221b5c30d8619045a1c1c39087230d2e1a1c43187ff105e45342c089a1934227a24cec2470501241634989050d2a26724d0c5cb13b12416482868f0d2a2682482c6950cea24129a5c31f0689480e0999202928f15bc28348f591ea1a3c4a348f5929a19e447a53498e0e1c829a3c69724914d161738286a68700c400f826480ff01fc001801122254d0619a8284a67f091c142533d909200441ef533b82ee199299cc0f10e554cde7b28ff0a66b0e34988533387360f8a998c49705da1ad2395d12b0e5548e61229238a65f1c2427385d70a8528ee1b583691475399e02e81469c030ee48e14df79bee3804733532d8b461422995c10d02121842994c70f0c3e1972993c105062d4c962f684aaa647090416f8270a22303ec888532180a23bca98fc4e10b254c7637983a72637189c01b5319979a4c5e1b58c12a62b0e7421d8420a627013431683bca6230424119823b062e4c3e2d389caa61b046419b81668683198432e83410e1a05ba985c2e7050538de71b8da91e3638c2984c441008e03b423c839b261242ac3f08f9d0fae20141dd855f09494c26220804701da15542ac83bb13f2129262fc5550ab2156c62f49c39f3a0f7a4d3c9c3134e155c4d249c38aba154c4e152598c9a4962983c0db01b21a3435a53058b5a078a981c74d0f22097a980c5a90a194bfe0e580b49daf1a4437a8ed6a5fb203c42085f4a5f717f497cc5770bc54bde2c781aca5eb07a407a87e2a5e73f143d491de9bef07040db8df6a5e307dc28e8158a5df07d433252ed86e20bfa753c2e105b23a9a975c1c101d20282974c5ab22b14b9e02181bd027141560259054a5cb10fc050509f808603a484f52e38dda1432970c5a909be143296fc32f10f5119e2328466a5bb1bf438952db8e7213d296cc37311c94b5e1228ffe8f2b0b643ca4ff7851a3fda96ac17903d20882969c02500361bdc0a252d183424972967c70b24e54b361b5897ca5971f947ce8f071f4200340ac52c98c3e18ea963c6ed0dce1522962d13d0e794b0e3f687968ccb0b7c7b346618cca1b9c33052c183d2374284fc1c1213d119e233871aa57f1a5405984728d531c1c35452b581b600a495a52bd873e10828eac1ef23a94aee3849296a573167438d4d9f8372367a95bc0d7019208ec945509f8142427c09c52b58d1a10c2959d277115944ae00b800722554ac62d690b4a55f10e41ed52ad8d1618e2955c0411fe24aa61de92a78fae1cfa952c311072d4a2e038806f25154a5694a8906a54744c405052a184ca4a7e349871aa53b04cc27e51158736445294dc36f12654a667fa8300a52f01d403884df0a914a564d7826d12a94a4e3eb83baa52326141b78936a51f372c0bc8daca5174a249458da900e201bc946c1711b594a2e038928900de36ca944d28902ee05f470a52899c4e05cc725528784f21dc40ae528582ee3a02941c5a103420772940d2690a3d1aa603a80730d52199293fc8a324670dac45448e191c248ca93ec36b12d149ee4b48927026622a293cc5a10e3549de1b788a2a4eb0dac4b1527380e601c418f834c9cf701d4038806f1ca6371c0bb8e7aa4e30a441468e8aa4df1a4c320526d80ea01cc935c61f0cc549a640c883ea4cf01cc0388342a4cb1a5479b526382664602930cef500420a02807c7430fca403c1ef512383d6448a395c72b04e5096637686f104b1497e157925d863e0d82925c2010a6205a282ac0ed03e606f42bc909720aa492a92dc24124b30b841395257828a04fc2d58506a4ab129483cd0791009494e23b843b08420eec3ec87eea4a3037c067823aa49f115c926c3a5085d492e08a81bd032149263858720a48f3d1c14047f388461a8441d87f2a3630d6c923818f000a004c8d852478f0a1e0c3d4874f0546001c04f52458af20652921c1f905c60e128d8c2d1236149060f7811702b948fe1d986f2a47b008409f523b8b1e152a91cc2d904f145ee092853902dd21be0e7917a8f5707d40ae42fd81261a04122886f054a1eac7d187d11fae0bf4350523783be445c08d8f4aa46b125c1d98430a28b173c2b6860b09be45142a14bb790c220b2578c30f072928765db9235143a04cc5785235825e04d45344bb794862b040988bb6a467227445881351145238691988d502662382919c131025e24ca918c07102d200ac071522f80e60a0c01680e2a45b1aa4383871ea457137c38886f2a0e3103c8388412a453169c30752278e161c8a912c61f0c71488e3888542a4431a6430d8682a43f1a5405982c8a4230f141ea8036a0a3007c82851f3a43e) (ReplayFast.packedGroup 6 0x189c37948cb86e62c2a0ddcba3119606ec9c3c68d21d14e163459224a7071c3437953818dee1a3c95c51538d1e454a9bfc4d318dd06ee0dd937e815316b405441bb8d1a06ea9bfcba311954df61dc8ae0a6f704cc27b4bcf979e19c459149ed863621e44f6537986de30929bbc6df0dc21972973c5a525cd4dd628e8dec9cd704147354ba38d1e2e8a9b9c8570fcd4dc60d38a030b253f4e7e986d2a6df1a5c365523f876248fa638c5530aba31c29b6c6e90b254dae02c80b4a6d32eec1b98af4a6cf27742fa536586de306a9b1c59b0e354afe24592bea31b484431c4ba3a31a1c8c2c48ba2a6c3122c218535f9926154463d535d87723c829adc70d0cb94d661d5849308614d5e2048055082106ee0dd89d793ae1c8a9aac4590e354d46065935089c716a4225848b0a0e138c2708436a6a71c243794ac186d62b5a55fcac1157d4d460d680cf006610da9a7c2e5055d3cf64148f3c97fb0dac5fe534d86de30aa9a0c13315354cbe18d832aa3630dbc61841bba36206ea973c4c10c153d160998f44a45b0dbc61151e586ae34ba8d8c5ad231945060198023028906ee8d881bb2281214e40a8852a2831c945d0c49705da0abc01a8436973f1bb4373854295c70f349124adf868e2b6e100812103592b161db922495871b6c27b41bb837647c2560c37306de2b9255fcac906e22eaa55dc373161d2ade1b98b0c8967043418b41bba36210549738ac10966125c56f85a508a61b3c158829f21b648b437387090e1647b431f8adb069e2e845628abf03760dc455e8a9d15762b0c55985b304da3a7a0ddcab703762e7a56dcadb15c5414e01b8327179313ac3794ae189aa450479984f495bf160c86d4add80c2099256dc36f15be2b8430c868906e6218c56e8adb105e3b1a570c37315c12b06560931497471bac1b04ba1957e2f245d18bab23ca2e825e4c371157a2b248f28aba958346c421b83a507664b9c14f818b20a60ac431f8ac10c7e0dbc1b98ae515c219dc5514ac1882a2f245cf837115922b0433b8a9c97932c8c5e4867717ad2b7e1b98ade907f209c41f52eb82623d128aec02304c92e7e5cf8ba3174e450430c915d10594b9e18892e7086e00cc975931586c21bac39152eb835a07ec1ca52e789664afe24b86cea4c30fc499752559e8613f2929c36b182d492e01380d9055d491625e8992a46f219442f8688a4570f3431f520d961e04d4635520390ca217a89bc1fb04652e960fd80e2957f2afc1b88ba4975304cc09a8a1a972f0b9418b4ad995a22e5a55ccab906e60dbc56c4ab995720dc45cf4ac5958a0dc45d448dd91ba44da8a3c6fd228d47ee12782eb055d47c639287230e0e4cc28ebc3fb0cc1473e1a98392a3970dac6034b9b97360db456351b98236051a531c55714c546c62cf918ca35f0f3c23948dd86e60dbc46e4ad186de0dcc1b58ad095c70dbc1b98ae2972f2ad45cb519d8aba15445e04ab586e20da455a518d8e36453e36f8722a29b0d3c6b94b97956e0db45cb51458aba157c522513791aa0dc4495512f81e649523f9c4830fe544962d39236a20f0b548d8510388fe44ba853c0e9214d3dce0f88f72810b03cc04250f781e64c92879c49723a5432e38a91faa01f03cc8075097873a494a848c0f9231941a603591ce9fd703bc8344fcf88f6472a7e5c0f32371224e0fb88929f630b6c89b4f9785be3f2a791c49b21e53c660798fea9d1304549734e6d808a028a735c2e724c138260f992449c0b1bdc9154a0f83ee43da505c1012339282624391d693fb03b484b49fb808644924f7c68d20a527a607690ca85470b6c15149e181ee3f3a4efc0f51f61276623f8f968b8b07e42e249d185ba3c62448c17d1121223e01d888e939f168c90649798b4225e24c1c59d130527161289340936f11dc98a49b384064bda4d0c04325d5264e2d692be931707f40b449058e12451247ac121249523b617791ae91cf168479148878242440a11cc1ff0471118607e8460910b01a4443487381ce21ca422c203220d1fee02b9090888b11143fd8885108a1a3c0468091012638244828693057227f44768e04908b23d4222884511cd25de219843109c20e9428648ef8c9a1caa473c7fb120a10e438c8093011a1a4c34789fd229e218c3ff8447077226dc1b9836b11ce23ba442c445110a25dc3fd4979834216524bbc9050e321c54049808d01221a4c347907b057627f474488eda29e218c3ff862d088d221647a8445108a221434780a706e623ba442c7fb120a10e438c8093011a1a4c34789fd229e218c3ff8447076e0ee44db8885016a0dac473c9791306232e21988c7892e1c92442c02300ae45b421a4845888a16c44224875893a0bb407148458ff6241438c808f01260234349868f13fa453c42f8863110a1ffc41784470afe0edc1dc89e1136e138428388cb0ade27447688a0e8ff71a3c504444591ea241438c808f0126024447387fb0b6221d4463857f13be11143fe884511da25dc0d085cb13de128c2f9820903be0aec0538e6b1cda12548ce48e9894617ba222c8e7012621d44828719011a1112463c8e7120a1c64049808d105a1ff4222d14d088a27bc24f88c71316184a3fdc8f50ff621d6473836f13251fee47a88e7120a26844f7914d0ff61fdc408882713b225dc43a8719011e024c47489b3077245044ef81a11e46)))) (q (q (ReplayFast.packedGroup 6 0x51362d0944ca0af16a482b4ab586de2ad2736c0eb1cd927ee07489fa8b8f166c2e3419f8b42067aa53c693294d45de2ce9176a59704644c549058b46241220dc0930835426e0ba909aa01701a48054fe985c63fa27c2c0691f09446e0f5911a88db01a4965446b88da1c6423554dd80920e6c31684f3077d4036326900d24b1536e0f48e4ca22705dc8078f0710fa00540029112a3ab023c8ea54d980a63cfaa6bc30f0612038aa60c59b298153562e98722a9a715cc30654d19f3a0f82a67c7070d661c82a66c10b1f65532e1548362a9931c8417684c306c6049c0d651498d5a4522a63c7210e460e4c1c894c585d2471aa61c231072953062e5860ea97f39046e581731ca952f616682cb06120abaa5dc2b106c552e68c382b1072911c604a809b08e152de04b809b0b2d52d60b192c6a967058c1a45489a90e5222a58c6e90dd604aa1e4c621079218e2883c0eb220d44362d0910ca95f1dfc39f54ad8cae1bcaa55c22f222d51be26a84faa21b51bc2cb910d0406038aa54c70f0cc5529e31182610c7552960fd8f4aa947078c0ef811b23650ed627483b4a7d71c449f54c358ac630d2946c33d0de5171e2e3917ca5134a246d9928d1b512f263868bc8a93b1a2c31d5463813652723f9c39f0d0219343f9419f833e518aa50c20102d1527e030863893fb011c4fe544198de510463f549d874a00da70bcbc31b630dac6044dab9b6238ac6d581771c2d393608981589b6b0c441664db19b6a36c40be8e4c9b6b05c40b98db4a93749741a9549986a64a92152c6810549525e1d8842ea88f1bc43779446976f0b6c1ad8bb6a92b1bd493c5493832e07740fe812a94470d6c5115019a0320d0a9bfc5a126fd4e96275812aa6ff13bc0cf937f27c2165a9bfc5a128de164c218819f1e09315e9d2937f18ad52460cd8592a57f4afc219548f8e1e521c379548d807a3fc2938c6810fe537166e28dbb24e23a12a45c1250de552263888bc8a90f0c84a43548389ce51ba6e2d4831b89521e1918036a90b0bbc14142fd85c20bf2a41c29705163702a40c71109d60c8c379547f8b56139401b813b0a1151f61b78b56a42b02cc90a5223a4461c44a3dc6f10689371674892711b8901fe036807ea8f3017c0a24bfd97fa0dbc1b48b9c97fb2ff45d5516982ca45a2a3bc11d023e1bcaa3ac3230689517ea2f8e91052a3712a39c5ad221151c61ab8344a8df16842c8546d86d623f24f5c9130ce227aaa35c36b181951a60918548a8cf2e041368c96a8cb029c0ef5125844e038c0539124a8c713bc2c953c186ae4f02a30c36b1831517e149829d1b8151765d58bd905f62c9aa2dc5a70e35516600d802900de01d41ed840ea26b126420844279dfe44d42138f02a8af113c38d54558a92430c2a1545388224d5c77a5451a7da06eaa27c6690ce62f42a26c1a10b2d512e1ab8342a893182c30985d1044d511e1da93aca88b18643415443898e1042a20c41d187550fe26a84d318d950f60a98e54a87719dc5aa4c1f89aa134c60f521b8ae2486aa1cc7ed100550de0cc8360a8231864a0854358d5e1c82a19c5d10e49485e2699216a2c3169c8b0871ea86308bc8e753a589aa136462a44c3a74a0d7a258c4c30962038aa17c5ab0a1150b62b18a689fb7155c6284bb7822a3f6a2bfc683176e15faa15c6bf1f4925de2d5850d03c2115c4bb54298e1a1bcc98dc6252635415e34683cb20ad509e2b08a2ea84b08248e75423a45a2f0aa10c21902a6392aa0fc56f22b150761f88408a83712f43468472a8333ef425254178fa61d22979c2d125e5505607c86bd05ae3e92a09c6690cee2df24f6c6ff13d91a1614f86970d095046a04882aa81f15842a98a72a81b4e4c071540b818a20dc2df540986361c14432540783160772901d203280547862ac91e11d8d50161db862ea80718643425401892a178a91fc497247e10da80ec4af20394ffe5db8682a0bf01d482f53fd883a110a9fdc6d31e3610321d6c3ad07e545c68b8882ca7f307740ef93f780ae05129fac2ef248d4fce07082ed27dd4fc624e85e2a7df44142f18724a50304940b545efa50217ba9f6c49508654fae27486f2a7d3122c21953e79ebe1f829f2c4d90b66147a9f1c25b076e19029f0c49508614f4630f93d0a7bf1a5c38f53dd8266238a9edc6ad096e1b2a9e5c70d27954f669ad93d785de0a029eac3f108214f4e30f863ca7a30fc49ad53cf8d164b229e6c68b0c814f2e1f88662a76b16c49d145818af64ed42c053c98ffa204a793cf270e254f1e26a8ed4a3271bd430f919291cf175c4734325864a0d7a96dd2db0e254f169d6835ea787025c1b053c182d20d0a79ec57d0b663cf29dac18b27694efe0c58360a77b186c34c8684a77701bc03a80c901b6133c20653b98cf219c45e853b786c20d8c04c93aca76b16c498a53b3812e02641b153b1893a3bea0ced3ad006e06741b053af819e178a9d6c325064e00da873c09721cd29e653c841d14b14eae0ee81e101fa08ea9d4c4a3274f10749cb53a585da1c829d1c7090e454e862f1939f893a1c829cec0e10bc54e6e09c8f6104394e661d28430928f137c2d58946a72f16cc79e8ec6a72b137c4a3539384560e529c8c68b22d54e3e177866295c71a44571538d8dea1a4476f531d8e0e4c729c5c3a5086947c68f889d6a7130b9c3664ba38e1e) (q (ReplayFast.packedGroup 6 0x3c8439c92dc9b9b11dc2534daf8dda164c2cb83b327c127c624a842e906716fc0c8877f106527b6272850693b713ac2a449cd8cb2103a4e4c06128c5271e2289174937f154443693c91e4126be2bc8e68934f0b4c99c499b8dca261e34a8ede930b40ec246854292fb07ec04b810b1f1925de0fd81aa92e3019c800496b83762e844b586e30e2e164a4b5c6c505da125c5d082af006a3cdc21849699e8e0a124b1c099012a0b124aec03d022a06dc0778191295e3fc24abc43b2625254e0fb85151c9924fe24290aa91fb11e428b90aa91b7026417580e2918b11fc1cf83de918710fc86448bf8bd207b47f548a9824226ca3b1c0b5004610c2290c03d0ec5147e0fb908a8a330e6c26dc4f3077511562ce931e8703267c2f841878702244c0c388b513a6158c49b833101b6035c064807100de1154a5f928b0aea08d41b5896b0e46178c27081a112ee51321c0c187126e0d4c967838088ab0cc4012801b027e051496985ab0e36036c06b87230e42178c27085210d5253b428186952775061e48984550a32136c0c3807329d63a741978eae8a33155c46144db830e1154196807106a639520c3c54f030e233496e888310ba15d428f859d09b6146228fc33101b6035c2f187228a3313844518331004a006c1b5850d115204fca2681a10e4210541b18697118a0a7c34344db8dee0f4445f8673139623220c3c455065a054c0c384da89bb03c404044db80e601c40378353042e23ca0c3c455030e054c196807300e201bc1a98921042f36b414a8e4e830f115418d857502a6153c382832d0662244c06d80d71da2220c44088890f721f0440c8779108e1c8c19985b10bc6147c2bb859d09c2137426d81870a0617c410491d8830f1bdc278850d025a06140c3832b0a32085c14689f08c970dbc3254455927e16c406b80db0bc6244c46d8925114e25842ac8ed111062224407884724c6255437b859d08aa1c6a46dc331122601cc03892cf069a1b9493f855911b6252c7688889108e3d0446a85a112a5236e48992cf24fe0cc40398071069a1bc41b5897d1da20dcc44188db101e168493188fd12d1254e38d89518d261a3c8c148fd8dee01cc03892cf12fa0d3447e8ed10632220c3dc871b12a21434096832b04ba1a4c4b8495187a219dc4b8493f86621c8a485d2cf24e923761e888d98d264892456c7431fe1116e3ec83bc8663244c22d94ef0ac60cc4456891308b653bc2b1927691871564466445b8662116c44cc99506de252a44bc6eb2295116e19880250036116c2d88897115a22644c28711237a15bc1a88145256d2266198889708b616c448986e90b66261c49588dd06d645544b1489786de116c2d8891306621ba438489370b6624e446e91550c970da4493451b9cae4a146e6445b8662116c384929088b71c2c28d89130662032406b823b25661c1c37c8713110220643e088830f720d44375807100de009400d8e7b251604b409f864b08b60dac38e88972296254244bc31b02a6147c1958e59066636b426d828d0e6b121c120900c8c9701c449594211249146e28883310192035c11d80db00e2178c383870b06a2116c49294f51cad116e03a807300e201bc72b8eb91d3e3734740851b02ee230c32588a688ab1a54347895311d2257a198d4ef12261c2422d833108a916de1b5837311b5115637c870b08a9148606d80d90d1e1ad222dc7071226155c22d89c888ab1c4c4448847284a17c2198c93f122653bc38484550661146644c8897088a4ae222dc07500de153c4d3840f07a219a44e3445588aa155c2b188b488ab1c2c22a92d911b2054c1b9889c88ab1c2c2d8845508b6255c2d9895888b716c437c87070e26220c22a885d0dbe116c45a89bf06d63d144b589a513ae16ac38d8725053e1a5c98389cd1dba266a22dc5b302a622da22ac70b0dd245541c0836b1152054c4a8438186d625aa198d4ef0e121c1c19889c90ce2242a198c70b0e0e16c449f891329de1be42ab85b90b6616dc22d895b13b60c6c96e833111021f04199838109a6146422a89ae87030e1c16f88190a421cd41d083e10fca1f341b5838088b7244c2d994ef0aae16c449f86f908b61c4c44087c1103214844ae831b0666192e32589ec92bb1be42ab870b0e2622044ac8daf0e6a186c4ae4daf8e161ba418e895122aa23661b988d888b7244c2db85b30b721c2c38385b100ea01cc03884d30a32394422d84552529116e03a807100e63944385895904da243222ac07500e201bc6d780731ca21c1c36f86e901b6036403280290b3a164438d92b523e21ad4218924b08721154227845b1d4e397472f8df1008203cc802493fa9de1c1c49f867111e553d60a988a2a9e703bc10d94f19f5a3fc2a77c70900e601c44e994e929de393c385896102a62332a77d4e912422334384807100de53bc14a8daca9df274c0a9926712c153b606d80c900ea01bc3e284cf082153ae1968352a9d31c2c1a954e787a24ab2792c55d1e4947661a9928aa3371c2403a807113eb139c4fa50f98ade4a5a4fac5d70a9927c601f91d921f127ae8cd80809227244c4fa89f113d5539634783110d9927c635489f0a9c701d403980710e1e52a4377834c93e327c433c89f4a5c71a4c971863ea9c30f4491254df8cb25212807c479201d424616b90909f6307c47d854db82e2536aa39c0b328e5) (ReplayFast.packedGroup 6 0x26026cfcd9f1b4155fe6eb862d1bc50d9604c809706c955f60dc821caaf71fa4a81540589a21b5ca02950eaaf31a4431c557789b21074a04885f0d053bfe01b81a9276d10a621485c90b2112c634a830929ae12c42148efeaaeb0b2c07f80b4aae71bd494f53ab86ba1bca111d3ab044555c654684a314c155a6ab48bba94731bdc50aca39148e04d450a556f89364122a27d44f178e19b45e5556d822607dc0ac556b848e537aab4c3b9175d559e0da9540aacb00b404c801d012a432aaaec6f72aba2ec2ab1c58f1df5558607980f11ac1557e632825d16d155768ce8bbc9ef73dec5b5555b8fbe2072aacc6f50dee31645b0825d17695036a6b940ca06340c44625557845e1832aaac2412aa70b4c13955518e7a01f2aa7d031010555362f284ceaa971f7c3ea554988f2551e77688c4aa8b115c1ed49ad881e10444d6954388be44e2aa0c0ed118a10f4951553f83ea3932a9dc0f31fdd458e0179162aa6b452481b542d8bbe436a3f9cd1f1a4e345c68a87f31a4131a637a86f718d129362a786f5285a1584a9d8a4d2a6a2a3ca9ec66d152154ee2b0855d2a7219a4542542d8a9e1bd437b9341149a29ac334942d18b129ae62d856314d554e62ae8561150d2bd657a8133159154d69a086730cd254d2a9bc55d0ac22a2a634cc6518d6199c63455358ac22a529a0c6f50dee4d04336867318c14d0637a86f718c619a463351638e2e1bd437b8715003a026c23783da949b1c5c38a8a4c92135314365489f913e2422526c4c720da458c8044909a682293448453418dee54d462a4a4d8dea29345e0813314f9293633b89ab8ac229d2484c6f714562d7c2b08b72913f153c37a8909135629342b08a310ce619a451a889f146529364d5854f12122c9c0998a36937b132c36949ab8a9e242437a89ab0cd619dc33a89bd113e4d048c1489f8dbe1b841f8865d0dc6150c24e8549040a1c543559539113d26f654b813317a526ae2a789090dea26ac5e68133152526b608080fb082126ae2a789090aba19c433c85611356153c48485610ce21bd41f88a8e93571b8c36f854f0a86152410286f50dc226ac4d6848f113e293437a86f71f1a131c5c449ad89961324648489f80e204b438b86f701c6439c44f49ab8e2e1bd420893571dee184c54249098dea1b8436f86f70e2a1b8c48489bd135a31944d586710cf23184a9b953b18c526f637086df0dee1c54371866b0cee19d463489b9137a54f463549098dea1b8436f86f70e2a1b8c4838b6312122da4339866916ce2d94a9ec3f12a77152432e8543040a127435580e32a73132c3698105082154de37a86f707e23182a9ac6f50dee314433b8b5e8a33012c28c55338e2e1b8c06a94b7a96e178aa98c5170a2a362a7a9c0f91ea54e3e387834c8aff10742bf52c99cba4d1436650e583f63e22829c1ff03f64c525d4c11b13652a2637b90e4917b22f45464a7f8762162c21b48bd917a2a1433b8a2e949b4e3c32e48bd95c622f452d4a418d260b3245ec61f0dea1c1c34994a70e3618e496483b700c20f141e88a67148222f45d4880d104e414c53f84d5151216045264a89883a2a22829c5a106e6286a5d4cfc709fa29fc2d08ba8917b22f44898a8d281e414c526552f8d2618eaa96c103046929361b58a4ca913522401b54c5893a5312a95c7090bc21c8aa94c20306c1549e2739496aa4b1bd434983a8aa4700ec4b855218bd6087aa8fc06701e20b44062551d8a52491a899c2472265546e99c82971fe94e6e08981e9273554662cd85a7035927b62d589ecaa2f017c283551589b247f2a89c6910c81544608d811f0b25543e2d5850c88d31304234550d81320bb4a66550b8e2e0772a84c2df04ed51ee374947aa027192416f901291df121c47755078a2e536a877c38d21dd4aa6020839d087e4aa4a82c0e70101540e0f580f70ebd540635a849d0e4553fe17682ae9d173a2c14c828f1d213a2e74582931d0940362d4850e9c57182c085860c9c4b386c6ec4e219bd638840dc8e2a9c37386c0dc8e24993b378c6ec8de5090e09041cd900c97170914243900c97132e14a7f8b871722199c5c54b85993a2e245c2866d17052e2633486731711327633886770cf23272a7fd4ff194619bc64f54ff8cd619d46535303808a4c0c7365339807e4ce2a7ec29d1ff153ee01f8ff0a9f3087c947c78d0f653956947818302ee3952a7bc28705060cec7a354f5822e0562a77c677155d53b6a3b813ea9a7045c0c854af892a163c92654a18aee511e24a924ca84b07a40bb94f2a843168ca6953bb8aee06b27facff505fd4eae7d6807ca6730a5c03e531f8a2e1592983c39f08fe0f8296cc03b1fe14b4e092816ea573122c9cc52b5840a05b2848d28b11393d4e16b8f5321213f060f48fc102ad3d5604882d11ea94ace16883049d5b3a5c1978eaca52b1f743a9529180a60994942c6930c7149fe08181fd047549d6a23835ea12703dc849524ba68605ba8ecc24f05d60a027dbc1191f6e059a8dec99d00a6033477a5175a75643260fe81dca1170484a50500180a205127c6cc8f18c2157464f4f3789260eac1f948598c8e496c3cf88590cf53b7e89f83e11dbb004400b8ffe9d5f36bc2cb85930c7a3a9e1d293e09d031a3c1634e7b8b36172c2c94e5f823205aa72ec2ef050d39660789299010139462d985f09be3))) (q (ReplayFast.packedGroup 6 0x34fc4028741052a3fe269fc6b713c2129c67184750406284a695c3a52a89349e18891e499db00f4a3c8cec96b72d6c5c1c311057a47925adc31100c61e8c02083b714221c5c37b868f0d6e11cc5ad8cdf19a20ac43f98db91fe21d1c40589e119c62e0c24e8d1719ba10bc2bb858f199a077c0f3895d1cce332a68bc43b1b992e0e672847d27c2129c21d8cdc96b7284418891e500821bdc3f98ff1111e1cfc0da81c10e96399c87d8cf88fe71bdc0be91b31c411e8e1ab8d1a80c7019c37086df0d6e1b1c6fb80631a26347469382bd056201046678db91a2e0b743d18d25097a0fec9b0865d1a42479c21f87f28f471b1c69382dd199e34742a786c71a4e1bd437b84bd096e4d84a2c8a131a420794241843f2009018e6fb86c714221b8436f83110d1e1e8c32f865d00e6123450984bd07d60fec0318d331b020af412391210306336402e888f038233d2031c1e500ce010403182b3057a34ac69e8d3b05ba36ec0c18d37258a3fc2031c063048e448402e936106ae38846b78cd702fa01040e088c280c7034403980770dee34ec1658cd10306093c4478037036a050c03147a380ce0c2c5ad807323ce0a0c8f68035047e34ac3638d3d05ba024425e84b726c2284c69b81e50d02120c3d14b5b9bee1b1c5ad8b83004e006c8904b838d8e37dc5ad82b1057a36e437286b7097a12dc2188a1303ca0d7c5c18d831aa233946c98295255210fc5a0866916b92e0e5c18b41052a351c6698d3f1a960b741ce843f24e12e0e0338d8d0c8e0fec6a78cd31a7e352c0c192d905ba4b125a0cb2106d62d025adc6f50dee34f46948d330c8e0a545c18b65097a0ee45ad4df78d8e1bd437086df061612f41fa865d1bee0a0c56e8d3d1a6a34a4170829511dd37de37a86f70042411a51cc2e114430a543aa4a138dea0c4c347889b205202548fb4a1186220d5c6fb86f5268634bc01f8a110232341c01886df0dca1bdc1858a1302ee050c68d81b503a60d1c6b48cd70502039c04f8d430e9a0a341978faf2645284e50881190236343c37a93431a5e37dc018830b1a0e1b7c37283471ad20a046a1828d04823e5a508c025005600c438b86df0dca1b8c189830b06220d5c710901f1422341c50980e329260d1c6b4828114720cbc6a14a13a03e37dc18883571c421bd49a18d2f144235cc7a08d7101e63a0a508d01f06220d5c37a93431a5e38840908a1103fa3dea508cd0f0dea1bdc68d950b036e2874509825d14213dee012802b06220d5c5108d730dbe0c4c7bd823aa03f37dc18883571c4228846b9802500561b7c189830b02e605f46838d1b209207f49288f7b846617fc8b04f4186220d5c14d8f4102e605f46838d1b1ee307f47d34f418dea28c431684011ad53a0e6fb803f08ea01dc019801f0dea1bdc34786b71d063fc43a3880b094e10e41ed840c9d07126c3654a2186222884288889f1c430d5c6794a219bee1bd49a1802500561c5c37286f70dc60c4c18583110d1e388425b80e329260d5c6978cf3053606045108a29026a2842710c54f022200cc00f802500561c5c71086130c16471c0ff84951d053cee07984ab200e3fc2741c6f50dee0d5c1198d7119e606d490a80f3030214841ed8d6a9c431c5c37286e31c4208eca4982369ccb34bc6798df59bea227a710c6f5268638846fa91e49bef007c18983111bed37d637b8e651bea15442ab8bba9beb39946fa95589ccb1bd473295590aa6324c12e8b809ccb1bd437b85510aae557a710c6f5113e55746768cf919d617b47bd4e1f8aa62db2685cd0b1b1233dca98889e96df31f433b8b6e9b1b387c32386491b19387e6a886451a9137fe1a78cb89bef3bd46de4df58aa62f126dfcfbd094d36f61ab8cb89b7711449ac4db9806a008c8654db78dee050c11983571a3605f46794da185ba4692554c7e308da2a8e00a83de944b289414a828f1b752896742829b1b8125ee14782951b7925264a4897b04320844551497b969e083c5544949945e289410a8a109287049c0d5493d92863a0c49e89431d0636e24a1c29905360a3c6df493d852636da471c1311e823cec471445388a61614a23493b80be24d608c8144925b0da41b5892c92630fd431c48f781a6031c04a8099062e0b2246fc5f5228e210a46bc4a30be92296269855309ed1cee6d088df129225ec816897b11be368447b88d7116624d445295811166025404b85611bee481c39d857491ef23dc46f897b0056007409f893b11ae24c44a1841d1be923de46f88f7127a12f47b848f791be368433b88f69bef37dc71048df86e6237a6fac09b012a025c6ff8e1f1cca07046fa48ff812a025c80f48df91fe25ec04a809722ca076c46f516592f600ac00e9164ab0715cc80448df86de47e446f4e1f8136025404b8dff1c3d45e61e89179139d4596816813e931b168c2b9916492f72634ac188ffa76623fc1b5897a91ff368433c88feab0736844a4c9490cf223da4c6c0d1018e26348fc823a91ff0dac47f50b1812a0264858498dab06240e8fc89031b4219dc49e836f13194cb62b9932cab0747e406880c704661a2c2d3916aab0322cc015801d028936864a793b31b414ffe20e93ff0af53dc604d8095079a11aa4c4c93b06de2622731c6eb0dde197270ccf711c3137e66fc8e63037a388a481c90306de23da741c295053a0a6c7414da186d6) (q (ReplayFast.packedGroup 6 0x48c8784dcd9ba246fc7b3485b88f2216c43387eb1f3a20041f09003073210e49f0485b85ae1af423c86a48743004416b86bd01f211e4036875f20221f441d086a28fef47b46ed4689852e375a1d0c39f07360e8400b801101f211e403684470fee216c3448f8306d24bca6c6cd8d1b9a1af407c82d7060537366e6829d053236646eb90431baa0e246f04dcd9b1a0b5c35e80f90601363632282d70d7a11e43d687eb0d4935de0888e289aeb221c6aacdd303e237826a8c28f1e36375a697c6a51f9e20dc4344a17a0c60e240f594f88a77285c50d855d143d14be2b0856318b1149e29785270de514d629a853b1e8d343e73f8db302f6392a671c0ef1f551e9615187a5248130dea439166975b1684a484b5989b24ffa573d1c11c8d284e5098e49087e37a2509c4410876379a508c0f320f2345a442c17702b512e6a958db680c703dc03481790bda12ac4028801100e3e2c424878d1ef20dec96a40498622018c6de80490e2e1bd4188868f14220d3c68d84b9229a10147359043080e3dac8f28d2319c6350c6b884730c5a0a3c2208b5889730c44508834f0092346c3b78d07097233cc037889f0a2e14546b68d7503fe2212508c31106ae12e438b86f50dee0c443478cf31e3634bc5088d73080a101c7b58d2319c635c4239862d088230dc52e81331759284625c8cf30092346c508889f0a22262c6fa48858932284a25cca111aa101260318a110dee0c44024832d1bfe4004188806300920cb46ff834f19e612e466b89fb0e9a3e7444286c7080635dc6b583fd1ada28761cd918e910b0c44024832d069e33cc25c8cd713f61d3c3c681c100c637fc1048a110e2e1bd434786b71ae222146838ae7229a184c0bf889f1cca424c28881e5249522164fd875310161d3c3c681c101d20d3c0f48171212645341ff84051ada35ac23c90c089730c44024832d00c62872024c063062236f450886f7200212e46e683111a1e0d5c6c68df723b23ee46838d2f19e6355411f80690226221402480910eda0ffc202872d1ada0e6c6b54df786220d5c6c68df58dbe1b941a34dcd80a636e26c6cd0f00c6284418983110d1e36f44358ae69a1f082450883111a1e1bdc8008d8c9b6f126c6db4db98dea41126dbd4df0cb200d41f944b980c60c446de84b90412284418983110d1e21ac5738d8d8e2e0d5c78d8e211ae640246fa8d2e95cf082438b8fe306ae101c7b584051c42338c6ba860f19ae35c40f18473038211042f58ae69aff07a428b815a9aa31bdc8004d0f80c60c446de4b8388f24c9225cc4b906220d5c0318a110dbe1b9437b8311069237fc66b8d07224e400467944b980c61b7c372831109720d2450ecf6b1bfd12e6188835680c70c441ab8b83056602540318a110dee0c4c1858311143a349c7108d551afe341c25c82371bea06d40e58d731a1e35a42ba835b0a223f9225cc6b70972131c2f28173007e1c5c6b880f31aa2182c79d91c708f201d46b644b98bca05cc01f86b708ea12e479d8d709aff0254038904903fa4944a9a81689aa3019c2ff8d7508f6354439e94fa9aa335d40fb809110920b6c6b44d2783a6333250ecd510e2e402437b8a1117064fdc1888d1b1c42018c6a885e50e2e0c4c7a08d710c1e3f8c68381e902fa03bc37a86f70d6e53ec3a187470f1a202c10e84ad036a10e46938a1c9aa32e0c0318a110dee0c4435b8d1b01de4fdc710817d1bea35cc7a08d7129f635443a3876b101635fc4f08d749aff1bdc2ba8fe30a22536c6834d5181de00fc39e8d511ae6060ca7d4d5190021cf407786f70aea3fc44f081771aea14b46834d27a27218b46b54b838622348c69383130622223c0da86f706ae050c5c18e209a4f349c0798063007e0c4c1888d231aa2027c3a68741053602026a8c3570dee06d46db81431c4207040b98d1b03fa341a693c063007e1bdc1888d2706ae348c6b880e70536541439f874b013e06d40a18e211e8206046b94d278dee0c4c18883571a46223c0da8d2702863882695c3711555349e66b888f036a2e0e0e081bd1a3644dc687406397060c440318d22999f01841ed4063999e2e0c69382b11b721bd4445806314220c4c18583110d6e3544695844119c534ae07986f723ea21cc3a98357236634aa6a8c0f30dea1bdc03083db087247d4439875306ae51e4695ce21101605cc2538d0708ea4122667cb831a4e0ac46dc806314221bd437b83111a56333c03083db087212f466f8d3f81ce47d2667cb83199e337c36386df0e41333e1888a1100c6349c69580e7199e47d2695c6f706ae46cc7108d71030205cc6b98f711a0d333e5c18311199e348e1ab8cd6999f10e45c18d27056236e41888ccf19a610fc671c3571ad5334e1ab8d6e999f4d841ab8d70999b015c0a34b5b80b61bd437b8d2a8fe710ec68b86810f47200c3f6842280c7018c07780e71a260af4667406396b6018c50886f50dee0c443d18d391afe348c15e82b100c21fcc66f8db9255e47d23d1cb5b00c6284437b8311170647943d18d1d19b21fcc44781b50382399c67a47a3856236e438b86f50dee0c44347806107b611bc3d186f500c2099412380270dee0ac46dc83db0872284418886b70fe6334c73391f5199600f47f88747101627842538d3f19c603046668f030aee2572669c6f50dee36e41ed84390e2e06d40ef888f19a6) (ReplayFast.packedGroup 6 0x3bd46e8867b1baa399c011803900a60154abf93d31bc225ac6f18de90cf6375408282e700c60ffc6f284790736492c3f087e50fae20dc1de843914264f8421a8ded0aee17ac28e85be80c737a46ea873b00e637ac20485ed02f219641f78a85118237bc071861108fa1ae410180631ba525ae02a8de30c8619ec6ea832d080e37ac0bc83fd1bca145c6bf8f09266521a6140803102d520e608490488edf11dc1ce84228cf720e43b78de50f4a1cec037867b1bd6449c6f484031bc60e6c6ef90431dee55fc010801f2096374428b886912d60a0ca4282e71bde43046ee496b84fe4f4c81d854516d921a682187a523b239ac162476f8ede20e66ef90431bae0a647ea8ddc8edf20e43d285b90edd20e63d2806f020620e46f681ff0e76126481288db211920e66e88d2f10d2190c6f085b103ea19ec6f5851512d6368441c90ca9b431e948f68ddb1a5e37bc244883b282a12342498de91bce1ae46d054158f4a47b46ed80911a5e37bc2448de103ea01a439d8103204a3774a0a8a0e9a5f1e948b094de90d337bc2448de105c616c46e881f50cf637ac28a896b10d212346f486b91a5d21a624487a51bc20b8c39d8103204a377435d86a510d220dc865cfcf141d25ae3d280dd22c20a0c32d872690b30cbc815879f0fd2145c99947a59bb2040c3d28def12d6377478d8ef51bae0154147957f10b21ae464e8a0f87fa37a24b5c96b1bca1aec149904307f2375cabf88588f4b37643d28ddd12d63794507908da0860b124b5c2930cf637ac8938de90806378c1cd864905a6040c77a90430072375cabf8241211919ee20390431bd20ffc6eb867b1bc91e963d284071bd20ffc4b58de48f4b0ba46ec873b020655743d2838d068655bc86547a5aaba0cb46f5806f0e7653146f682e902060c5c3638de912d6379424d8a0f288e41246ed8de103f637441228dd30a2a1e92aaecdeb00de1ceca628ded05d2040c3b78dd10a2a216c18b86c71bd225ac6f2849b141e511c6ed8de103f6091419787a51ba5432e037834303fa3bdc00e801f298a488c0b4467b8cf6449c86550c18d764302507c49b020601bc04c82ed1bc2038c82482df03fe07ec6e88ded065e467c50787731eba5574120828f04e1283e507955f87fe37aaaaed0431bad556632182eb1bb60b9c6ee82ef1bde01a416791df10761aec352554585d6376c04882e71bba0bbc6f78069059e03e423e86bd241154d60fa8069065e4a1c7d08fa91f5e004c13c5287801a003c9435531859e0b9c6ec8de1048a0cbca85c2790ee2490217ec48305f9522e16d8de0a58b048ca454f6387ee37aa6fac1051b3200fc0868de901ca032c66580c308ee11e423d847d1bce37946f68def0a7a3cdc6fa8659065a4b146ec82711ec60202a7cc17702ce3742a49c5110a3a45eaa48c53d1bd93ba623d8ee8a8b303946f491bb020e0fec6ea8d991bd6060ca7e500984ae0aba517c1031baa041c6f481051bba0ffc6f586bf02f217b451a8a2f0da61c64804544780de04140715117a22e22a29bac359036a06aa9b9c1eb05aa2122992c09105b63e82989c0bb018211e423b847b08fa37946f38ded1bde026c79b94c508a6377296bcf6304ed4b1614692b99bbe0ce46ec5197874e465a957c1f524e3377c928c3391ba1492e1f0918f0c8619246f78dd9011252128fbc0f9100a47d635f8d16a3cb3f8c6f551c9840a05a21d0c3a10955469601f914ca2f705bc6e8516588fa37ba8b0c2471bae022489bc24f04b6041416249f9865e378242dc38d1bbd19ee1cd84790e7644dc4b5862d1bba03e435f90790c923764177867b07be216c24b8de71a2e27e44ab485b820601bc82480e31ba207fc9ba467b8c5a01341cd87e10fae255c9898de708721fa43a387e710ae45346cc913712d6125c6ee86bf10b619ea8a6c0f30101216e3228def0c92376417780730fd21d1c7ce873b08f201b407c911f10b6366408180e303ca3e848a3c2d51bc141e683c83e092d7377c8938deb080a378c78d8dd7009a44dc037873b298a37b4174839b020611e40368ccb071a0c5c98881fb03fa374c6e8808f022e14741ef87e10fae1cb44ab82431bce25ac6ed51379bde36346ee8fd51bbd449e1ee849f0a9e102402a8ef6a1c303e435f84aaa19737ac2028de290b7190c0478dd30126379c0488ddb199636346f78589892e4cc42198589139516e619c8dde8743121c43b901707ca0e846f385b910b637b2860c6452afe463c83cd3730cf5418e37886e91996190c32283ad1bc9411e24a8a7ea03f0e7c1ce8de507f2378a801c09125ad3f9635d82e1090e19341498fab10ce1a927d5c64d090e3e747d783e1002e49627c1c0f905c20a444774f7b88964ae27b8c1ff1bd93d9e2c784329e83163c7884e8387fa379251cc6471c9628e2733c1eb1bc1193e6f4864305a6392c665875508f211f423d8de51bde37b42298dd51bc24b7c6e882050c9d392e001800f21c1114e32181ff093201d432c8dd905a60a4c39d86b32076038c6f481031b32391c2298de69c8f024c23b875488a7040c6cc86591bb20a4c32181ff199637843278dd108a60cbc6f195091ec6447a327c3eb07e21cec149864f0c8601d46fa832d2a123ddc39e8081007205a4092948e9c5310e49ac4df783ea374429e908a88a70e8c9f08453199647226fac16f22f6))))) (q (q (q (ReplayFast.packedGroup 6 0x37b42408de707560abc21b8359217121a605d80891bb207946f088691bda08140ff8dd114474cec6ea48698176030c0448dd903ca037c2d884811bce0eac79b83fb1b9a08048e947c78e321b4a293c0f501e20a1e6ea867b1b31094616b9580840f07f40fd8dd11ef2374a044c20704a236642dc808884a3081c06e8ccb04a2149c3e88def1bbe0ce414388690cae5472128c251040e07f46ea80ef0402374c6f091a301ba01f439e87a126b616e41034251840e037406b80d1199600fc0208dd71bc6091c14182810e1e0cfc0af9196840f081c0448a231bde45840318ddd0d7637bc16b867b1baa0cb48d181e51bc20e244ef87ad0f8e0e0a103ca231bde37446cc8527040e0942511cdd12346032c06e8f7105060a0451594df0c860cb46f290791b3205dc6ea81fb03fe374c8cf8ded1bc2288c28f50799ba219ec77a80631baa014c02a8ddd02f2378cabf8deb080e0e6c6f486bf08f241e27b8c0cb00423bd46cc951b1baa43bc7b8551b9b3237440bb956ea1df091c6eb803f049e376c04891a303ca032c6ea8de11bbe0b6c16290ef1bd25056079923f88f625c2511c76d0eea3e8c3f48a23047e093c91f4a238506537c3218de5138b121483142519baa37840ff8ded03f6374c8d180dd04a20a0c1408a2b0c860cb46f78f7909120b8c3b994150f9e20ec07889c484a337546f081fb1ba6468c128824f1446376a103cd9902ee081a044c0dd0502032c04451a3a346374406580dd2a36366477a80210b720a02a8dd1a31ba203746ef951b067226728d1c0dd2b120cb4ac28d992346149c0bb8def1baa546c0fd81ff048e47748cf8ded29be190c6f2851f0a3a12143ba87e907c9562606580dd050200841238ef52a363662ac2d585019609f40a580631bba0a6483b8dd6ab0b032c06e808905054d6e14091d9047e48fe1518ddaa34736640f280dd1996561414d829d1bda375c6ef8ddd133a0ce419a832d067637446f082071baa07ec6e9919f05623de46ed876d0ee60d6c3bf87cf1c1206549218de70aee48fc6f74a2b81ba0a0ca6f8de505020cb432181e5019628ac9ad95851bda12142dc8dd10a3a468aac2c20503fe37441038dd4a6b73bd4202805327a655fc5184a2ba9be379406e82831bd60a041968643019628ac6f6820503fe37446ea82070a2e35fc77a877500aa1fa49998de29457537c6f280dd05021214289935b145605946e8556f9bc23664123951b049e376c128956f1baa07ec6e98a2386ce288aab7c24f1bb60b6c6cc82472a3602446eb803f00ce07940778f7d2ade37b410282071ba155be24284b91bc9546e14d8dd6a6b714540f280dd05060a04a6f8643065a37948d1c15b0eea1fa4831420d9bd6032c06e87d11b3219ec6ea8ef502f200846e88ddf041a376419c8280841b37ac3e88d990cf637540bc8dd10402374c04781db01963bd40298dd700aa079416f82412afe0a3c8d18fff041a2aac9e98aaca3471f446cc80cb1bd63bd433d8dd502f2374401185b101be190c3248de507e6150439147d19bd646fc0c181fd1ba9149e3e88dd503fa46fc2938dde8fa3060c6ef8deb0a4f3fa434b80dd0fa237642938dd106720a04143886904a614c49ad4fe9890e11f46f28eef87f637a23e8c647052a0b840f287d11ba207f46ea80ef14711f4617081e502ee37540fd81ff1ba637b46f0808f065e09dc7c3879b0f3e03c43e687d1138b3fa46ee452782ee37540ff8ded0912377c0a591bf00d23bbc0798de90a4e27144338f9d20c60fec6f250638a3a0f92777cde105c607fc6f6848903f6374c04781e50ebe1f444e2cde105c607fc6f684890196037429386a50d6e1aec7778ddc8a4f037c06e8ccb0c86191414189c529ee3794129852720c540e60088ddb07ce190c8f642079b3203bc6f081e501ba035c0688ccb040e37bca8d90390536375c6ef8247133a479cac2833b066a0cb432186511bca1bccab78ded0406374c8cf901523d61dd47838de30fd21d0c8cb8ff109de002443b83e11bd211fc8d15039aa36081c6f78d9901de37840f280df01ba019c6659039065a3d3c6eb803f1cba0a048ec807d0c86195c32c8ddb0e823d1c6f29325225a12146f38a7f1bd940e61038def1b3203bc0f295891bae00fc81c807d1ba61cf439f82030ed61f5c6f6888502ae144428e8515002a37946f5865907ee3cdc1fd8de31bce255c6f45589840e37bc6cc80ef1bc256146f2956f1ff237b439e82030ed640546e9551b9b3237840f280dd1bba0b5490c832d1ead48666cc8de107120b54077899d2a36375a103cd9901de081c6e982032431561e8ec80911bb53d5e0778389053a3d5c1c1558581ba19648ee556f81de079428e848500fe0b5416d91279bba3dfe1588dda840f492c0f28d99011e081c6f28645090e1cbca0a829b048e375a103c2090296062c103808f2496037c6cc8ccb224e00d412385351bae0fcc14d865b1efe3d1c2418a7f1bcd449e08b924b01ba3664a0a847d1bd255bc89355818d760c12ab7c1e501ba36644ce832d23d655761fa8de2a82b045c04781e501ba1d62925c2e31bc1449e6eb803f053640e4865c32d050143060798970a11b3bd46cc4fd589360fca735c73b1a5e37826d0c24f23b216e40314d2f85aa0b8c6ee8def021a1244812496b892a37b2460c1f52649018e08282e70506) (q (ReplayFast.packedGroup 6 0x492c6f7535b82ba3c24462528d859e00c494682af2916376a946c02b059e00948098033003e00c466593ad251a4cee14193378ca252b2946c0330056009400f93ad02520d8291acd990bce4a346ee8287246a53ec7fc8dd7052a479c6ec523588f60a1c39e87471062202c91a84a4a51b36642f3847b050e53f480390e0a46b10e42a585770b79474e04481688f4711f424f8de714263f04340839d0f453ba60f68ee8a2c30b8428e864d2a153d5e23e8487090637a46f28de7013621fa442cdd503d20cb40638ddd011201dc0bb810f1bc234bc7ab47f783ea01a4143817722c2467c39e87410fbe1dac44281570a22003400a91271bde36dc6f2847910ee4c9432187f6a33f0a1c7f8516183ea01a414380030012001401f81571bae1dd47c591e70fd2190c43b8de50cb237bc893c47d05c63e82877c29109b942e66f286451bca0e6c23c83e11f3a201435c89e0a0f3378c6f2839b08f201b404d82870112125483c8def21723754877806f020a40948148dd91bb6378432681eb29a24c92877c49f081942e624f80890cf6042420585ff10b608ea83cc495093e02241749075a88e1032106c7e91bc60a1c0448ccb041a379423c8b8311fa42ac85686bd1ba2144428984391bde37b491a8169256a377c1918125251908362f682870d7e08327e0c287093e379c509847709493ece24d808905d21ceca234fa585d23eca6bfc0ef1457060c7f84a238f3e3ddc3f4873d07c200240414a2183f237823e8d04b1bbd0a9616e82a48f4b0ba435a446d81223e9213ac46d07bd081e04482cf05ae511c6ee40bd9eba48e2044c2071bd20a1c0448dd9017a11ec6f682751b320a54511427594563794aaf80891bb2081c6f480bd08f637b46f082051ba20cbc0ff8dd50406467c5158de508ee379c14385ed02f244047e087751afe202c35b820d9c5212b205ecde1040e37a414382750fa2366405e87a51baa28ac6f280891bb201ac0f282df018a1e345108dd1040a37b42f58ee90d6e35fc11083ff041935fe06580dd070e0e2418b8ddc841b08141068dec944302246ec806b040e37a414380bd03ca0b7c7d08faf14563794197827900260ffc7c2895782f237aa05ec2071bd20a1c5158de50112376404780bd1ba608041018dd11bc237b4a9a85152abd1f463d28dd5040e37a414380891bb21f440478003001a374c1008dd11bc205dc99b91008fa3081c6f4828704ea02246ec81e5052a468c3aa47a5840e37a41438275011237640f287a503f636646e98de1011e0b7c510428781e603dc14342758c8628ac6f282071bd21f446cc867b1baa0fe41ff8de31bd617b46bf8a2b1bca081c6f480891bb201ac0f282751e6e144483a80c5109220dc40084a50872152c2bb85d90b7e37b213ac2071bd202246ec806b03ca379c509839d094a201440087d91092255c16c82d304e91f463e890758112404e8d18dd88fa3190c0448dd920261f4414a9161000641e2809ca2b1bca02246ec81e507ee378c14a804112e235fe0498de72a563cda515c2071bd202246ec8479145637440fe8de11baa0b7c07b8d7f1b32192414a872a9f2f01046f14e838bd6170a6bfc2071bd211e45158dd10402374c04781e50112376403581fd1baa03dc6f082df018a20dc7d08f9d040a37b47c88deb0a263f3a515c2071bd211e40448dd900d607945158deb1afe375407b8e830a3a37b41018de11ba6467c16f832f011e3e847c28f9d02ee36647c8c40520ea378a741cde1040e37a46bf8dd508f203dc0448dd905be1924a9a4d7f840e37a423c80891bb21e940fd81ff1b32374c6f68de101e614747c84a2b840e37a423c80891bb2145c5158dd50f4a07ec6cc8dd31bc203cc7c84a2b840e37a40f280f70bda05e46bf8f8b0f16424c1b88220840f02246ec82071b3228ac6ee8d511d0535fe0bc80891bb227e46bf4e83945637741038d991f2e02246ec8f1b1bc2375c16f82411d0609ca7cbc79f0fd2081c6cc80891bb2101c1fe84031bd637946f186492666144c28b8f971bd928ae1038d990cf637540448dd903ca0a4c16980f5080e0ff42018deb1bca378c324839b1dbe28ac242879f1bda1fa410283e30a2e3742741c6491d053e5e1028dd090d30e1c1c14275a24e375a103c0891bb20a5487780ef1baa07f40fd8dd11ba637841978275040e3e5c78380070e86020a13ac0891bb221a487780ef1baa07f46e881ff1bda378413a90b91bc909d619782950c921474809801704e943be43480891bb20a540f290ef1bca192476f91a385be37828b0c0891bb20a5451191611bd943be8778de7012602246ec8295144637b443483fb0fa245867fc874120d341a46f050ef8112376414a8a2310d207941fd83f50fa2378c7fc80410e7e1d143eb8857147237bc83c82d905a6376c6ee90ef221d41e63e880891bb201ac0f28f7d011e374c100907894730a541708a38a1df0fc432183f51bc60fec6f593591e2210e425d844d15c643bc124957f0cfa31c41e050ef81ba4dc415748698112376414a80bb144637b42428de510d21cf47fc90b987f61f42511c0891bb2079410281ff1ba2288c6f050799b9a3782515c0c301123764324848504ee37b41028f7090d33ddc3be80c30112376443486430f2a09cc13b8ddb047e004c5158f7193f23742515c1e501be037410082051ba6) (ReplayFast.packedGroup 6 0x3146f68def0f9a490a17ec2131ba207d4034924b022200cc17e8dd9065e107c23a84990936477c6f687831bdd0bf617e8dd30252049c1098dd103ea01a40188ccb0cb61a8407084750932126c14491df1bda37bc19687838f9e490a350cccb05fa374c09381290cb61a846f38091006600c41f987b30a22120c3c18def065a23b2350c2fd1ba604a409380330062332c24986a11bb2196c1f985110f4e1e0e1098dd103ea492c0888fe70f551a862498453842637440fa924b022200cc197841f86ce1f2c1c243679f163ebc0ae907d24710bf61098dd103ea04443c181950aee547408882131ba207d43c18195249602442bb86a106ce3764197900b1bda0914034803305fa0fcc2888fa92482107c86e42fd8c860bf491c8def0f36114c3e691231ba91a8624c84931bda15e46f343678122492c1098dd103ea01a40c58785018a3c1c8ef883b006600c41b38def0f66190c7888de70d761a0435047b3842637440fa924b022200cc01883f30a221ea67d487a7865a0a121b3c2ef0cb20d9a3c2c213006600c423a878511da196419193a507e51e166f784832a391e0e1098dd103ea0244034924b0f021e0c3a08f8b018a0a9c6ec878505de37bc23e8de907ea0ff46f1879da23e36623c2c475042637440198025005600c404480e306ce19646f7847d28b10d9e14483f3065a144492042a78f0a1ea4aaf4213a496044401981211ba6023c10987b3054e37bc17482ed05de37746f08ddb1bb2149c1ad806b06ce1e746f287f11bda3f3c6f38e0909023dd23cec213054e37bc1778dd905da376c12281211ba637841ad87b302221e740ca87850f520a8a3cec01f042603341538def05de37641748ddd24963bd46cc806b0a4e1ecc0908dd3011e15dc3ce873f1fae11fc23c8de71bd243bc7718f968f3b084c1538def02420bb46e98de11bb60bbc6ec82451f460a8a3aac29121190d9e10982a71bde0bbc6ec82ed1bb609141748ddd0a4e378407081211ba60494091924b1996190c8788de5052656143ce8272854f084c3aa8ddd05ca0b9c6ed8dd9054e1e5c1b386430f2a354414a8d9886cf0a9c3cb82130eaa37741738dd900d604846e98de105ca376c1ad824502460d9c3d9808f24961e9c7eb8a391bca193492c8d511b3201ec5274a3984260484091869701c200cc1f98f1d20dd0a9e0908dd304261d546ee8de105ca376c1ad82e71bb209143d980e1249604440198fa30efe0a9c0ca86812afd1d5610980e1024a048c019803119961d546ec8a391bca196c1f98163050928e63aa8dd90a4e28e46cc829d1bbe04846e98123024a492c0188339295a0a1251cc213019a42fa3aac2930a4e1ecc0908dd3011e492c3aa8ded091228e46cc867b1baa01ac293875d0f6a35546f04a398f6628e23aac52724961d5423e84871bd237941fa83fd1bc63664879c6bb1f574a6488f4f038f6a0c023aac06b0a4e1ecc0908dd3011e492c3ae87b51bc21d546cc867b1baa355635d89de8eab1ecc03581211ba6023c9258fa10426038401987551f5637923aac53d07e6190c3aa47b382423552262c1950aee10da109cde10242374c09181110062084c3d98783098a127424b90f31bd913163d9878304261c9c0908dd3251a37640928123005600c466584c50c8643c46f2956f1e0656160f8924b022200cc1ad90032b03065423f957f8aee10dc6f3556f81120a4c14a8ddd288e3662262c03304261c9c0908dd3011e492c0f8928d1bb201ac091802b004a022407184c50eba1ea4018951b1bb6557e12282a2a1e7379c704835b1e0513162628ded090a12046f28de71f9f43cc7ea44c58fe2379423c8de9098a11fc6f344c58d6a13149f047f18a7a3f523d9c2130e4e04846e981f1251a3764035808f024a048c9258025005602246658743018a11d407187f11bda1ecc23c84771bca379c29e90f11e6d1ece09182130e8604846e981f1011e492c9468dd900d61c9c062802b004a022423a80e30fe237b43d9879b006237a48dd903d020e37546ee8d9907120a4418286b70d6a190c3ca8f028fe311ec2428de91bca0434a2c8ddc8e4f0094015808901ca0a1c07184911bd1084e0908dd303e2048c0888025005600c40448def0e4e039414380e31bd21234247848b1bca37b46f3857904261fc44ec8f03aa36376a109c2871bd2123c6f6848b1bce15e405d8783106e06442e081b50bca084c7868dd48e4f37bc0908dd303e24a346ec806b011e492c39387a7018a3e8441b8f9d1e0614447e78a091bc93f3e28881211ba607c4012802b011214f42988ded1bd617147e785770af237a46f3901d0a953c0e0908dd3011e492c0f8928d1bb201ac3d3875d1eba191c9468dd90246048401880892a36376c91c832d02d91e9e09181210912121c2418ded1bca379c78e8f368e4f0224393870d0e1e05b2393cdef0242374c0f8928d1bb201ac04781232496044401980312a36376c122835b0f4e0a9c3408de72abe03143c181950aee3c0c393555f80660094015808908ea11f4218901d1bd11e9e047924b02221e9c7d187831fae065424384830aee3794a8ecf111bcd546e1b082aea51b16e4946465b8ca6196c379550b86b20abaa56cccb266e37bc2438643011e35d4397548b9bd246ec08681071baa37746cc817729f94dc60188282a51b00c4140524ba51a))) (q (ReplayFast.packedGroup 6 0x107e0c78dd30252332c2938ddd05ce53dc3218366854f09446ec865b1bba149c19682131ba207dc01882852ab20a02128c2131ba227e41538ddd018a37941288def0c9a107c1098dd103ee1474925811106ce4a1c7d4441f818a37941098dd102220b946ed8de1065e107c28f4251854e37741098dd103ee03146f2851d24960444174872704a20bf60c78dd3006600c404880931bb60bf46f342a7842637440fb80c51bca1474034924b0222149c1538d990cf637543d38def08a61f8c3af81790fd2224e7c88dea88a700c40488ddb08a653fa3d3c527042637440fb80c51bca147492586a18c9a0a4c0ca4453818a37941098dd102220d646f0832f0a3e3f6489142a78a4e084c6e881f7018a379428e818f1ba6492c0198031052206543268def054e02440498ddb1bce0bb417ec497055e06a421b42a78426374492581f7018a379428e811104a327e47d44195a27e3b741f3418f831e06546f782511bb2084c6e881ef011e03146f2924b02220094015808905d21c9c15380e3288e04240868d991baa37a40bb847913f23e12153c1951bde084c6e881ef011e03146f28069249611d424b849d0ebe379c6f687e9073e14741ef418f842637441288dd913f237746f082a70a4e09446ec803108a60bf40c7950b1bb5114e0628de504263744012802b011211d423c80e31bd2041c8dd8d9925be3752153c527032a37bc1288dd9042637440f780c51bca044401980e105da37846ed832f06b60a9cac082fc832b09446ec82131ba206546ee85270d4106563d380e1018a37941288dd90c9a084c6e881ef022202241728ddb1bc20914a98835b065e4584288851713a2114c6f68deb0f2e0a1c3bf8de925f606523d3c0c51bca09446ec864d042637443d389f906cd1e9e1098dd104a23764350c9f908a703146f28487042637440f7924b011e01a43af87e90eba3d741288dd90c9a09e21bfc75d0ebe3d743f48279a14609e21b3c0c51bca084c6e88111004a00ac04480e5050e038c6f4848f091637b44498de684a300c412883670a4e4c2c6ee436784a20d9c018837f05d60b9c6ed8de11bba1e9c17e437f84a24dc21b3c0c51bca084c6e88025005600c40448475090e121423c8def1bda37a417794cd207a0a240718107110a36620c7c0c51bca084c6e8808f03de04449258fa90a2e37ac28e8ded00d21d743e78fd70efe446c1bf818f1baa0e1c0da905885fb03146f282131ba2023c0f7811124963ea428b8deb0a3a37b4034875d0f9e3f5c3bf90b306b641ac0da911b070e41646ea42519bc2062c0628de504263744012802b01120944177872705fa11d423c80e31bd246eca45810d020e375439e8ddd1b321dac80a8177065a486217ec213018a062c12882ef0e4e37440f7808f00d2492c3ae87cf08a63ec41c28ddb06b247ea128d4b11cc61974376812a841b12346f440c5841a084c6e883670d42366412882fd041a0cb41098dd100d200c432c8fb923b237bc6ee8ddb0d76149c14e8de103ea03148ef83750f6a4aca350c2fd0c86083419682131ba200c433d8dd503d21a846f042519bc209446cc80c105fa190c106832d0426374401886a1865e37641409545141d0946106832d0426374401886a104a246fc7f48def11da0d9a350c475041a0cb4015803101121a84066829d052a37748128dd88d430a0414a8dd884a3094405d8ff884a311d410682131ba209446f484771bce1a841b3425188ea044406082131ba21cf43b581590a220bf4106808907f637ac28a8ded1076377414e82510992178c8b788bd0aa2155c53742518e8a1ed405d847505fa08340128089115a376432c88db1bde37846ed825106ea0312456c20d04263dc241dc2131ba200ac044810d1bc240941978dd88f0b07d46f042fd841a0cb41098dd105fa0d9e4fc8dd885fb00c4142420d84263744034924b0222083423a84990926123424d8ded1bce37a46f781f701260a1c3af8fa9101614546f583f71bc61ae468b420d84260d9c7838743041a36643c28dd905fa37743d991bf07ee1f2e88f8de28f67149ca7e46a1842600c423e847b1bde37b447683231e8229fc09542fd8062022417e82e70d411e161068d9906ce3c1c3a187731eba492c3c187851bba02ec17e420d86ce1dd4405867b07fa0fe41ff8dd51bd2378c6f585ed1f8208346ee82fd1f6645923c2d24b052a1dc63b880808f070a448778771800e09c21b3cde1042637449258111006600940fa87ab02ae14441f9864306ce36648df817707ee0fec6ea8de31bd24c4c020828705fa1a9c6ee8dd90d7e0a7432c89710da2247a353c2951c963e1a1b3c67b07fe255c6ea42fd84263744034924b022200cc17e82e905ce0b946f78dd91bc2376c0fa809106ce3e841438de907f6191c91c8f5d07fa1dcc6cc91bf2201107e3b8923885fb084c6e8924b02220094015808901c6511c07281091b3237540bb81e902ae3e1478380031159031604882131ba2492c088802b006202240fa82fd1bba107c6ec82e7018a4094a2381091b3237540bb865b1f0a1a867ab8def0cb20a0a32dc2e708a700c486540c585fa377420f8dd905ce084c6e881f5012201a4925803108ea1264249849b018a1d746f68de71bde1f3441d868124860cb435386430511107e1098dd103ea0244034924b065e114c23a84990936) (q (ReplayFast.packedGroup 6 0x12646658ddd0f4e0fcc288853d0a6a37448df87b30e7a1dac142832d0f0a056a3d3c287006a0e641d183ab1bc6379c23b91ed290a376c6f786bd0fe51d7624c83f70a56378c1f98f37008200bc6f387591bba0a7435f8a108eb3022432d90248eab0d64891472782ee49c232dd345021237540868de90c9f377c19683391ba21fdc6f045c5807e03946bf80811baa0a5c0848ddc88a70a44169852700c602243a08faf1ff21e0c8df841f865a059a1c1c49f0522149c327437f9bc20d9e6e881f51b990bf64348de0857f018c04490a8854f0a9c6e8873b0a4e37741438de9011201dc13c887f1bca03bc6ea80e5057e433c11d8fa71bda151428e88b51da50afe2938ddd01de216c6ea42a781de37542938ddd050e37a404491bf10b63e9a13ccd990a4e37741438de90176018c04482e905ce0b946f78dd91bb6191c14a87950f3e1fa413c8de5231e2824511839b0a22378c0b48401237d09e66cc85271bba0b9c6ec829505d237bc32382e51bb61e543cd88370f9a378413c821380c602240b481670a2214f41968ded248617143cc83590aee084a13cc0ef1baa149c6ee82871bd202246e88ddf071a09e47d391be84f3149c6ee82e71bb23784197829505d237bc32382e51bb61e547bb873d0f363c1c05b8157000a020a128c08901ca0a1c6f4873b0a4e37747d28def10fe038c6f2848b231e0e7c6f342139e96374a0c7c1ed23a1031639d8075011203120a8c0890e7601d42408de7018b40749ac40bd821a3e9203fcdd51b3205dc03f80bd1bba1b1c6f080751bca11fc6f380bb018601cc6ec80c908ea332c1978ff71bae0afc38d85f9089a133a03fc73b011201fc174903c817b01cc05e407f9baa36646ee80c508ea0224071807f1bb222140a8415d8f161d046bf41519b3203140bb9218818b0bbc05ecdd900ff4b7c6f04063806603146f2818f1ba6018c23a848508fe0d9c6f64063831e374c1098dd124960444012802b011209446f6807f017a05446f782fd093a038c0318de92376413c0838dd51bba36640bb92f480c7018c0ae8dd480c703146f281511bde09446f680630cf636641098dd1249601a403f80bd054e0bf43c2908e80c705446f780631bb209446f68025005605746ea867b298a36641488ddc82bb02f40a88def05fa09446f682a700fe018c6ec80c51bca084c6e88069249604440f491130fc63e846cc81791f3a224a0a8c0bd04a237b403f82131ba2018c6ec82a7249603140a88de4817b01fc0318dd9018a37941098dd1249602f413c81511bdd02f6070807f00c637640628de50426374408880b7050e149c6f48ddd10760ba4172815d1bde376c3b9864d017909e603f80631bb2084c6e8924b02220bb46f08ddb03ea0cbc81941518c9a54d46f0407f80c637641288ded018a37941098dd10112144428b8deb00fe0a1c29382a71bd2377407085fd10760ba417285e31bde376c32692392586054203fc2131ba21e146f080c51bca084c6e880631bb20cbc03f837f1bde0bf432482131ba2492c0348fa11f5e3e740318dd9018a09e46f2437f80c637640628de504263744034924b0c9a0dfc1288ded031e374c01980931bce09de24a827680ff09446f6818f1ba600cc070807f01260d9e6f382778b1e10da03fc07f1bba03340318dd904263744034924b003e3e847d782771bde0bb46ed8755205509de0628de524961934149827680ff018c6ec80c51bca084c6e8806924960ba41728def1bb619340488f592471018e031807f05ce377429382131ba237840fa955880ff09446f6806305d6376c1778def0122492c1738ddd0a4e084c6e880691bc207d43af87f502a221243c3875d0f9e03840888031011201fc6ea83890f5207d428885e30bca08840a9838282a3063c6e980c51bca15dc2c789d91bcd01fe03182eb1bb6024492582e71bba149c1098dd100d237840fa875f0fea0bbc6f780e104a237b40c78dd3018a379403f85110a2e37ac2ff83e71df6379c2bb89d880ff018c1738ddd0a4e084c6e88de103ea0bac6ed80912496044401887a880c7018c0628de504263744088803126e2190c1f287e51e0e0a0419687ab1bc1018e03f82511bda063c6e980c51bca084c6e8924b0062144428b8deb06ce05442298def00c636640bb8dd50bfe0f9c6f3841f1e31114e0c78dd30252049c0188ccb26750d9e03f82511bda0a9c0c78dd30252049c1098dd1249604440188ccb06ce366433d8dd503d2018c6f7933705fa0a241968f8480c703146f2821300620a040318d8d1bb90d9e1098dd10a2201fc1288ded054e492c088803106ce1e143ac43e7892a558a1b3c2511bda063c6e980330112024c0018de71fe212542c7842f0e8e178c21c880b204101fe1288ded054e063c6e980c51bca084c6e8924b022200940158031011237a481d848f1baa038c0f481071b3205dc03f85110a2e37ac2fe85e30b1e379c049875880ff03146f2924b00fd0a9e012802b0112039414380e3091e37a2128c2511bb200c415383e70a4e37741738367083f190c14143e79bc2107c0628de50222084c6e882a70a3e1dd43f48f8b04a237640fb851d031e374c0938069249600c47d493250022376c1f382eb0c860a243858346883f03146f2811104263744153851f0eea1fa47c582511bb207dc28e80692496107c7d493252071) (ReplayFast.packedGroup 6 0xe2e35f87ad07160c123d7c06b1bca041c6f48479020a377407280cf019a0e14321873b0cf63754ab782d30f6e1fda1c2c06b1bca1cec33d8dd5070a376432487af019a033c0728105020e55bc6ee8de90fee0b4c23c87b78f524b0476f47af80d637941c28dd90c92081c6f7873b0cf6375403780890f5e0d046ee80bd05d21fd46f480e31bce11e424e839f1bda0f8477589e08683376403582071bde1cec037808905260d040718491057e37a21a0c29300d6379432482071bde19ec6ea82ed0682376a3d7c06b1bca0e146ec8649040e37bc39d806f00c602243d18ddd0d7e0a4c6f484910806038c6f182ed1bb6378420387951bd61e7c42c87e91ba242a499947a380d637941038def0e7619ec6ea806f011202f417487f51bd2038c6f3828708f212741cf8ded07c217ac7ce8805094a4704312c0551de90e161038def0cf6375417791ed290a47747338ddb0042375c77a809100d6379403680e5020a041c6ee8de905a20a6423c942a80d7081c6f78fb31bba01ac0838de90d7e0e146eb82990cf618946ea4385870a081c6f78fb31bba01ac0838de90d7e033433d8dd523ba376414986258c4a1e5e40487b5107518961c282071bde3ecc6ee806b020e37a435f85270cf637543128fd5145e2784a488dd0870b081c6f78fb31bba01ac0838de90d7e149c39d806f00c6190c32c8dd905a60a4c1c287b10f6e3ebc4058273047e09046eb80530da300dc312c3a307561b446f14385840e37bc7d98ddd0cb23764149806b020e37a435f885a86831e547d787b1107501ae1038def1f66377424d873b0cf63754037808901c60b3c17782ed1bb2376c6f08293048a01ac32182731f5e1ec44ef86bf141d01ae33d8dd5040e37bc6f081eb05da376c0488fb31bba0bbc6ec829300d60b3c29383fd1bd21afc4ef87b10f5a3ebc424902b08ee11ec1978de71bda37441d587f0840f1cec0378063040e190c32386451bb237948f68ddb07fa37a4143847d0d720d046eb8053048e00dc1cc83a30756378c3f98de68683081c3238dd90c860d04066913705050d0610386430c8a37941fe8de90d7211f414386471bb247b46ed82dd0e7619ec6ea808907f20ffc6f18deb0bda12ac3d1880909261ed48128ddd05320c02103c385040e37a420183411bb218946eb828f193918961038de9070a379424384031bc60e6c1f087e71eba0d046ec8fe51bba0ac46ed8d510f290d061a0822d070a379424382071bd2100c6f1839b07c21fa4036867b1baa47b46ed82dd1cce1d7c2938ddd23ce1e5a1a0c3851bca121c1038de90806378c1cd83e11f3a01b434b873b0cf637540378063011219843d78053048e00dc312865d06821c3c6e88f4f23b207a46ee8ddb1bc2149c99247af8d2e0e143308de5090e081c6f484031bc60e6c1f08f9d020e01b433d8dd500de02246eb87971b42236c6ee84b70a4e1aec14c891f1cce1e6616b8fa08f2f081c6f484031bae0e146f284871bc60e6c1f087e11f46041c39d80891bb60b14121902509160a946f34207840e37ac1c28de51b1a377435c82870cf637542028de30ee242e47ce8ded100a41e436842078f2e08b41c28de50d720a1c243806d0e7619ec6ea8b83100a202c7ce83e107ca0e7c28885130a2e379c6f68dd10f5e1254103875e8f2f0e146f28d8d1bba041435c8287090e1a5c39d867b1baa022433090250f2e378c2028deb170620147ce83e107ca0e7c289896b1bcd1e5e1c28de50d2e198439d80891b1a377408290250d720a1c33d8dd50ee242e47ce8ded100a1254368cd171bcd0e161c283ef070a12346f486b90cf6375424c8ded0bd61b4464a83ff0c211b461c2848d0d1e4dba1c2c73b00de018c1c286d11bba0a4c14c8dd91bae014c123803707460ebc94846d1870a1cec0448105204a35446ec43858e7602241c28dd90da2377408290248da319ec6ea8de103d60e241fe8de908fa1aec17986971bd21b4448f891b1ea50e1639d82070cf637541c28ded03da37843cc8ddd0a4e1aec3cb89de8f330e146f6867b1baa07b4244873b040e01bc04481052052376c8018287141d0e1633d8dd51cce1cec103867b1baa0e146ee85270d7620ec3cbc06b0e7601bc03187b10f5a3ebc89e827324b6379c11f8dd70756014c01b43858e76081c0378089020a40a46ed87951bc21e6c3e68837070a0cbc1098dd0870b1e543cd87cd0f2e1fb403180890f320e146e983591e9615dc2c78de70906407c7cc47558eaa06aa42dc67b1baa20ee4ef8de08fef0b4c23c864921c220147ce8faf21491e9e23c81e902f2145c3d3801115511e9e0bc87a68feb125c17494468f67018c8e947af9baa02240f681e71bda374c24a91170b1e178a3d4c67b1baa018c2f585ed23ca37b23d3c1e90a2e09d23b8c47920e5107e33d8dd508f212746f685eb21c10afe6f28dd905a60a1c23a8d8d1bde125c24e8de71bda0afc3248ede857f018c04481ed03ee37546e8867b057e366446287e70fd23d743a3841f0ee111b66f7849d1bda01b41438475049e376c1688a210d7e11b23aecddd0d7e149c24d84931bde379c1418247049e375c6ed82990f5d14d60ad8ded08f60a1c8f38dd7007e14d424d84931bde379c14d86b9010228443a38de3101612ac2f38f628a6b196c044922e82b7022424c815b05ce196c917415b8eba)))) (q (q (ReplayFast.packedGroup 6 0x379c6f6807f05fa3784148832f2a121e6c7bb8f070e7a1eac00290ee85fb08e46f486010a22145c77e83e71bd616140f0905a85c301ac6cc820702de376416982910a4e23ba15fcdd1040e05bc6ec82d300d63664148852700ce0afc6f7864d090e1a841168fff1f0e212400381532aa10afe6e882391bd2081c0b78dd905a601ac6cc82910a4e0bcc0448649045a269c7f98fed1bce37b403f82bf1bb61e547bb873d1ff2447c8df84011bc50afea869331005227bc9f0423987ba081c0b78dd905a601ac6cc82910a4e02247c182bf08f237bc11c8ddb01320bb407180711ba21e1444a828980ce21247d08971211e1cf47d780071ff2054c138423984723782122c587035908e60b78dd9048a024423c806b1b32081c16982910a4e019c031808904723e848478faf0a220b84138423988f201ac6cc820702de3764169829100c602240fa8dd1047209c43cf8f770e7a43bc00481690a22438a11cc1f505f905be14482ef1bde081c11c8de90d7a11f41758ddb0122378416780d300e6149c0358d9900c602241b38dd7048e0de41838de5070a37b40ad864307e209fc0b78dd103ea55121c2c06b1b32019c03181f9247e212401c88010da10c1e23e852700d636641c28643267e0c1c123807300d636640318039008200dc6f183c504c90e1635e838507150de60358d99053a081a11cc289040e01ac6cc829d05de37bc35d82cf05de37bc1758ddb1bc20de4293806b1b32018c044823907421cf43d68ff913be0c146ef8dd5070e3e9c82591be87431fac3514239859e0bbc6f782eb1bb637841bc806b1b32149c2438483091237946f38ded07ea378c88f873d0e8a1ed44ef83051baa0e1c11c81b5216e3d046e9437980d6366429386811bce3dec8798de286cf0244033803f052e090c040873d0e8a1e843da91911f8a0d9c17f83790d362122183d2af12e10a260398089051237a47c78de707420c1c6f243a1851237a40398089091a0e82183c2891bd201cc04483071bda123c1d0c73b01c50c1e1448de900e6081c0358d9901121cec07184911bde191416b8a211fe50a26039820705e601ac6cc80890e760a7407183070eba37946c68def08da127424b82891bda379c1968a2124e214749ad88c5000a107a183c30707de3792183c64308ea01ac6cc82070d7e0a7429380891b1a37bc24e84971bda379c80b87e71f3a1ed440290e113c217946ea823b070e0c1a1c5c52700d636648a6800910ee3c0c3f343858d7a11e40358d990a4e1cf43a387df10160e821b3c2d10601081e1038ddc8683010450842fd865a35d46e842e1865a0cbc8bd42a7a3b23d3c16542878c9e375213cc39f0e69097ea7c8dd48427179c862914c841b0a34120803f229a097c3c98744840f01ac6cc806301121cec1098643040e09e46ec875923ce0ec46eb803f041a37943228def0102125c24e873d1bce37b43ef88c51bbe14749289492841b0b9c0358d990a6a083213cc2130e76022432386491bde3794128c2e920bd084e0358d99042601cc6ec82951232084c0358d9900e6376414a80751bca01c41538dd100c602246f094e305be0d9c0fa872b0cca11e4a7c8ddf1bd237541c68fa684271cec0358d9900c602246658213052a0a6c1038dd91bae377c81282e71e9e091c19d833908ea0cd415391971bc60fbc6f291150e4e4cd46ea4213868237bc39d806b1b3202241c282871bb2198417082512052038c6ed82790f2a37843cd8f770f9a20dc39e8ff9042637448df81f5065e3fa43534287870a0d046f7873b00d636640318089204a11d41f78de51cc60a1c6f4848b091e39ac6f38ded05fa3d3c6eb838b02ce0a9a17ec06b1b320e7c8c787e50f9a024c173808919960cb4510872f01de375417e9310850f01ac6cc873b00c6332c143838b1bae3d3c123870f232e378c3b88041083f1fa43a3914c870b1cec0358d9901120e146ec875905ce479c6eb83b10716379443f85351bd10ec60358d9900c603bc15387d11ba90e2e0358d99007e11d40318089225a02046f3873d092a1f7c6f683e520c649c4a494385868237bc39d806b1b32022417082512052038c6ed82790f2a37843cd8f770f9a20dc39e83851bca121c395438580d636647fc80810082084c6f183f7237d0946170873b00d6366404480e108ea09443958de510fe12642498de91bda379c5108e4684a301ac6cc806301120a9c12887e71eba42840b343418e7601ac6cc8089017a0ba46f480e3050e11d424d8497093a37946f38ded202e024c7ce86b1040e44b401f8dd723ce41a46ec420780d6366414a829b1bb2479c6eb406b870a190c1c5806b0f463772035c38b070a190c0358de5040e37bc39d806f00c602241a08de90922100c0718de305de0bb41cd8dd91bb6378420382930f2a37ac3cf88590fd2374485483e286830e2c1c2864300d637941038def0e7601bc04484790d7e0d0417780e3092e107c6f38805073e53421c5c3850c8601ac6f282071bde1cec03780631996033408281071bba37a423c87af1bb2195c1c582991bae377c029899d048e0cd401b9337232e0e641d88de307c2379c7ce91f6871704146ee81071bd21afc0358de508f219ec6ea838b1ba21ea43cb90e087170e140838de9020a3774072864300d6379433d8dd5228e07a423c806d07161f7c424801107c1) (q (ReplayFast.packedGroup 6 0xa02031c15702a237446f081f500d63664033816f01ca003c424873d019a267415f8dd6801f055c6f081511ba205bc06680c900c602440498003001e376c6f381951bae09244e48de304be01f439e8f7704d626746ec426b865e09c212fc16f019a01ac6cc82910502376203ec16f01ca01ac6cc806301120c1c03e91bb04bd06560ab81511ba237840358d99052e06546ec832f11f50656ac3815782a237446f081f502de0394064806b1b32018c19681951bb20a1c0488093001a376c6f3824f0512378c4e48dd704d637a48dd810d1baa37740bb815684d7018c0488ddb049e024c6f3816f019227246eb808f1ba60034001832d02a237440fa80e500d6366424f826b1bba043c0ab91bf057e1cf43b587ab0a220fdc6f2851f1bda0b862ff83e6857f01ac6cc829702de0394040415782ae3d9499c4289850e0034001832d02a237440fa816f01ca01ac6cc82891bba04246ea817723d23fc2144c287011e374c006832d02a237440fa816f00d636640318089051246ec6ea81770712055c7e18773036a1f3c3aa428982de03940358d9905121d143da829d0d7e0c02144c06b0f390a1e19681511ba207d40b780e500d6366403388491f421cf43c38f8b051209ac14387cb1bb90a260a88dd103ea05bc072806b1b32019c03180891bd246ec0868dd51bba40541c4911b1ba64dd4671428782a237440fa806b1b3205bc07280c9018e018c665826b1bba377c19a833b04de375c01f829712e109be123919684d705bc0358d9902120a1a0cac32d02a237446f081f502de03940358d9900ce06543328ff70522375c6ee823984de21247c2873d000a3fc2103c7431fdd065619681511ba237840fa816f01ca01ac6cc91bf02ee37548dd81091bba0a440ca8de307ee37941448003001e3e6c877419580820c1c4b8873d001e3ddc138415182de03940358d9900ce018c04487b30a2205440848dd5032a1f7c135820729f2060c3938deb1bb214c46f08de503d60b7c99e420784723764135819502de05440848dd501ca01ac6cc8067040e0a346eb8de103d60b7c424826f81223dfa135c16f02a204346f487b308f211eca488de4840f08e46ec81951eee081c196902b1bb605441588dd72646378211cc5b9040f05443d9816f00d6366411c8dd90cb61c34103423982de05440848dd50f6608e46f2853d1bda07b40868de908f614c46f585ed00d63664995819501ca019c13583f116fa2fb41168269109109ae0b78151021237540868de90f6608e46f285311bd617b429e932b1bda065428880e500d636640338643246a379c0c7826b04de2caa11cc1950fbe05bc0a8810d1bd21ecc28884790c920f92103c1950fbe05bc0a887b30a2203340358d991996196c7a786431bae491c7dc8539047e37946fa83e4832b05bc0a887b300d6366466581951bb2196c38682071bd614a47a38fb9032a4ae2103c7b302de01ac6cc8151032a376432d870d0e7a04246ea80e50192031c0318ccb030617147f78dd71bc63d3c123833f232d065639e806b1b320a540b78151021237540868de90f661444072806b1b320b846f585310a5a37946f6847903da468c0ca41518f6601ac6cc8ddd040e376414882391bca14c429e8deb1bda054439e8801057e05bc072806b1b32042c6ea82e183063fe20a8c7b30472379429e8ded0a6237ac0358d991bba081c6ec8453100a054415fcde908f6179c870415190621ecc11c8de50a7a37b42988deb0a2205bc066810b1baa07b42f481510b8508e66ee82071bb20b4c0358d9905221ecc28882390e7a1f7c7bb864904e6005c1f1423980c602240b3806b1b3237741038dd905221ecc288816f01ca0324063806319960cb438882391bda14dc2968deb0b8a02046eb804105fa09348cb8de284730b4c0358d99052205bc242819503da37548dd914d0f060024871879e832b05bc0728194840f018c04485b902cd05be19b83671bb6026417082391bca01d4103816f1bb20b4c0358d990522149c0338089057e3e840498de70926038c1768def06f2190c725437982de3764323822c86cf0b84103816f1bb20b4c0358d990a4e019c0488fa1057f01ac6cc820702de376414882bf1bd21d041838de3047237941fb8452860f01048a642bf85c208e46f28075040e05bc6ec82d300d63664293806701121234183873b01c60bb46ed8091066e3e843a082be866f08e46f28de103f207c46f68df71ba50c1e6f782391bca0b84103816f1bb20b4c0358d9907f6114c43386bb0c8e1a9217ec0630112059c19b8dde85c3081c0b78dd905a601ac6cc82910a4e0b841bf82391bca0bf46f6847b1ddd0bf611c8de50a563bbc0358d99018208e46f2820702de376423b8de707063cda170c2391bca01d40358d99040e05bc6ec829100c602240b38169065a14f46f6847b091212046f48def1bce3e3c1768ddb20563ddc39e82bfa23e557211cc06301120afc0608238857f01ac6cc82070a4e05bc6ec82d3052219243954239857e42a415f807105c211fc11c8de685c3081c0b78dd905a601ac6cc82910a4e06563248194847308e46f480891f1e081c0b78dd905a601ac6cc82910a4e23bc6f782ed0c92376c3ca879f1eee1fa439e83e3001243ba15fc2391bd2081c0b78dd905a601ac6cc82910a4e374415f864305c237bc3958ff3090a) (ReplayFast.packedGroup 6 0x145c74b4dd38e4253143914dd19e1227e2595c09105a23e82594cb2b166615745944dcda1560104aa74d8d8d263634a5392109b87125c9264db58e1645426d6c203035d36862b781429a1f03b46874d8d9b1a18e26ccc163025536364c882630c8135d6a53918c947f28fc3c54d558a96525c2a44c3781a630da6a8c08f0af21204a054a6581ea0bfc9478220947f3e2c4fc437f86fe299409a8a3e9a1f10f46874d2f89be45fa687c47720092bd66878af5026204bc5dd4d0f94de287c09a8a4499c71bbc191918c986b158461a4ccb9936157c6354c0f981e0da461342db85be0b6c7474c9d86624a5a5cdc5d727452b565cd836b06e62b520d8c1b10b2d32561b58bfe9413079c50444538646114a3c2c1e70f0931a6020815c84d70b7c13547a781ee1e9a5c1c0f717053156048951e989f03c4a7e4bed83fe433a527c031149d2f5e06e93f297ab07c48834bcf88fe4af23b7c43b0edd16162d28584976711e485547f581361fd2214c59b085111a6346846897474d046344b7d81ce4b62591c3111d012bb6068953295bf00eca8249c78916271a4a9c17512a524fe289893e91b701cc46d4ad38d1e36d24a0c59d1281193e0e9864e8caf072432b4abd8e1250b253fc09522c506ce10081b294d70404aa14a6780de5362531c4e72219293e00f937e947303c4881408583060212517c5a52435288e1908ba2944303f489c4a1181fa4bfa15fc58f057d283e02e8f3e941303a4abe4a05827e050c02f917693f307bca7a49d9890210ec2f589b728723f42122c03f053645320e8c2030236074412249d18b8220c43c349bd83f248224cec13d02764c6a42dc85b17aa2f5c7a48bce92f716c44c1496b8b42272a4aec68f1511255e80482c4923f1bc437487230b1a0d8248dc6f7121316a477848fb862a23be34589bc91db0bbc4ce48b5882641fc20848ad908a152244acadb06c1224e385925d063e2b7a442c695151121fe2d38f3090ef04b4a03486987e21c3426f854290b7216c5eb48678b4e555a42dc679164521662ad943c907f1c94351910f072920ee80c81668bb317645d648378e160d1240dc3cd2559202648486d28fef16a428347f38c3e4e0a3f5c10904751f9e2a4811928a91f467398e4f02ee37023e7ce8f06b63a4a3e6c69722091f2e39787228f6f11e425347b3808e0eec94a80a08a6b01b429a47af818a197a3d5c55725b91ea6132868f1fc11e8e296908a8f3f0dac5a2479da8c22f623cdc47922251e660f4821c8d8b1b1438d479782fe424a3c9c17f21091e160be895c8f0714b495a47738dde0c8c190921125591d761c186291e5248f23acd52b22911d5638385d10e6b1ac438f4733879a544a397c3930722531439043b1892a0ec20d8c1ab0362080c2c8472b81da00ec95190168e4f11e476f46d188e6167c21b846a8d4f159440e88210fbe1e2c1ef80c101760872352c4850bd2144c1ef955b0ac91a8e38387228d43152c344840a8d370a6c3168083254e0efa344c48b085d05760ae88be8d0305fc8498f612109148608a85208cf712048da4665a252231232dc11b0359195e08d81fb0359193e07e864d80ae02d22e2c81b108639422bdc5f1107e15ea2e1c497249d16e62e68bac8b0b1b7c7784535943a121c3994527808e03a40dc91ad0321147ea8c871a88db25ec6e1829b1d0d114e92e9187024247b41a6441f8d1e457a1ebc3d726010f9e1f8926a87c71a5416643b1874a10da1d0c37115a50e2e34786d2870b17848b443838066008c09f437f86fe2bb40978bb286ff04c40998abc860f317c18385610ac6313a1bcc48b08a210ca1b3d53914d50cee04d849523890cde2d991e0860f317c1838c74847b12ec11e430798be157c62a4301846a04241c842fd83f654b2140c281151a29bc2a88a7c857f080ca00428984063d2a143d4bf050e38540c08dac850f05ec0ba8da885030a04a078a6685031574531427185ae3e4a12fc311072108e672a8d0e832b0f2c806416f8dce1ba4502415b822e42020abc67716d5054634a9214818b1bbc3738344811311ec0fc884880ff115c9c5407d81ea1e62035c0f721a1018e02d9462801f003c809807d1baa003c061816f018e01ac6cc80891bc20b546978ddd1bd2193c031407d801e05bc08491471bb9003e0a8816f01ca03240358d99001e055c6f2807d00fe46ec989847b02b637b46ec852b06fd01f60ca8ddd00d63664148807d1bb101fe007806b032a05bc087807f1bce055c6f280cd018901fe0a88dd100d6120c240807e80fb06546ee800f00d6366403e8688832b003c06081511ba205bc07280cf019a031c0358d99021a04246f48dd502b605dc6ec8de12ade19920adc1571bca01ac6cc847b08fa37b46f7865902b5055e0a88dd102de01ac23c8487090a37a48dd807f9bde01fc6f6407d848e05bc066806b1b320a0c03e829d1bb901f60b780cd011204347ab8de91bde11e432c8de4801f05446e8816f01ca01ac6cc80671bc207d40078ddd021237540bb807d1bb20cbc7fb82391bad01f60078ddd02ae3784031c06b1b323d3c6eb803f02de05446e881091baa05dc0868de903ea039403391d91bb64c943a0919e801f05bc072806b1b32019c0a88dd11bc207d40078fa11f5e212439e80631bb20cbc3c1406382ae01ac6cc8063007e375c123816f019a))) (q (ReplayFast.packedGroup 6 0x50447086d5259e23940d584d70a36240406c8df28dab009400d81410192035c11a86d49193085c1c080250036050406480d7046a0d4c36ad09125163cfa1c0c2171226257c10486d50702274c96793a312aa25842d88f250df6256c7a488c893a7085c0c34381842e061c4af8209042e244c1c088cd11621bfc6cf438192be082410b891313a63b842b18889108e0e026cfd3b51e49274e4dc88cd0abe08244e946d58daa085c48989b912be23342af8209030e274e384919b0e46278c2d885f11082203c9ee894a8dab192c4af8209042e367c1c689d3030e244c2ae80db01ae01d4039806f004a006c013870923361c8c7a585b11e4a17c436a884113ba203c09684f503c20edc49e840d2242282c38d43818e120e026cfc07300de2394512495f8c96257c8e749d3a4fa24ca4afc01b004a051410b83310c96078c1ca851b80e601c4160871b0dca0d3210bc217098e107c32544d780e601bc28d84d71b4a0a2c6d344d7851a0a5c7194217842e135c4af80d7004a54642d3925d1201257e10b807300e2257c4e949a582ee05c4656495f842e1a4ca718b88920316dc46a48e58036009c89092a0842f085c4b088c98cf2257a3bcc5a72ae5135e10b87791e7e232432588e509ae006c01281b5027e01c403789a51202146c7098da3071a05dc71149a5825e460a480c01b004a06d409f80c900e601bc4d28901016a1a5438d8cad051a33ba480c01b004a06d409f89a501ae01cc0378d9f01b206ac8c382b51279036600d864b004a06d409f800f01b201cc037802724ba0abc48082c49b3f01cc03889d38e361b9436f834c934b192c0da80d7019201cc037802500361c64a8c85a5016a0b340078901871a240226bc01b004a06d409f864b01ae0324039806f0dea1a4c4c6871b11c254642d280b5059a003c1c684d6920338941468d9e91cb006c01280d7004e448413286930e36546492e836d06e6249a464c07300e20d0c10b877986e6249228dc07300de38b46d182911c5d135e6cf8e1b051a37ca10bd4eb00e601c40378f290ae215cc464851b09ae085c4e944d78ae615c42a7807300e201bc76584d7042f054c10b451b804a006c2ff81452515135e44487791106203c2f2807500e226947a9851b11ca135c729832f120123960a78e5703da061228dc64b00e201bc0968131251208bc47244d78bca192c038806f004a006c26b8e431e62146a7a9c07500e601c40378e4f1d2e370474f814f02e6135e24284d69193232433c88cc9e7f0dcc4514f299e7e3ca433c88c89e8f009400d813f13193cfe4668f298c96006c038806f050e009479482389e6308bc0a04f29845e04fa768c59d22d93ab61a686f10a9138ee7bb873d21dd13e623c83de89af3ce42df88351f3a42ac1ef84d709f137c62bb8190993b1a4c544464b86ae192a4d3c47f134d263e64e8186926f01d4037944287c702cc1f1490b816e3fc2452cf6513f11aa62a98df08c971aa43259276913315bc64e485983da0872325c6a901ae01d4038806f004a006c32584f1028a0a1c94492b71f4e17fc2b888591296274c0998e151c761474721485980e201bc00d802509e20514143857110b20dbc2788925126e3b44441880f06d22294967927a90b301c4037801b004a13c40a282870ae2153c03a8ecb1106203c1b789371e420edc206464b8d524a6c44c86a900e2396c95d864b1216216449b464b8c964b3c4c74e5b8ade15cc0c3498f86de2492495c50328f1242e1b786a8920301d403980711d5a396a354c6a912160364064807300de240418b945e8d5324ac354898e932b168c305492b932a19c4480490b9256242c1a74f1d8aa63c8278cc5a32b053c0e11594649ddf4ecc3e54e638dde1bac378866327ea398a775c5ab0a1d3b7e31182470c751d663ac91049c3310f44394df39be638626fcd1110b4a41825d2c097174937ce6fc81c1036e37ca725c7170c1512a672584a895531104023839b0ee2552c1de42759552004413a4edd86be3d2a5f0c5eb17c13a1e24383e49d031c442a492c70de20c1a735c41d26f9399e5ae8c4d0cea311272ac477087a1294725cfbd0145391e347906c9c1315cc2d1850e9bef13942864307a7d65222140c307050137d603684871f3d37be27986a48f9307c47d8835b0f921dfc0c94deb89e6012c1df4de9836a26ca329c6f30a7713bc27680368253014c77a80cd23ba04a4123853b0ca24a4229dc53b237a014c77a80cd23ba091c99482648a77014c77a80cd23ba04a41238653252108f634a823c8253014c77a80cd23ba091c6f7812884df0c1c29d4129a37a014c77a80cd00de091c39d8deb23ba1c3c6dc826f0de604a46f486371e3646f40298ef5019a3dac123925f059137be30f82649bd70c8c6f54c1d983a0dbc5dc4b6b8aa615745b54ded985250ec61946bd88fa1af42554deba42209926f4c0532089379e30981ff0c15379630d869927fd1a168c386850e41016602c82649bc70db41b58ac89937314c64d8c810aa231aa6f0c08115be00f40074b9f8dda2e7c9ac85909bbf125c2184ddd81f247d26edcbb3226243ea43ac09910e93766047903e9baf14544fc4be188ee03dc0c78ffc949303c414e8faa948f291c55886691559291e33586771615155652385551496154c52445558aaa15845f44a47948e2f842ad8be29bab) (q (ReplayFast.packedGroup 6 0x4ec00d4c3795ba1cec61b925d230e06641548b8524921ac44694c378cf2460c1b78b50960b2c141b98bca974b0b54044434982320d225cbc37323052b768c1837315572c1433c8aaa94c7318c33c8b62949b0dc458148eb89d223aa507c171273527b62b68d2e93c702cc2d681de93bb0c7ca94480986da20224ebc32728a9274e383891c9393137c47549b98e0e23cc37949b5a9fe0b224d1c1fd02d926762d582c103c526662d5822f045608944cc81c9262a0d841b186eb10ea1c824ccd1590a121ba449b4991872a4ecc4c281df0332227206dc22b044a3bec43a80da931f177c071498585820aec1ca81cb06c525f6a6780e292e725cc4be843d087638324beceb30882383a4b9ce111d7a10fc75a47358e12177c39a496d8e464ec439049618ba622724afc2c70596256e07f83169273093456e4315862a24e24acc68f12ea3b9c20f494ba7660e549c9894b044a225c4aac7c50e41252e9d98395272608943e293ef128b1c94247915292730a8c3e29432926f4e8439147ab923e47c42c84739a4c61ce43d549338462184a497c867030e174c19840c98b9603220c3c5a7030d006e00d8df690eb006c43a492780362e92492c01b1d01248600d94c68ca7006c329453b803614ea48ec01b1ddd0c1e00d83069233006c50749178036374a489c01b1b19243600d8c36920f006c6ba49018036338a47cc01b1339202600d88088ee7006c3b9433b80360cea479c01b263523ae00d94288e5f006c397475980361d62472c01b1f1d018e00d806291c3006c8cb48d58036272205ec01b017912c600d84b091a7006ca0648cd8036523a464c01b1dfd22de00d89909163006c4f648af80365432453c01b2789228e00d92749143006c526489d8036535a44dc01b2999226600d897c8f97006c4c247c58036452236ac01b2989067600d819c8d1b006c531464b8036518a2fac01b28fd16de00d94868b13006c892457b8036407228fc01b2759146e00d93b689fb006c98e44e58036484226bc01b2051106e00d91c687c7006c44d43c7803644ea113c01b044d0db600d903a8663006c81e42a380363caa134c01b1e01038e00d80e284cf006c7694037803600da10bc01b1d9906a68458346830f006ca2440d791d6035a0a7d4ff0e41053600d87ca81b706841b140d9864e04fa06bc5cb0e3d032639186df0dd21a8c39289d7262a06a40d3859b0b22147c8f8868d0b1101ee2e5860c80f307ec0e4823280eb006c04a8ccd006e13941e387f680e7193c0e9813f0286047c3e24071808a090c04f8fbb054501be0848b9680cb04640b44029a58a05a2013d5010e4100961cd83ba803700a40c38029004e009400d8899028900a603289210c9600a4483857300de08bc7a38917126e19cc48e406f80ca00a448385a312423c6448e95730ce6245a014c027004a006c2788144804f0194450864b0052009c945822f0191009e014802700e601c403a80c900de1b947ef4075804e00a4032892111421b7c37c806f11a601d42d1859b120e4bac4864075804e019401486df00de1bac38d82b506be16dc479406f8c96169ca5582c10e3500a60148065066223cc06c83528053244c0328921030e009c4508563005215bc483807500e601c49458209068623e437f8ee11e4a220c2d8880f066223cc2a684d126f500a6325807100de0a1c1c68daa804f009c24f80650c9601c40378025003601e403d88a100520a1c11c813f028a08bc4c7402991e6228432580250036153c72d81450052241c9458f81026608249b3891280f3009c032892111e60d4c03c80d70662036206bc64b0c120e5203cc8f300ea01bc207807901ae0f4448b866901b6246206bc8a10c9601c40378025003605140148907045e15846d5407980f2061a064c06500530324479402780ca23cc03d80650c9601d403780290036009c208840d083e396c48e890701ae09941ed83e30191035e2a780d7102a2224389866d0df249b448c40db8e1e0366939946c81af153c1db84fd02662282064c37311a501ee032892080f31c4403a807300e23ab2032c07900ca085c19888a306a649cc919407980ca085c19880d91226061c1a990f924e6466c03c8927129624cc49c856309aa0db446a85ad125e489c2d8807b041215ec20e885a80f7192c1ca83110cf2251203cc2170662061c0328353233649cc87c927d259a0dac4b68f450df6538c4b94065842e0cc406c87170e32244c06d80d7019201cc038806f00ca00a4012801b0a36061c87c8145251608d40e683a90b5a1684217926709ae25844a589b91346278c0998da91c6a385471e807b00f209a4133814d029e106a26bc0db005210bc00d802521f2051494582090bea24cc492892f09ae24e22fac0db005210bc038806f0036009487c8145050e153c94582090c9601d436a8ecb1106222440788470be217d42d8849f0a9a13449bd899911ae107c4da46d580e201bc143854f251608244aa89590266277471e8e1d0af217c228dc2170662036438b87190c96036c01489d321f2228c45888cd06e622742d685a1115e10bc1c988b71226228c1b9889d04120ea426b9267114d135e2ae8ecb1106222440788471f8e484c2fa40d981b2085c19890f9030d0a2e1458cb481b3085c06c818687033c1c80740d98702085c06b80c9004a006c4648711046a) (ReplayFast.packedGroup 6 0x2d54385873b024a1d54a6789ab0e46172c071860f06ae06a42c48ab48c1f2274a61412589fa187c3188ab916aa1c2c37a873b0aea2b4457186930c72183c1ab94a70ca6464c4708125068d194e27e873b1201183e30f873b0d261c2c37a885d244e4924a53814d1b4a240419e8653271e36dc3074ad189fa187c5aa870b0e76007c03080532af21c8c39094cf0d62104c20791db099e0db41ca8db701964f0255acad115aa2ad433c8b128c632ae461384fd16aa1c2c37a873b185a0f541e285b718ba18c40138ac701ba00a262ecab9184e2c845a984fd1572309c5aa8c2d07aa1cec31d88b70c461ccc385885d2492114c01380cd05d23bd462e8fb5227252f262ecb6b1b4d30b6399870b0c7a190437686ef0c421c6401387230e422b1c06680dd01c20ba4177908b02d20d14757801f06ae178c77a83950bfe41c2613c4fd0c3e54ba307c5750bc6183c065945291df1cec7a4870b0dea492435683ad15861c8c6138c5d040a48c4639907511dd2ae627e8b55185a2ae462ec6f50e1618d439d87730de62b0c7a48723184e04948e44c27a3ba0d3255cc4fd0d1649243568ac30e763d2495686ef0c46307c6138ab9255930b6561873b09fa3d24345949d0dde188c60f93db1572309e561870b11f6489c0718b61840a0d3255cc35715712c869dc8b20958f1c2c0138b610e412a7654e8679158d2d5686684fd16aa0f3439d83d5078a16dc6138c5d0e16489c61680270a7a14b40668b6b28a530b63859105004e2d86177834c96ab43346138c5d09fa1c2c9139105004e03341778b5516c20d3429e852d20ee103a5b0c6f10dde0c8419195791b564a445b58b610a56104a5aad1050e16009c17792270c7a544c3778b6b16aa14f4296840896a70dbc5a986790ce230b2613cc5d0e1613f439d952b157a2b0c3b980e318e623ec4778105184e0f547e486f50e76058c45b93530a7214a42084c27a55a4f34209840d0c4214c46134c5d8e1613f437a873b0c3e0fc4a40926b04fa139446c4b558e160d32561c6af249129b6a9b8c5d0ac629b23dcc7131106203c3dc8ac306552cde5b2866d16cd2c9658b836b166d2c86590866d16492d4e5a98b549be71a4c483433d867a057c0144dd3946619b451a4b538cda2d4a5a0c66d16812f46584837317a136ae01980230d26369262dcc5b0505369e2ba88b499c72c94629c373155d2dae06680e1099d2d7e62986790d0b2dac5af460f899e042c8ed83948b9b173430743d9803e0f6467183c90dea1cec31c86ed0dce1a126d2c73b09ca22dc31c4da39a56514a5a7cb4f06de2c72613c73b0ee6309c7e44c1f850652149c44b618dea1cec1268a6709ca10321b3c3670ce2307c5b085631451307e2ae94269573188c14180c487432ae43898883101e4b6c7e383a1183d316e17382c696c3316c3388b609a573f543654c5186e62ab2613c73b184e4ab403085b718a20d32613c68b0dde309a671c73b0c8218ec1ec88b6991f372c720817d1cfd31463458edf290a5392613c623069a52148f386cc93571c2ca6a4895912a26ac6284b1f8252103a526c48f0d9517d61e185f489fb2c7c27e873b0e16489c9249435093a27746398ba6948f291c6138a4d1a552e9e39d8ba6949b19c45264ba78d1e0f8c3694b1f963e2e9c607cc8f19c619c46074c8f8cd219dc5a04a478cd219dc523837116a52f1e2d88bc72826323c7934bc78bb23c9c2ae8bc71f19323e3348677282615745b24c27984e19c45a84c77898e107a5e3c67116c52c7e6d184fd0e761abc913841f06da25d22ecc5d916f5243e6cf890f178e31843388a31163e2dec39c8b62921f19a433b8b6f16ca2c844878a3298c32db43388c76978f31dc6478bc7151e1ce46304da3a9ca13f25b7c66916dd17663388c8e89cf139c2ec4d9f86ce19c4334852f146136363878345068e09fc0af92308a1f0f4c20980510a1d31ce25b84cb01c52e1655a8b8498b3164438b86f282af055c5af8677186f3f6c62c4b5f96be155c5b0415798e2154c2ae8156974f3d2427e4b978de20cfc2a64b8d8e2a1b4a3e3c4c70f8e514a5c2cad1162619dc5d348f98b561bb447c850883530c7c0d44b77858e01641644a8b82c604fa499d5170a111f1e99584cd0f8e38aa342c9190a1913f65c484fd219a1a1248ac3c3006d13f63428b850cee19cc48a8b6709fa24ca48acb850ce619dc48a8933972e2aba48acb850cee19cc51a8b7f23060dac5a2918725a20a7c5bb8b8d27ba204c430934728051a165c48b850ce61a1433b873b151624545b385a30ae61d54a6792270ba6099c49980e2922b2e1433b867316e228d448a91828d0b1a145c4485da44e1274924479f893a0ba40714685970a19dc3398b7f16e2460c33b86730aae1bf4389888310ba1c3c5c686190d0a1e7a545cb850ce610b62168dec8ab730dc639855b151530de2b1855714f524960b18924912b156c2a98a688f5f22541a645c98e1e0ba43d741a983520d82216c36f2305061e2d381870c1a174c13344298b921644214896f085a4d82614c31f24ba422c1a64bcb84fa52a25c2cc3715ba1cec5e58b8506de363461444fd8e761bdc2d584df272a507c1e983c3027616dc27e4d8d86d630449249227063e50dc3598d75893a234a697c6b30d62038a61bcc370cf22cfc1b5918299c72cfc1b48b508037)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e45bd8a310dfa2cfc77088810f8220643938b6d0e72054c9f28f3514c60ccc5ba898305be1c4a393c6790ce60dbc5a8873b0e1a0532389c5b10415148e26188d289eb1bfc38988810f82190c63681531e6a0ccc16f84f504171c4c44488471102206479385f10a4603dc105872690d329541b78a428ee719e4339812516591bf65bd856314611aa61f393d727a119c64b7840110cd17665b8867718f1154e2b788688a3f28d433b8a90877f318c33b8b66850b0a14648416f8256147c590851f10b60efc37e812b024a460c37a8ae30c3e2a740b786710cf22c5c58a82790d262c64912871b0aa60edc2cd8f1d1636204c20e87fd15c206fc223416f8dea15cc2d1898d02de143ca76451f82560dcc28f890f0cda19e4556451f86e60dac095873b0bb22aac37a861f0ce219e428f8aa08ce3187c37a812b0e762b5428fd52f294e098c6d5851f0e0e1a8c1b088450de5176633994ee8abb08c44be4547952a19c451a43f38e0e45421dfc12b07e60efc4a48773077f0efc33c866d18a20fcc46e83bf06e619cc2ec43f382561f1c1f9812b0d5215741f983bf0cf2049458e8b11162a1bfc25185468d532b8c8c1455d87e60efc33c8b1d0aba2c5a1f9c12b0f8e0fcc1b983bf0ce604ac5718aaa87e704ac3e38373077e19cc095812507e6176413c8b5e8bb304ac55543f3824a0efc33c8373153e1bfc3898883101e0fcc3499225154a09e41db8f21154d0fce1b983bf0ce619b45748afd094617621dfc12b07e60efc354894991ba2c82354c3f3077e04ac1b988dd121d0efe09586a917720fcc09287c70d26489413c83b7077d1aa61f9812b024a0dcc5798aff159a157437f87131106203c3e38693244a09e41db8f2115ed0efe3548bbe803300643ee83be926315742a98bbc921f2abc3388b0886cf04941b38b3091bf04945f886771661206e35185d3299e099a37ec6fd0d26529c092821702561f1e59087c70cda19e462847c782562c845e8867118a51dce09591828dfb04ac1f9867315b9176637f837315fa2c0c2a3cf2709eb1c1c4cf43f382562c1433b8ce2842f1bd4383861f1262197453a926b042e4cda1d0d43f09e90e2e37e86ff17cd0d9e3388bf2850b19dc5bf427987e2529c30f93d907cd04ae095868f15123d24095868f0e7609e49ed86d306261d6414283c907a206941f993fa850b3d2413c841f148d09e60928901099612f42638f4902561a3c35b81250e760d3c9648285170a244ca7383d1034a007c373936b1dea09e4887872084f308dca2f894904f10a1626584b71e921cec0d18913148d09e673b8dfb1b6639cc73c8047032d07662b7850a834b0f449e6419785a639620abc51f2a5104ae0ab812b097a0e2c02492b082571a3c9ed81570e76065c48980330dea3d24095868f261e2e9c065952b0aea368a0cbc68f27b604ac7a4838b0e760f8c02481570d1e516ca95890e8257049448084c702ae1cec1d08913006612dc2188125069e151c0d28367024a0d3c9c886c7294e0a1439d89130dea12dc265868f16de065c0d194ff05920ea40ec812b255a24c420184011d6e517c74e8c8f0c9228ca095c6ed0dde1b9c09582050e4506961d094a7024a1cec4898033096e10c4263834f0a8e0a1400f84cb034a0f8c1b3827905623bd42ec83f30aea3adc75f8dcb1d863a74751839f052a2e2a2ecc5e120dd09e69e6840307ea10045128eb71d7e3b0c74e82791d19151ea5386f5098e1a3c09286430c3e4e149e789310806100473182170de61c342a386c7266e517c3428eb71d7e372c75589a71d39151e34781250ee50e860928901098e3d2425b84cb093e055c5b78c0f024a50dca9586eb0df62f1c39141a58d1e1b320abc1570196033c2658ba682af1a3c9ed873b185a3d245b781571226206c00f803307e610c40d28547184e131c2e98ef50f8e10342a783b70346049437d83a08a8f1bd45b78959184d055e61681571e92291a0abcf490a8e0c4420f8e47093e25d40ab85d90412237a0d1c033003e229c28d82a90346038a616d52b16dd309e39d89132722206c0198431034a16ba5b7c68f0e760f8c3e286cc94eb1b94731454d8cd229d22a3cb6f18c113be2a383f70a99069627785dd034a166240dc68b097a1ccc1e6881b13de0af431086d0963f31c461b46fb8df62c7a5f2c4d523f92d569ac8f7b081d1766a0985d896a716ac4dec70d07e215bc26f87e7283d173611485cc891312244de4b3780ba00da1f3c70d07cd2c7e37e86ff17c92c4e9e4844692970c444a549c98dee2722568c10126d52ae60a1800e8ee71b347a7877292030d4c12f47738d960fd433044fd8266158438987b9110618b4407929c824b04945aa84fd0e760f443b98693294e53848bc86410c72240413188b70e162ae47688ac7004e1c8c0af939c9573046456348ef823247223b9c3d10e761dcc47793cc956b03fc32648e1a3da316a329cb1f24d518c6a3b81408b132d4c590433d966e19c463341258e1613f437a873b024a0cf44d587230ba21c8434994a7120252141a283570e3622742fd8394867b18c40928ab9164216245aa84fd0d26529c6d28dab16a6529c39d869312021c2c37a885d249252142ba814d069a057c19e889d0c6a0e5482190708b132d54385802300c2014c83885890e4643542fe840c8b132d542ba41259572) (ReplayFast.packedGroup 6 0xaac192423d81620f3c11e45858bea22c2258c0b30b5a461425881de815f16b405791ae897f3f3456f40a9897e02a2261d43709861c8c6ba87208963046ca3c442781661a542c2892f0e4617f4213822f0b5a02cc0ef8203240a12c47da492f9f6a0c244974b2d806a45722dccb230b722b4a592c7d31ff90abe15787c089f70ee427d41d18e160c7c9ca81d10a1514ee2d0853a906709544194aad86462ab2590c3231b19036e24e80da84171c1c10542858b4e0a12307c0c70c1d264638c899080eb015c03a4b1d83e63542244c2e309112bfe07b8ee8925f4814497407380ae01ca293c1e70a4d2776383814d86a6053238fd36d0e3d1ebe42e922724921c2c1b29187063e49744ee82a9108a227457f9501059a1c5499b8c29160a1eba4a2c365230e183c43a45b9855225d482983c70d5a2512214d2050b4e10a42dc4b19aaf60f7a58bc3b71c1123361a98390916722cc27088cc962b2a9c43a4b1182c60d1a13dc27b11c1224e0768e54855f015c15743d987b2224a50cc70b230e0aa4013437f86fe2862584cea722ed0d0ea3a91c906852c162eb922696071c2c0a6419d87aa0f140ce479b8b5618f43cd92e290ef4f1c43b8f388f8717743e243338f860cca498c22912612bfe1ca8f0d20a60f1a254c0ed09512bf62e980e294cb0b541c48a6492bf13ac384946926a5229e10180e284f747b413d895e855f26fc32680cd055d0ab615688a695ef47b41af4af38b36164a556c70b15592ba65c08a370abe2da2573cc7b190e3284a8a8c448a4b1c843918525266d27ae38589eb06992b965ff841d18112b762bd8410805f3efc208402d805a00bc3144ad58cea2c3a566c70b01ba009a557c68b20d92ab60af834c95573dac78d82c8954f032c9d74aa596d612ca550ca83083a298254fc491091e1c9254ecc1b1862107461141d186c207443914a91849a43b253acc0d180615446034a638e721c8a52acb5d0cea3132527cb8f0cea32a2523cb6918ca19d46354a4384ae053a51acc3f1872157c5304a33968e306433a8c128e0b4d7c63243338a2a0cca381c70317d21c045fa47038e061c1463e46858d0a2e045b9855116d1285e89a88b4931f263c6264a1398ca157c64949eb8a6e1c8a301c5dd17590fb620983ed099d083e107860304322c02301ca57041e2b922dcc5b901c5113e30185fd089e164210ac215143d14ee90e853b0b2526feaba82c6841f08441078c24934f199c54d4215951a085452b499f99962a6a4c7c3b918d523ae5e488eb006d26365098ae71c8925ee74e817b1c9d2566860897101ce38424a4c9490c8e192475d49499d2e1914750493184621f12487c0e91ed9241e7588e57065e3a7a479c0cd01ba08d2007c03d0076003a46fc0ef0441237644e82c491932d7420e8b78918729f463a821115f1206e08584ce8abb1d5440d86131bce1572451d26927c9228675d86491d4122268ca88f31199084e23d821280f7166c03d46d78dae13ea441c099012a0b2a440c693292920ce375814e903303cc7f847cb92622ec42ab8bb48f830b2c9a782cc8f734d1472e86ce8f3704f409d88b6832f0a440cb47739326192c0a847398bc2263a397c16d2316397c864458981c216222b0c0e70ac11cae01581a28b9b166c2e645c985ce1722393c6eb172d1af607c86bc89eb11ec27a43a181ee0e821c5c0f707151c4e077879a8dff042c5f646fd8066293a280c1d50a02050a358c0671ef91a6e03389ea8cdb00fc34d421381e6084a111c0ef044517669d988a28b1303543e5456381ba53222b0c0471185156e0f988328a8f00f484d4521887a1caa28fc1810a4113f607a937280d707b403544f583da3a0a216c0f5142d0f669d988c8877f1cec45043a188f242b21c5c1ed2a410d9e9d988a6867b017c1ed4285844e077210bc70d07e2137c2b7945484171ac4490416faa521a8a095c3f10e1a137c3f3850a803704ac10594a70d26085c0b78b2100360e2c1b386ff067a0a142a3438b964204943368679165e1bfc5b28dd3050b04cc2b087b927c60a1200dc73b07a216ac1e483d9003600da142c38b06ce0cf41428546871704943368679165e374c5b282858dfe158492a421784161a4ca53873b244a05bc1ea83c5033a04ac092820b04f2237410b873b0d26187c483816f28622d7c5719225078a293c1db83a107160a145dc836b18010e86092820b042e09e439d86930c3e241c0b7943115c648941e28a4f076e237433c8b25077e0dac5a18b3d166a2ce41d08b3a877f2c6442d8b1d162a2c6c1d0c41d137d085e10586f5042e1a4ca2d816e842f0494105812b0e761a4c0b785890c3e2b8c46e8279244a085c4838c1d0716156c1db83c5149e0a167a183a0842f082c09283550cf22d3c34994a715c6237413c86850aea0a1425182171d810a1658a836f1691082e105828502de0494a184285825610b4105812b024a19cc33c816f23060dbca188b50841704ac10588df0ee6082e0958b890dfe04ac092864302de460c1a9836f06360dac37e851f050a37b42b18ee111021f0440c84fd0bb21ce40a993e51e6a0efc19982df0e2619dc5a284f512f6082a389c12b0e763044642914b13061bac39744fd9dc2220c40786ff024a0fc45a98a75077e13f49ee8c112296321237ec12b23060dac18d812506a605bc32186ff0ce6)) (q (ReplayFast.packedGroup 6 0x323e739803b00ee032c6478b7c9923042c74d847b019628ac40288030e821d2c60a8e9101fe04240828e071ce6370421e89a100762df471a8c8f9afe1f4474e853100c9305616a8e92977f0fe46e04b11853a2b7a515c10b1d360394252843d1c0e03fc8708e9093e7042c74d8e9f08f6093470380fb01fe03f474890e11b82019c739810b1d3611ec0728801122237640c187d11cd223d474e491180ce2014400874100d6000c7f8483d8216438474d424d82163a6c74f847b01ca02341268e4f00d207dc424875f100220f42528439088210f474a8e990a9615dc2df851510730fdc74e424d811a042c74d8e9f01ca033c06680c7049a39cc08188391b823a440338539122127060c08e34922300ec072873d223922ee400853981123a4a126c08d02163a6c74f847b04120934288853900d6019c6e0810b07fe18445df812513e514e60858e9b01ca1cf440084a508823a541fb8e9d07f2370401d8a2a849b3a7c0f6808d02163a6c23d80e5049a2124a0588010aee129421c843d18290936104810b018e350c0338dc1020a0ffc0438e9d0c2222ec48889c102fe3a2c1f485410a7238d41268b111f6d32260348e4e990b38d463ecc771d3130562a58e9897a707047b794da8217039408081071c0e370401d8bd302163fc25aac3891d25042e60a8bd3020e37040808e07021634fc21c8b5498ef06d40dc8e6902364bda59cc9b31cd1042e39f874b0202381c0868e911d32042c74b83f522323a52085c73d020e370403381011c0e02340858e73021a3a4423f8b38982b042c7398c4907f63052624c1eb1d25305674b87430f1a1cf43b58bd3020e3704033810b1ce60404703810d1d22039460a847f170a3a6462485110a5a393c4fc81591cd204444d981b5206a3a4a624c5fd057e3a4c734838921a5305639e808d16712fde0328e4e97a7041c6e080670202381c01d808d021639cc0868e910196060c3e8817d1d3a38d403285310a5a2e145e980e522392fd63e8817d0a5a23bc71a4bd38e7a2ce627e8e929617019471a4acf8a5a393a54bc9a11c69281e7398dc10fa205f47b48e34919720043c380f10bda088417d90f690670d4c1804773964e15ee1b98ab086eb13442cb8c56869716dc1a542c5803630c45fb8375182d0aae59c82ab10662402155cbd31196329c5678c1510660aac06680e105520c241b1921f1f6a068462484cf192e3224251857b0392072c54b8887058a3294219841d1cc2410c72481731b9d15ee1558309072902be34a857b015e1dca155c83317ea2f4c18d8acf182a281c65280270dd61b7c37386f9112e1c241af8987191231f414f82ab1892136420e92370c32327c0ce863d05622332569cc73083d1b5e31788150dad20ce5858acf1829053e8fd8ac310662174913814f069a08141248975078e2b4a585c70b17a60c7c503837309862c2a567c36b17a515f62ac857c932b03bc844498d80362bd209acacf026a2f8a24dc37315f50a3e305871920da182c2cd92e7132a169c24d8c770812152c0a1801b05e64cac188841300ee444477a802129be2bd41ab898d1c6e38e41478e3498ef4b9c30586110b4e288424d8719059a182c30885a7132a050c24d801b1c960ba4995945307f22bd463b822903fa0d5c1438e311b520a6c51b449b8c16169c4ca92e70c22392c642932b191e050c78d84110746333c174849b124e31dc06881fd122652c43914c7798ee4c42647cc851e36104a642c60b0e3241b263cd365175d31c62e5914e98db0b042fc4c678b1e27c2631c39d087e19eca0b80a0968b2d145e64b7589b22dd2630c0912175317634f842298b71ae42534c538aea102a628c3a91dc930e618f8af7185125f63aa89ab12f9003e0078ff0986f1bcc126812711a90ece61b83a507664ab261bc43127c2231a617d359255a18849b0840c985b01b4049847f1f410a3e147862d170e544c5ae4c2783c6077c08d9000984b14c40b54c1d80c2016c3e04c1199122fac1368b78981f34ac2064c0186e62b3a348c69124552fce5ca836f17b92fc6580837317891f9e1f8870d0fcd2fb616185f895a32b44505927897cf1104776877097a311dc21d8fd0979314f48c54aa38ed61f7c28e848515464bc25e3c0411fe254ec0778e74977f05ac0b6801f01963bd2226c44d28ad2ef606e80cb062d2ee6070901a976b034c06390b1062d2ec63f580dd175b042418b4ba780ce01b46e34349870604fc2db8348972f0c8c79643438e160d0c913488d911a0e5a5c5c08d2a452e1674b84851d3d24361ea83c5121a13925bfd57115350c061808392860f16dc1834b7b8c422c4638885b7162200da486c16316ca243414142618d26188c130863e96cb1c445b24b758b664ffa5b8c3e704fa0fc437a941d26ae249427243cf86460f3a5b7c61b27fd18e631c863b00c20c1a59fc70f06892b5656a8ab08afb478c2be4a298796264ca39849f167d14263788321064624cc2848585027d289e51383b914512db61b4836b17552d9e0c68bc296cb0c8ca594b5f90ba178c9134b518ade2d3e2c28b49827a0f4ca874b4597b2199c5e94ad79bc62e741b98ad696870f1c1644b3f882a4e5a59dd37917892ce6617836f17a52cd6619836f17b12cc65e2919d17752cbe385934a84b3096428348b184ae26fa2fac70b03510f3e2758d98864b) (q (ReplayFast.packedGroup 6 0x13f4465400982aa3a740048dc10022381c07e8e730306042c74d80ff1d22517c35f8c4f0e8a1ed433f4011801237040aa8e9d0022042c74d80cb04363a5429f897b03024c2471a8e970a7a019229fc1c5001234fc6e0421b838a00246e0821b1a7d0e9e23b8e988437071406380cf0022033410d8e73083600246e081551d3a042c74d80cb1a8625ec0c08e3500ca046429f8537074e24645f341c58022042c74d84390389196e6a1871a843700246e0803b02aa3a74008810b1d3617b46bf81830e7e1d0c3a3874b0f1a202c5048e690cb63a545928439087a086a592c10b1d36039406589a10142129471a847718f9196e0048dc102aa3a7401d8d7f0e8e202c39f874b02163a6c2f68011019611044fe8bd113423212256cc771c6900260aa8e9d0022042c74d80e5019603ec0818e071ce617b40048e95088212b40da81c1037238d47348c770cb63a642bb8477164a26da256c0fb1c0e042c74d80091d2a11040aa8e9d020639cc2f681051d2203944fe875310161afc256400980120eb61fc8e96801303ec70381551d3a00440858e9b075a3a540048bf7887210f47538e988013042c74d8479020639cc07d8e0702aa3a7400880cb074220144018f9d0fda1d2c4d08e35107a00241ef85110a2e2fda41ec0fb1c0e040c73989a11c6a039406580a1107a06d45f0c1b90aee2c2e32d8e68875b040c73980fb1c0e042c74d80e50882011c1d0880510063e743ec874b11fa009428c80a11c9e13c471a81b5264105560858e9b02aa3a5c0368479075a381c5858be11d2a110474981031ce60414748808d02163a6c07282d503d61afc8084be1880a2c2e1d68e0702163a6c0aa8e9708f2004406780cd018e37040c98e7308363a445f08b0a97eb031c06780cd083617fc01d80e5014206d478b4be79d223a144f98fcd1cd92f8621c8011075a381c0858e9b038b10f474c84411d4e3a520c9ce071b8200ec0858e9b08f2039410486bd0b160d043a687810f161fbc40281c51d2a064c2528a09087210f454bce69043752bc74c419382163a6c07285e5154e15dc41e843d1d32163c73481b903ce086c1b48192907b039406589a101422f3c64241c5838a27a21d6c01101f603fc07e8dc11d220d0462780fb01fa39cc07f8e910e8a1ed41d6945f0cff277c749458b8a2214b43898e4e875b03fc748810b0d7e3a6a1a0ce7317ea37020aac01102163a6c1fb852b1d2a055470380fb01fe3704a2f8e91223e1afc3a2834110ae3a6479b8643003619fa0aacd43019e00441fb8e950a56042c74d80e50882162c7488109020a39cc6e0883d0a4e3a840aa871d0759149e23e8c5a82ab3a540858e9b0882027400880e50196350c8788655208e3a642358477094a179455385770b1a006c1a28e6918764b4c5ef852702aa393a41ece73100a200c3a0874b191e2a5a2c5c01107ee3a540858e9b088202746a180cf0a560bcc35f83ff1b82043ca2f8b0b0bfe3bec1a0847d1d323a8479b858b21e100460858e9b019e032c0668e9f08f600442f58e7302060f1c0848dc11c0e3a4441e8b0b82163a6c0728b110d7e46a241ec01101563a5c06580cd019e042c74d8e9f0bd639cc1e38e070bce3a7422083f71d2902ae06580cd019e042c74d8e9f0bd639cc1e38e0701563a6441e80cb019a033c0858e9b0bd639cc1e38e07020637040848e91138b21cc3a688358e822c42055c10b1d3617ac73980cb019a033c1e38e070206370423d839f087a38643a687491f3a1f4c46285b3084100460858e9b1d3e02ac74b80111c0e20d473981031b8200ec45d88931d3122ee0818dc102163a6c23d80e511761294401874b10e522ee0858e9b019e20f621c844127323a5241ac08d00da042c74d847b01ca07b441a8aff1f421af46e081050d7e3a4241ac4f51b82041441e44f589ea042c74d847b01ca1af440284a5087210f42208e991d2a0e946ef46bd807601dc104810b1d36032c7ce874116fa35fc3e8817d1d3a38d408c80650a222ecc34ec92b1d2913d6036810b1d3611ec0728ea10d7a3a4408481051ce6370427a8e99073e10f42528be1100a200c4e287ed18b913d675086bd1d2204146e081091ce601b40858e9b019622ec34e89e1100a20043a0883116fa13d43e8817d0a222c2a34ec6bd1d22042473981ed020a37040858e9b08f60394067869d17ce3a544e28805106a12942e084390aee49324e2c0cb1f3a1d0474389c516fa1444727817d161522ee7398ea1011a042c74d86b915fd1af6046806d02163a6c07282d711761af2008c0ab1d2e004474f49f39b8237148d28e84802303fc748810b1d3611ec87080fd1ce603ec6e0806d02163a6c23d80e5100a20047ce89f300d624446ec80110fa239a41ef8b378a22422a4f9c0ff107b305474840ab9d3e27cc6488e99075620f470380ff1d220b5c75080ab1bbd20f674f810b1d3611ec59b874d0ea61d04405883d1d2204240828e731b822df4647817d1c692cde74f89f319223a641d580c7193e370408281031d2239cc16b82d11d423a3c6ef84391e2239b44d0859f1d0a38d4a888249166d327e6488e99017e03946528e91021239cc64f8e3502fa0704653d09d16f932961d582d71d42377c21c8872993f324474c80bf02163a6c23d80e5191e1cf43a388311016129421c854b0aee170264bc1b91cd1) (ReplayFast.packedGroup 6 0xd7416d8e8f00023a7c0fc810b1d3611ec07280d91d2204240828e731b8217ac033824d264a1af474b40d98012001c0da8127019606ac1ae8e8f01223a4c16d80011d3e07e417981931b82040c73981c101b238d20c9c10b1d36000474f847b00121bbc37586f101ca350c03b80670076430468790051b8a3a642208c371d29001e0858e9b00023a7c07280071c0e02340c98e73020604246e08e9100ce00ec04f8e93174a1d221d0c1230a62262a1bdc8bb1d31064e0c98e9284eb1104a0c89fc8327000474f81ed02163a6c2f58209000e381c00480e50196064c10e838b07123a440828dc10fa222fc09181691d3a14c427a8e968327000474f81ed02163a6c2f5847b13a1021641885c0800f042c74d80011d3e11ec07280fb01fe03f46e08e911ce6019c2f581ed00063a4c1c482d507161e1c4188dd90b7e2cdc734400382163a6c0008e9f01fa39cc2f580fb01ca393c3e887990f161d04042400182163a6c2c58e731892000474a80031b8219fc5e380410e7e1d2c00389fd0325001e1bd8e070b1639cc13a8e69036e38d402b8009023a001c09f427580023a54085858b000619fc6e08bc70e7a1f4c00380091d36032c09381ad136609d21bdc0011d2a042c2c580030cfe37045e3873d0fa6001c73980091d36032c0dc84ad1cd23a6409381ad060715dc4db4003800e162c7398009019603ec7038003037207047348e351286036602880d8843f0ffc74b4193a9e6381c07f8b551d21011608b8e4e800f06d40008e9502163a6c0038dc10cfe27a40538e06800f06d4001c0011d2a0024001858b1ce6312437786eb02163a6c07280cb1a86041407d8e911c0e011c22089fd0e9e1d443c687b51d260e2416a821f060612840148c89200900060c98dc106f6064c6e080fb1c0e041474880090b1639cc624810b1d36039406585ed008a06d40dc84ad1cd23a644a1847711260d641ae8001000e4bcc74740458ebe064c6e080fb1c0e162c7398c4902163a6c849878f101621f402283a3074a3a5c74c843d074121f60858e9b0ebe162c7398c490bda064c6e080fb214e381a022c0fb1c0e002437586f1018e350c02280431d0a38d408e8a668ebf162c739800300121bbc37580cb1a8605e40148e4e8327162c739810b1d36032c03b867f0ebe393c0f481931d3a17b404287430e8e1e344058feb10fa3a642568e0701fe517c455c01b146d12b60e084ac90fb042c74d8477145520f628b871290431e1473441938b1639cc3af8e4f03d201dc33f80670012042c74d80e507ee3a5c23c819301fe3a4441e874116563a3c12a88210126023c74c8e69024e018a410c8211d2520f603b8084904301dc2c58e7307ee3a5c0c980ff1d22042c74d84790cfe019c27e873d01091d7e00180090246472233fc58b0006002437786eb0196350c01487d08b17000c00486ef0dd6032c6a181031b82162c74a867f0052393c4bd81730bfe38d428185748cff162c74a80cf019a032c1e38e07020637040858e9b17ee34fa2c5c0cb019a033c1e38e0702063704063841b1d22042c74d8441138909d62bb875e80233a7413a897a800700240858e9b0a22004474a80030b163704a9d873d0e861d1c3ef876b0fa61e344058bb31d2e14ac29e8e9d1c9e27e47498e692a7e07d40938e350cfe39cc32b85770b1e1d7e4db8e988cff17b47f58bd1036a26cc74c458b8006004474a851102163a6c07280fb0206162c7038e731d2e14ac29e8e9d1c9e17b40f48bd31c6a014433f874d0e9e3e2c410878d13f215943cc8e6909e206d48dc467f821643ec74d40038006040c739858b1d2e14ac29e8e9d02f2393a2c5c0111d2a03ec703804702163a6c220851117661f843f6874b1079000e0088e9502163a6c6e0824b1d2e11e42c5852d1d3a4c2474980031c0d162e28880111d2a042c74d8dc104963a5c5d987e10e96002437586f1019e032c06685490fa20f1c703844117e9092e295853d12f50046288810b1d36004406180c108f211dc74b8e9907ee14f474e8e4f07f237044bd810b1d36033c06580cd018e37041258e73078e106c7038e9128be00ec35f8e58849737040858e9b0bda021439e87430ed61e3443e89f91fd604446f48e68810b37045be8ffb1c0e03fca2f40118a22002437786eb0de2042c74d80cf019a031c6a18e930006381c0088e730206106c6e08e9105aa021474e824b03e207d47348e4f0a7a3a5c13a8b7d0e7a1f7c27c88c507323a646338c3708722f9a13ac181110e38d418f90fc8497370401d8e91011a039414e8970810b3a4c06380cf019a0044739841b1d220b540018e070206370401d8067011a144400480e50a5614b474b8e4f03ea09d43af897102e61fa46e28e35118a092c08e88d51d3100467498209002237040828055071e02141bdc4051d3902160088dc1020a3a441c482d503d6000c703808d0a2200240858e9b0196031c2f6808502fe05e471a8e4f0a7a3da474b85b700da0e6458c4085811a22ac487401183d6000c703808d0a2200240858e9b01ca019c01d853f1d3a17b40c1821b1afe1cf43a1876b10921e3416d837b14123fac8e68e69036a393c1ae910a8007042c74d80e501f603fc07e8dc11d2239cc1c481eb0a7e3a74042821b0006004229fc52b0b163a5a10dc5ed0306408c6bf41559d2600460c1806703d6)))) (q (q (ReplayFast.packedGroup 6 0x453439f874b01da028489781b50bca08d200bce0708820edc24f80170206042c0018e7300123704033844101da02346a18e9321f61d4c3a5880b1fa2129c2f286b7176202247c481e503fa3f5c727897b05b605cc15a8e350a021c6a044c309000639cc87d87491d2600246a18225113a022416d82e3056a3a8438d91890daa125c0e68e351d3e3a6482a8e6881133a4c076808d000639cc0008849011207d40f88e9f1c9e39a424a8121110e422c346883b063e5292085ce93012e026404d93b31cd23a3c235835b12cd040e00b8dc11c0e040c220874d10e5040e74888351b81005e7038441008e02ac00e801f00a601447428e350c5a040c7488e8b1cda4c0c3a6801708b5040e2208047000639cc004810302163a5c3ec83ff078213cc74e410b888203b40018e730e9a20144fe84a5036a06f42f282fd1cd1040e2208047000639cc1ee839b15520ef44a487d50daa1f7c74f8bb30a3a144407dc98b1c9d002623e847b1d421b5474f40038002000c6e080091c9e05c48178e348157000477a40199e360acc7428e8f009a18b41218018812311043d940098012000c6e080ab0122101c74d40ab800637040008e9d02fe21ac71a409181ee422c288820111ea10143d18e971d2a3a7c5c28bb30bd63e7440290e113c2129474886b908763a843fa8e988013000c6e08001001238d40bf80911d3902960008091a17e101474a8e691c6a06dc7f18e9f080e0ffc74d8b8501ee17ac13a80299ed6381a004c0031b8200044354003841201dc0be81830fa238d474e811906823a7c00180090a6230940b4908b167e037c734907f1e6e3a5474c83fb0af2276474d4009800601dc10481831d3a0d0474f817d1c6a1f4408c80ef1d2e00a473480090122050c278850308aa3a54020839b027e0e0c02b8e070372318c3d984411d3210e43448e9a812306d406e8e9f03da04640778091106e05aa048ce931cd22e140338d430a2214a4299809104ae546a004c02900ee08240c18e9d068205f471a87d1023205a40048e070ade4fda004ce69170a3a5c74f81ed01de06e401d811902d214440478067000224ac74a90ab18c61f847ce80091d3100a603b8209000605f471a87d10232080441d40098e963e844fe82cf11ca3a6a001c0770412060c74e83411d3e07b40be8e350fa2046407780670002350c37886eb0dde000c703808d007602ac196831f06423a4c4958e9501f63a5c5c28029001239a40d9910b0402422ca4188e50a22376c74d40099d3e07b407781b9001100a606e82cf00523e842888f9d21550026749803b1d3e019c05280ff1d1e0b6c00440ff811a53fc750809f05c61cda07dc1191a8614c40b4908b01a239a40dc8c631d320eac79b89190cbe3a14a7f80711d1d02ae0018e0700ee08240c18e9d068205f471a87d1023203bc4438e5f184a39a42888e97170a06e4052c69d007642ac003d0990fc1000e37786eb00ee08240c18e9d06823a7c0f6817d1c6a1f4408c80ef00ce350c02b8003040239a40038e5f184a02942b78630814b2e1474b8511011e3a4c02b8095036a024412a803707320f7c7ce8fa105aa028e1598e9081233a5c7478f73264a00544e14007840239a40478e9300ae025474f81ed02320cb418f83210b6e059409f8399036a14ec0038e8f05b60d6c0048c050af23a641d58e97170a47ba004c35b011e16ec3e440079d26082415982b71d220e3c6e28389085a2d342d98b4a8007015c04a86ef0dd60d043e88d43140e00a418f8321069614442988e9310de0e6474b8b851cd2023c1ef8f9d264a3e8474782e329fe3a82000c0c70196002437580a31ce6001c70380fb1b82000c0da800102fa281c71a8057069100060038e0701f6370407f8e9100023a7c0518e7303da042c74d85eb01ca024474782b71b8a2994749409180ce07b42f5847b01220b4462a8b2b15fe1e343a0822105f63fea001c0071c0e03fc74880fb1b82000474f80a31ce607b40858e9b08f60394052878b0f1a1d0462a8e8f000653ec15b8e84800700240038e0701f637040518e730006048c0be8e3500ae029c09f40a5800e381c07f8e9100023a7c0518e7302163a6c5aa838a800f000474f80a31ce6042c74d85eb08f603940e284a510061d2c05280ab1c6a028c7398007019606d40dc8b0a8157042c74d80011d3e028c73985eb08f6039402181c104ea3a540559419014102ae003810b1d36033c21c843d249a3a62051c0ab0e9a032c06680cf078e381c0818dc10076001c0858e9b01ca43ec70c80a31d2a3a6421c924c8157049c71a80cb019a033c1e38e07020637040008e9f00123e743a08b7d02e606047278e9d0246262c1d085111d2e02ac462837a824f040c084800700023a7c32b8e6903e6517c06580cd019e0f1c703808d0206370401d81091d22042c74d80011d3e11ec08ecc1512b1036656f8fcd21f5001e00080090de215dc00380d91cd2164c38c81271c0e06e40de8e731c6a042408e805d059904760048577000e036473481271c0e06f471a811d000211548414127800200242bb80d908aa39a400381b501fa39cc0db8e35023a333206cc007036a042c74d80011d3e11ec00480cb024e06ac749835d063e07e474780d91c0e03ec07f80fd1b823a447398c550bd60e243c68a0711bd03660048007036a3a4c09380cb0356) (q (ReplayFast.packedGroup 6 0x3a5c1cd873b036a000c73986090032381c0378dc101ce02340c98b1115be3a445128bb101fe0ac41128e931cd20b6c05e81c91d4238d429a817303f2393c0b48e9e83270064703806f1b8200ec07380171d36000439e873f0fbe1d2c8c780a11d4210e424884ce81ff1cec74b80191c0e01bc6e080e7011a005c74d80031ce62ec41128e93017a07c4750894905c637d2037c0171d36101c00b8e9b000639cc03786011d3e3a742018e9507fa3a5c49f87e10fae3efc8218e3529ba3a1205fcfbf1ce501be0018e7300de3efc71a4089828604fc08f850680df3a7400b8e9b08063a540018e73000204b40ba8e4f03fa3be493f8eeb00de16b40448e99013623942458b6b05460e42044ce9d0032381c21f8c35146901be09680031ce63a740ba8e4f1df249fc00c90e703c22c0c4434019802e3a6c00c8463000639cc03781d70cb500660018e7300de074c71a80191b8205cc72781811d3a005c74d816903fa025404480bd0e49022600b8e9b000639cc03781d31c6a00646e081811d3a0fec74b84011d2a0e6c0b98e4f02d22e140e58e6902ce07f401e808f022a0254748945f01e21a6c4b8912b059e226c4a440198112000c739806f039639a404781d31c6a04540eb80171d360004201840707fa3a547758e9d1d2e13cc0ba806d0736393c00c91751d22097c267810b09221aec7504089800639cc03781d31c6a005c74d86091d3a0604044406f802e3a6c0018e7300023dac6e0806f046a182474e897b030203fc71a406f9ed6370403380171d3629ac74a80031ce607940fd81ff03fa39a474f8e931c9e023c0b98e3521d6193c748843908a203c416a8e99073a12043ab867a802f005c03780899ed63702037c06f0112005c0018e73000202fc11a86050b4a3a7432689c0817f022400b80031ce607f40e28e4f046e05cc1c890eb1c6901be0008089000639cc0c981c5046601bc05b80bf070e350c00b81b90e3641ec1608e911b8a3fd44f941c5802e3dac0018e7303fa393c0448dc112f605cc71a811d8ae6050a037cd43002e02240dc8dc101e60e1c0378e9708f201b408e41b99de244420c9c0171ed6000c7398001011208d40fe8e4f002e350c6e081731c6a3bc4327416b868605b20b4c52d06861e0a0b3c1f11d25047638d82c305820aec7488dc51eaa3a3a044c0031ce6005c0eb8d430e3602246e080f303a638d40e58e69022a06d40378e9708f201b415d8e8f1ee63a4a044cf6b002d01e674b88c507ca3a642e1894880df005c7b58017093e000c7398d431b8201bc03c8e350c9e1a5404480ff80ae3f72044c97b26aa0222068c2db2829022602b81d30c9e3e5483040799b8201bc74a80f3000639cc0b981811c9e3a74298898b211600cc734807921aa3cdc7ea8e9f1d323a842bc843b136e50e42934079800639cc6e081731c9e07f40c08e9d0a6205b44c5800107de2c82037c017000639cc6a1806f1c6a060441c406f88ce193a00bc0171d2a02240b38dc112f60fdc70380031ce601e40fd8e6903fe3a7c0b380891c9e005c74a8dc112f605cc71a8503022e3a4c08e80d1001201a4076808d1a8603fc0a181b503aa08947b986c500de3a3a0b3c0171d2a0526000862480f30224727811d002e3a5470380031ce601e474e897b1b820fe47498e970a2e1cec004806901da02340fa81491d3e1b547508949224e3e7474341499d2e03b404685e701fe1fd474c843d2a8d03fe75089490d72122203cc0171d2a04740448e4f00d2381c07680031ce600046a184051b8205cc71a8e9301fe08cc3f58079036a07542ff8e690e363a7c08b816681ff005c74a80891c9e10146e081731c6a140c02f80ff22ae052207fc11d000639cc0448e4f1a86000400b8e95080a37040b98e351d2607d40348e0701da08d40da81c9231239a408b80ff1d3e059e23d8f73056a3a3a07fc0ed011a00041fb8e9708f23dcc74782e510ea0cec7508e9905c61cdc8db408981fe059c0448dc082cf000c73981fd02d2007c055408982ce3a5c0018e7301fe4b2c71a8e07211639a40de811d03fa05a40158009008605b4000812501123a640dc89490cc20aaa044c43d0a420224337810282cf000c73980ff259638d400b8e9507ee059a07fc0031ce607f400b8e9502d63da471a80ff0a62059e74e8181177d03fe70380031ce607f40b5811d02ce00ac00480ed1d2e01b40018e7303fa3da471a8043110e39a40de8167022200cc00f80311d2607c47b98e8f0a3603fa0b5c73b1c0e005c74a811d02d6064c0da8e3500862d9428880031ce607f441d8321038a0e8c1d0834b1d3a01540c08dc0838b1cec0008e972a823a6432588d500aa28946e08fcb129206e617484972091064e71a8b65065a000c73981fd000208cc1c38b2f1d2620ec4bb83211cd206f45db8e8f05ca497a0b8cdc10076017c28883a507463a6474b9567188d05ae00b8e9500be2d9439d816b006a049c623858528f105ae02f834a823b04740da8e070002005c74a86251b8200ec74880ed234e2c4208ece910d7e0472093c1191255047600080171d2a189474880171d2a381c046849f000639cc0008dc128be00ec8a681270e8e416c1fb880b170a43842f2823503ca0472093cdc1093e000c7398e9d12f610440c082131c6a3a7c12592ca821729b44cf410381da36fc05040898076) (ReplayFast.packedGroup 6 0x3a54001800110d6370403382f513c2129435b84392272381c046803b16fa086c39e8387029201aa17ac1ed01ee000c402880712221d043c68b7d1ff253ec46f8e0705ea0c0e74282bd1d2101de03b82331b8101de09383b700ee104a17cc499057e080c74c83030bc508ee6e080030e820be2093ce9b000208ec125812704990d0e00084390882193470341278006049c74a953b0e861e3473980f7000e06d44f48e07039e39a40f3821d0bd63a7c29f8574824f39cc1a181271c9d0d0e1fb8e97080a37040038713068314442ba42fb9b82000c783874305f32df47fc82f39c0e0b46a2f82b5857a289211dce9b000e000c000823b1d2a017c20283f71b823a5c15a905b02823bcc74f81111c9e14741c092f0856b3a6c6e080f31d2e000c0da81d30392381c734803b16fa1cf439f877d0e9602848db84391d3224ac09381111c9e07bc551819129423a7a11dc23b1f7e370211dc0070286000c0da81d3047509360038142847727a47034149859e0be418b8e90804b46e473440198bda179c7398e9f09323bea00bc9f91c9d001e39d80191d3a001c74d80030002009412683d102920ad41fc801707de0b442f685e71ce63a7c0ff823b0e0e2482168c01b1519005e74e8003116a285c00b80df1d3e019428a8e4e856b006474e80031d2e09c400d8a7c84e3144c28b8e9f11de393a0e6c43d0399052600c8007004a09341e88e9d1d36000c0a4841127aa09549ac8e99087a381c3278e730bda2a1454386691519052600c8007004a0524126425594ba29843348a5e849b3a7474d80031d2a104c8bb84090a963a6421d8a5b0bda179c7398e9f03fe12642f189472a59009600c80070b520f2c2878993011100660038e9b09e2000428184ff1d2a15bc00c8439004a092e8178dc084270714a9e8a92838b19a44d340258006350c07980412a761cfc3a387d7101600941dd83c11d2e0e641ce8e9901363cdc293862d1d423a1479186551231006600c85031d2a001c74d80030ade296453984410946381c53d864f254a294c1b78a3c8033140c74a80071d3613c400181c51d2e0e6c10982331b82010400c953a8467000481742138a063a5400084411c0e193c02b864d1ce606d40e78e6904263bd46e0421383ce03dc2888003008254eca79873d0e861df43c6821d0bd63a7c4778e4f06d246aa0e2c5031d2a071421d81cda6b23a620e2c0030036298200cd2930e7d001e00c81c51d32084c0e691771d3a3a5400380030466092c703843f14b6155c530424b8006001c0e28e99003207348bb821304663a7400087fb0c9a141c4ae947b099e4a042468dd51c9d08ce53c8a7084273a541ce84f1000614449ca87fb1c0e011c21f83bb0faa1f743ef8747118a2df474b81f987fa37020e6c0191d2a071474c839d000e13c400184071b8219b47428e990006350c00d8a61153210fc20e8e07150625042ed8ad0838b001c9b081c51d3a101c6e0800309e2006474a80070002122c1fd8e97073619b4742805d099e30bc84a41c5800e00642a7917727d1045e8e48e9e80333dec003800107ea3a5c74c839f0a063a7428284f10006006c00c84cf091e124474f8ea10a26463c07fd55b0acd00666a180190d861c6a00cc6611292004600d82aa800f001c00c8e9701fe3a543fb917707fa370437484df022e004473941179dfa1c8a00cc0071d3a13c400180191ce60f2c74a87f722ee0e6c26f86a51d3e12bc2f181e5040608147348e4f022e145c0ac8775104a006c2b3419393f239a200cc007003203fe22e90e880e3145c037d03116f9006674e80031d2a1fdc8bb84df1dfa195c9658e9f1cd2393c28a8dd1127d001e21c84f10006101c2818dc11d2a010400383fb1d2e00943ee874716fa3fc470380f121d63a42003ce95080e37040038e72802f29dc2a68a7c80233a7421c84f1008235fc39f87d707760e742718e98800f03bc020800307f63fc474b873f0fae0092001c0171d36000c73980ff0c023a7c25d85e500e23a440378dc1000e25ec74e81811c6a4b2c2889067023207f400c8e0701ce019c749883b28f6488c16a801081ff00040018e73002e3a6c00c8e0700de3704003897b03fa3a740c08e3500e23a4407f92cb20ce1c4408c8235047606d40e483871cd23a4ca3d8bd50b123a3c40d88af215e3a848d98e851b8a09c20b4d4791d2903fe2638391047501c60378dc1000e3a740c08e35000639cc4bd81fd002e3a6c0008d4300e2131c3648235231208ea038c0031ce601bc6e0800712f607f400b8e9b000201c425d84b509ae005c74d80031ce6180474f85e500de3704003897b1d3a060471a92cb0a22419c08c81fd0032381c07380671d2620eca3d922305b600460088af30a9639a458e8e9880e3000c739806f1b82001c4bd8e9d030238d496590670e2204640fe80191c0e039c00b8e9b000208d40da81c91d2651ec734858909ae206c74790af00e246cc74240078032381c0378dc101ce019c04680171d36000c73980010c12001c11a905b03ca07f474f8e931c9e0fec2008e97170a3a5428e839b07be3e743f48fa10e8e0b5416d8adf1d220ac451240078032381c0378dc10076005c74d83fb080203fc35b80070d8e3a44a2f8e9305aa3962003ce951d2e06d400c8e0700de370401d80e71d42001c50e40ff802e3a6c2008e9507f6))) (q (ReplayFast.packedGroup 6 0x3a8435c84aa80ef02fc0a08e9b000a001c74a80770002101474e81b50bca000c1fc8e9708f2064e0ad886b1c9d056e0f487990a2e05543c34141800e02862018e9480ef03b4017c4031d35001e00380e701d202fc6e04007836a00142f280071d3a01dc727802f080e0ffc74d8e9708f209d2017c1b50bca000c6e089e91d361824739802f0f3101de0038e9d000a06d42f28003000204647f18e9f10d637044f48e9b0c1239cc0f68ca6805f1e2c012c74116f9001e0da8001000e393c0178025008f39a42a78047000a1794001801713d215845be84391d363a643a1848b0f1a2824739860120ce4b2c38895270b8e152c2a1402f800e393c0da8001039239cc0178439088210fc74d8e9910d637046348e9f0b1e4fa2017c0470006000400b802590d63702003c047036a00142f28003000e145c28a8e971d3e00940e48e730f321e243a580a1087210fc91d8e98804b39a40029157008e06d4001802501421d243be8a3b235500960da800308823a6c1fe8270800f001402381b5000600943f2874f000e27f40508e971d3610e421f8e990a9615dc0178e6903de056a017c1b52476072474f8e7318d207e2012c1b5000a17940018f070f1a27e43cc8e69039239ca003c39b008e179400188fd127e0f7c74d8e9f018218048538e72800b350c0028025089a001a00bcb7d01ce431a003c005004a122c00084cf0326381c126802f1d2a001c0018d4300ee39cc0e481d502823efc2458001099e3a746a190bd1cd2000c6e0840f28be2df42a586850e7a14448be853d0ed6005a0a0d0bd080e30bca2f814080ef00140c98e07049a06d400180771d3a101c138c88f1b8101de0178e95000a0094126848b0002064c138854f081e21ac03b95270e121522156c57727d909c610481b507f60ff42a58e9d1b8216846348e9f2476077a10dc7cb1661064e00280250916086a0b4c51104e105065138a30804b00bc74a800700023a64012811910d637040c9814100ae01740b48e06832700bc74a8001004a21ac6e080411d32000c0da81931c0e2df4073843f218d064e01281931d3a04647f18e9f1d3200141fd8e9708fe00044358dc1005e3a5400187fb03a6073c7398e690b2a03bc2bc9115145a2524337945f0d8e2a020c9c001000a0094435802f0a9e103c24681931c0e086e50587fb0cb5064e0008007004a21ac0178dc11d2a3a641ce80030ac2039c21f81b5255618b4742805d1de5056616780e2804b3a640178e9502b23a74012805700a201747038dc102d33a14512862d255105660178e95000a000c20383fb1b823a5c23f815900de0bcc6e64159800e0d02093c48f00821cec0348003000203bc0f494251fde1cf43be8849059e3a4c0718377040646ac7344025804a144403bc007050100967278e99005e3a540028003004a0ff474b88c50fc21f943a58f0713f239a403b81b50392073c7398e07008e03a49724077800600141fe8e97118a1f9478389f91cd2001c8dc40259c9e3a640178e95000e000c6e0804100ee02ec39e876b13f2009205dcdc10006020c5be82f280ef00bc74a8041000606d42b08e0703a6073c7398e69114a35fa017c0050006100420183f51d3a370474b802f1c9e145c7bd8e9900de231470387e514d63c1c0e78192805f001c49d4005800e01dc74a805f126a1cec72781271d3a02ec74d80050bda00bc7394149893a038a05dce9b00ee3a5400281271d3a17b473980bb000e086c28882808177000c06180bb08f212840048e971d220fe4a2f8dc12532313a002c0771d2a3a6c00380051276393c0a4847908ee3a5c74c83f901360024a2f801b170105260a48e9f00ee3a540938e9d00060564288851702d23a5a0acc00500ee3a5402f800704363a5c0ac81ef1cd207248dc421b82923a7c0ff80771d2a017c74d800300020e8c1fc84991b821cec07980e3059e4754734811b21fa0ab401b4159824e3a7474d80031e16055439e8159103237020accfbf000b01dc74a81271d3a3a6c00180011ce603dc00283f910d63a5c727851708f21e9c0f482cf02aa1e1c40092d5170643841c386b7264e3a420aac7df0ed60f7c00a8158800b3a6c73980771d2a017c0938e9d1b8200140aa821b1c0d055607b80030002193421c84571d32024c23b84a5100a1d047fc94fb1d0a0af40aa8e90800b370474d8e7302923a7c03b8e95024e3a7400181b502ba381c0e78e6903ce424c3c58f8b000a393c41e89f91d2e14440b4c8bd074643520aec0f7000600ec5be873f0e861d2c3c680a1236e282421c8a96800b06d46e081491d3e049c74e8e9b0006073c73481e721261e2c3c487410efe35fc00281910aee3c3c2084149800e0524727811900ee05a20a4c149036a3a6c23d81271d3a179c00181f70a2a0d246e082f50ed60bec0ac8e73000a05721a4c1271d3a14540a58e9b0bce16c403b8e9500060d220a4ce9b08f6049c74e85e70b6201dc74a805f000e000c0a48e731de6393c28a82fb05ea37041a4c3f90a8a29ca17ac51500060bd217dc51503ee000c3b588311bae16fc73485770cad0bd6079847b0bce1cf4400881d1ff212ac33c856882933a6c0938e9d0bce16c403b8e9500be001c00180f70292393c28a8a732372151473483f905f6375a10dc007000646e464b8a1a829307b474d80f708f6049c74e85e700ee) (q (ReplayFast.packedGroup 6 0x12ac87084390d6e3a440c9854a8237011474a85e51d36046c2ff8e9f08f604741ff8dc0823b000ca9d80470e8e3a644058e291fa1046e0228e950bca3a6c0028e350006000473980f707fe3704a9d80470e863a643c6809b09263cdc071805702da393c0e1879880af17240928051a8be28da023d53b200e2f42022ce951d3a001471a84f30006001e00d8a6e800b00140038057023a3a540228e4f0232011c74d834300a24c846e0815d028d01462d189ed2596184a023c0471d2e047474a805107fa370402080ba80a31cfc3eb80471d2e047474a8007000a00041fe84bb098e370432680411c0e01441cc83ab07d63a6421f8c43077901460238e970e760ff40228e4f0232047474a8d4300a21bc437586ef12323a14512863d00eb006c3168b8680a3011c74b8001000e001425d864d1c0e1d0c3c680451c9e179400180511ce6282473480750a7a2f2459f90d480eb0114727800502320804a8c8057008e3a5c3068051a596419c2a08344808b047474a80571d3a001c00285e500060004028811b1cd208cc6e08041008a3a6c05d873d0e861dac3c68dd71d3e12ec300864d1ce62824703404584663704028811b1cd2011c74b811d1d2a000c6a180452a7611f439e8ea10ed63c8c28889f880a3001c08f8e6900ea05a46e08051027d05a6739811d1d2a015c74e8007000a179400181170e861e34504905d1c0d01d608e8e9500ae001c00280011a8605a474f81ff0c0217ec74d83431f7e37040ae80451c0e11f43268ea120f621d4693825900e905a608f8e6900ae3a7400285e50006000428a8dd70eea3c1c41287430aca13c4125800700062df40a3cccd1c0d047e08e8057000e047c32b91770285047e08f8e9f00ae3a7428a80471d2e047474a8007000a17940018e730c220ff46e081170e86208c2b284f10285047e08e8057000e0014422917f0285045e0208d7e808f047402b8e9d000e00142f28003008e13c42d18507023e045c7278517263e20743ef876b154623144fc8e9f16723a6208bc005008e168c08e80570a0e047c4f684f11d2a0e6c74e8003259639cc3528116808f011c000800500ae04741ee84bb205e102a023c0571d3a047474a8007000600043268e07008e3a6421f81471c9e4c846e0856116fa01bc39e85110a261f4c9658e9f179e39cc1028be0828f011c74c8001000e193470380571d3a000c28b806f0495011e00080070c9a381c0a38e9b07ba015c74e80050bca000c0238e4f0a2e05a45c286011ce607345d48e68839b28fc5044047828e3a6c02b8e9d023a3a54003800500064c846e08b7d0e7a1f7c49f8e9f0c0208144548e73095a011a0b4c0571d3a047474a80050bca000c28b90ab0fca208c00d8568828f015c74e811d1d2a001c00285e5000211e41a180ed008a12946e0880510d63e7447e8e4e823b015c74e80070006047474b81cf1d3629ac70381471d3207346e0816900dd07360e7802e828f015c0e78e9b080637040038a6b1c0e047474b805f1d3a000c5be873d0e861dac3c68823039a13c40a381190236393c734851713f1073602b8e9d000e00142f28003263e159472785110a2604649658e9f136607320e7c11d00ae127c1198410839b39a45048e72823b2efc08e83f51d35047608e8e0702ba10e40e641938b9a2ef20aec0031a7d0476003800314d63a6c1fc8dc101e60474402874129f63fe474282bd28bd04760038a6b1d36000432680050bca03cc05f40ab80060fe46e080f3017e20143a082d11ff1015e00280070239011600380050bca000c1a1953b200e3f42003c0050bca000c0da80071c0e015c0e981cf1ce639a40f3815d1d2a011474d80f7043a1e2c3a0953b01563702022c15d1d2a001c70381d31ce6073c73481e7000a06d42f28003008a370402080ef29e20872022c3fd1d2e057474a839b080e3a7403680071c0e074c73981cf1cd2079c04781b5000a00046a1819305820af415985f91d0a3a3c74f804d048624fc3f0872d10d601120c9c5e50006350c74880f5043a1e2c7ce8791127e3a7c5f685f91d0a0aec0268e8f1d16090c843415d800e381c0e98e73039e39a40f381b5000a05741fa81930393100c6e041938bca000c077821d0f161e343a0819329f63a120c9cd43057a0adc5f68e911d1e2e1462a415d800e381c0e98e73039e39a40f3808f036a00142f280031d3603dc10e878b0f1e1d04405815d1d2e01b423c9089032637047fd94fb09560bdc18141939d36057474b8479000e381c0e98e73000a179400181b501ee000420281931d3905765df80071c0e074c73981cf1cd2079c00285e5000606d474d80f7043a1e2c3a08d4329f63a14161945a817f10e422b83a7094901de073800316fa05743a18e9f0f1a2162003c0071ce601dc6e080bf000905c62008e9c817f039c0da85e500062df43a1878d18920872003c0771b8200ec0038e95036a001400181c91cd202fc72792cb0a22171c0ea8e9b02e2005c21c843d086a3a620eac0e700ce179400186011dc63a7c74c806f163a15e474b82cf1172123411340bf800607bc05f86010c123a7c74e8dd70eda1dfca6985770af23b8c74c40bf9b82179405f8e9a828307bc001876b0efa21247bc91ab06fa3a4a05fc1ef0076039c001801716fa10e421e873d0e8e3a643be880b29a615dc9268dc308ea) (ReplayFast.packedGroup 6 0x3474f82030b1e04840d990c3063e4062006c07d1d36001c7038e9d082a001471a80030bce07340f481cb1ce607b405080f7043a1e2c3c78f8b1016254c7278201001a3a5422b89e105a210c2006c0f70bce000c0f6821d0f1e202c3c587650f0e026c20a80051c6a00043c989e100160034168815900d507a60e680071c0e105403e8e9b03863a742f385b1000a38d4888845708b23a5480684f30c162bba0e6c07d1d36001c70381b5082a070c88881c788b21a5432d41c39b8203cc08f407d800e381c000848b08a201f40da876280fb00040038e0708a2122c3b180071c0e01f474f845109163a740e58e73086202862f480051c6a000c1cc83a507563a5474b84f30a261a9a03ec58f06f1001e74e80051c6a000c04e8043000e39cc07481c104ea005474f848b00fa39a42c78ee31d2a13cc0508e4f0226283c84f85e508720afc3848d548143163c24581e9086501f60038e7304ea3a7c0028e350382005474e811503ce070c102807d0eca1e4c0508e950f123b8c3bf8df080fb1e2c03e40079d3a001471a8003000e37040738b7d038e39a40de851f049600540e68e94838f001c6e080031d3a071c74b8b7d0e86208c39f87d70e7a1f7c20a82711d3e001471a858f05e63b8c77e8e950a2213cc1cd82f52665071e20a800704e23a7c6e081c71e8239a20e3c3ab000a38d40de8258800f001c1fe800707f23a542498e9d000a38d474d8015088206d40de8e6903f6393c0e38f411d3d071e076847b0a2a0932003ce971d3a001471a800305e6100c74a84f3038e393c0038e9f0a2624fc3f087e51ebe208c74485671cd2049444340078c023be47758006838f3a5c1cd80051c6a13cc00181130a2e071c8559333018239343b687750fae209417acdeb0cd2159a0e3c7e11ebe071c84242f3800a38d40e3801483f707ec4548ef9024254643054275882a09c40028e351d3a000c07481ed038217a400a821d08061e2c74a8f9d127e064a138cdc101ce047e74e8e99000a38d46e0803d000609d474d85e708f63fc479d873d0e8e1f7c40584a508720b4408f827085a33a6424b86b91d41047e74e82751d36179c6e0847b0006001471a803d1fe21d1c40584a5087249342bb8dc11d3a3a6c0028e35000600f47f8873d0ed6254c72782bb0e8e202c41885e708f6047c74b85130b790aee0028e3503fa08044108e7284eb001471a8dc1007a000c13a8ff10e7a1f7c7bd8e9d04e309c474a42759a861132138c93f26b23a5a081d0311fe102461fa8e96802b3a6c0028e3500860054048805500063bdc2028e731d3a17b462490a681233704001888e802b3a6c74a800313d237040028e350086005474e821f13fa1d343ec8f9d0882040c1cd87710cce0ef200ac9fd0e9a1d9407684f3210a00540484259800a38d4021800316fa005c21c854b18ce0962081c4790882040a12cce690aee092a03fc0051c6a000c28885312ada393a03cc07f07ee01e203fc457000244e400292e90002115c89c82590b4201fa12cc45700b60e941ed86930cb501e674b805b08ae000489c83a50a22001471a8003080a10042b78dc11d360f6c01e80f308f2529c7f880630e7a1f7c12c80791c9e14b40cf40778a22026c0018001011a0fdc20284011d2e37045d38e9b01e62df423c873d0fbe0f944a48259092e393c2968e9f00ee39cc138904880ef001471a81c10bd601da138c2cf0a710966001900f1e0e001471a8251aa7e3a4a126c08d000a38d40018001022607dc3f18e4d059e1db4493874b134239ca125c0051c6a06f408a873d0efa08ce0b3819083f3001471a8e69037a370407381150006000474a89e90a3e3a6c74e848b07f618242678e9707362df439e87df0efa463c0b38ea103221b0c3638577257d07a69828ada83a7074c2038dc083a73a5c24580051c6a000407781e90e7a1d0c3ef878d03a606d40e087631c0d074e24580030002100474a81f9099e287475086c71892074a0fcc0030bca17f410e81ed1d3d07a607780051c6a00f40e7c0031fe102860028e35036e04540018e9d039e42140508dc080fb000424580051c6a1e04832807d1d22135c3e7407d800a38d408a81e70f0206442bb800111ca0754750800301ea08740f48e9d00fa0fec74b407d83ce023c036848700f907a62f28ee31d2a001471a81150916000c0e190850bd21d8474f87df0bc63c3c2888e97090e42aa0eac00305d2074e74881691d25073e0028e3503ce1e5c74d80ef0a3e3a5477185770f09070e0f380051c6a045472781c31b8203bc2a3851f0f023a540c881cd8aee3b8a0e1c0051c9e38d408a800308063a5484287610ed6541c0c9c3fd1d2d05a607a903482bb001471a8115090a000c289855b0aee3b8c74a8147927e4f9c842411d8a2214748458e4e808b01141fc80451d36370407980051c6a00f42f2800300020fdc7f8873d0e861d1c39d876b0f1a202c08e811f08ea11f483f80e31d421aac00d82e91d22517c35f8b90823f1cec00084ab21c21ae474882511d41047674e85e5000a38d408d8e9f0c22254c0fe8e4e8237001471a8003040a07fc1018e4f1ce639a40db8798808b179474d80051c6a000c74a8045023607941ff8dc12a7603cc3a1878d023a11ec74f85ff040639cc73481b7043904760018e9b1b8254ec3a3880b0bca011c74c80f31fa2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a82006c0071d323a6c07b80051c6a11fc0368003022a06dc00a8e07001a37747488e931ee60acc747400d836e079c08a804b100a201c3b2878d026e0dbc7ad4009800e3a6404980051c6a000c1fb852b1d2a012c1ce83fb1d3603dc23b843b07fe3704023953b2556179439e87470c5a1df43e9880b1d0a0be468b8ddd1cd219d474882b1022a079c83286b10d360a847474007800a38d400380091ce6003c70381c1002a0fec0078e07001239cc0028e35038200540068e950096001c00181d30872101c00b8dc0801f071c0048e73001a3a540028e35000600040078e9b01ee015c06f8475092a3a7c02281ed0bd608740da81b7222202d47348dc1003e54ec0d6873d0aee021202bc00f1d360024739800d1d2a001c0028e3500ae018c288852b0a5a3a5c7278479215601de78494da80c7015c0048e73000e001471a80631d2e152c91d857707fe39a43c28dc080c7015c0048007000a018c6e0911100ee17dc0ee858f27d901de0318dc12222015c0048005057e07742d0843280c7003c74d8479001a3a541cd806d00ae16c40048e7301ee001471a804b082a000ca9d91150e7a1f7c3be8bb30e02018c2f282bf1cd2023c08a81e7036e22440c890650e523b1426c831d0c3a3cba031c003001e3a6c0068e952a761d0c3c6847900da015c0048e7301ee026c0028e350002046c07182cf00c63d9c7344063811e079c0db899480af0024739800f1d3603dc0028e3500063a7c0f685eb209a01160068e95000e000c3c587412a76370410f87870006003474a878b0e8254ec6e08f9d1d3e00247398007000a2ecc08e8aa300530294727400f801239cc00383fb03a500260028e35001a3a540258007000600046a1800f1c0e002424584510c120fec2678e97080e01b46e08029059e015c75091d712922874243822d222a02dc022405788a2122c36183a90ec501166e080031f3a1fa47d0874701e2020c15a8e908053001c004848b07f63a5c0068e950136001471a800300020cec44c90491d3e2e147348e4f0a3a045402292f08013003474a809b0006000474d80770052370403380f32a761cf43be807900c63a5c24983ab1e6e015c727800901c60cec49381e51d3e39a48f58e9308f637641be84c480130004001809b1d3601dc01480631d2e124c79b80571c9e003474a8dc12a761d040798067059e002474886bf1491002606e80010012135c74988c11d1d015e0fe816d00ae4122031c003001a3a540148dc12a761d04079806700ee003c703807d1c9e018c0fe8e69011e059c23c809b00023e8416780e3092e3a8463082d700ff028c747407d88f2001c03b80790006003474a80291b8254ec39e876b0e8203cc033800125e23a7c2ff82bf067639a4167808f03de3e8203cc0051c6a044408980fa80ef003474a800300ee1cf4a9d80291b8101de288800d1d2a001c3ef876b17663a5c295807f1d3d00a6014800f801a3a5400380051c6a01dc288800f00f23a5c2038e9b002a03b42208bb308f206d40de8f9d1cd2201481082fc80f3003c1ff8006801f01dc04e800d1d2a001c0018dc101ce003c2958e9f00fe3c1c103400f9b8214440068e95000e001471a80031d2e003c39e87df0ed642ac0608b851c9a2b3a03bc005000e003471a80771cd206f400a84071b823a540258003002e10e40fc4077801a3a5400380051c6a000c0318e4f02260b8474f807700f23a5c5c2806a80f30fec0034077800e018c72782e11d3e07dc0028e35022601a4046800d1d2a012c00180011d3603b403b847b1d2e124c49383ff059e3d4405d407788f201ae978851d008b1dd43f490aa801b001c0028e3500060034703807707ee3a5c0228e9b002a03b40e081bd1ce639a42028dc1001e1cf40318e4f15460b8474f40638242262a022c401000d00361d28007000a38d4001800100f2115c02d80b5036a00346e0803d08023a6c0798ff10e7e3d7c02283db09e204e408981151c9e422c7344045a94e018c022805b0002115c05a8495033e4e2a022c45727310036202800781fe047c00383f91d29001e02281b5023e0eac24980ff001a39a40358e9f03e6001471a8115000e381c74e8003210a1d843b5877d12a606447278577085e114474d868100f9011608f80071c0e03fc027806b1d3e00347348e9d000a38d40018001016a114422b900d1d363a542f384f3014215942888515008a393c1378ef9036e39ca050c0051c6a0454001881f103a3d7c3b5908512a606dc050411f800e381c07f804f00d63a7c74e80051c6a000474b8513023e02d421c845108ae3a6c74a8bb32a96146208fc06b1d3e3a7474b8513170a03fc0028e35001a39a408a80071c0e000c0da81471d2a01e422b84031d36179c2ad85771b8625243308a7681ff01ac74f800d1cd2001c7038e9d082a00046a18dc1023e070c07880ef1d363a44739848b08a236ec74b80ff036a075c0ae90bd2a9903fe28980051c6a000c535801b1d2a13cc07f893e8143393c03ecf4d1ce501ae0358007038e381a035c06b00464f82035cea71d2a12540028e35001a39a408a80071c0e3a740018001016a06d484287610efa10cc2bb8232801b003474f806b036a26cc019827680d701f474d8e9d000e381c0068e9f092a163c9278e95000a38d4001806b1c9e044c84287610fbe23f47a08e9680d7) (q (ReplayFast.packedGroup 6 0x28440da8e6903de002c07980f91b823a4420282b3057a3a747478e850a2e3c2c1218730801707bc0028e3502263a5c0048e73000e3a64005876d1f161dfc6168191059e15e474f81ff078e127475082d705ba01fa005c1ef000a38d40038e991d2e11fc03680930006393428b8e9d080a370401e8ff102821cf2004c00900163a6c2f580f7000e3a6424080051c6a000c0148e97001a3a54025839d0876011c2528dc1100a0ffc3ec84db1d3900360148e970016003470380091d3617ac0f680051c6a00041fb83f91d3a370401780ab008500a6005800d1c0e002474d85eb01ee07b40038e99000600041cf80291d2a015c74e851309f21f947ce878d100a02148494029800e3a641cf800900163a6c2f580f70902000c21d8047094a370440280291f3a13e202bc00b001a381c0048e9b0bd603dc0f680030002101411d878b100a021410e4043836a44e2005c00903da001c74c80051c6a000c0058e950096010c02b840707f6370474b80ef1fe21d0461640579d3a001c74c809300163a54004848103da010c02b8dc1000a38d4279839d00060ff43528e9680870024031804300d23702014c009000a144c08e851d00523a72034c3fd080e3a5c2898e9c808702e416780051c6a002c74a804b000e3a6400484810006010c7f8873d00ee3a5c88a8aa31c9e30540348e910e7602f44a44077800a38d400083fb091a3a744a9873b1c9e038c034c0071d3208044d782ba80c702e40318dc1000a38d40058e950096001c74c80090902000c7f8873d0e861f7c41190ab1d2e0fec74e85e92341018e0038e9900163a541ce8009000a38d400183fd080e3a5c6f78e9c80873c1c3a180b9000a38d40058e950096073a005c00b008639a404b8063040207240038e99001212040f680051c6a000c0008067007a03bc7f8873d0e861f7c3e9818f0f1a0b3c10e80e3092212347508e97073e231498385b30d3e1092031c009000a38d40018e4f0806370401e80ef1fe21cf45518090808700240038e99000a38d42bc8785039100be01e8d7f1f5a3faa005c0051c6a06d40e08a6b1c0d00260038e99001611fc23b8e971d3600241fa8e9480133a7c00480071d32002c23b8e9b09063a8474e80051c6a00bc6e0803d1afe1d0c3c6873f0fae1cf43d080c108ea0004279839d077610e421f8419082e381c3c280951cd2080c43a80e3017a3a3c0ea8e91036a46449b58e84805f001c74c800b08fe3a5c23b807c80173a4c0f580091d3a001c74c8093000a38d40058dc1007a03bc6bf808d0e7e0b5416d874b1d22010c1598e06801700bc7508e9300123a7474f80071d32001471a800100ee002c03182d505b63a4443a82b104063a147348115036e01a42018e950c5a0e743c98deb0fba1da2034c0051c6a3a7c0178ea100023a4c03b800b00c60b6c43a82031cd206dc08a82051c9e07ac0048e9d00063a6c2f6868102b60eb474a400b80123a740038e99000a38d4034800b00da393c74b808f1d360fe474a84f3087601e2047c06d032501de74f849d00123a740028e350006350c07b80e901ea3a6c7038e910d8e0b0415e840318da3a143208e9523b618b40ca84f314d1018e74f802f1d42127474981eb00123a740038e990126001471a800300023e847eb88490fb21d2c3c380431c0e02540278063036a06dc05a8e690872080c07182e91d220e2411085ed1d360ff42018e970a323a52031c1eb000e3a640498fd70e9621243c380431c0e3e843ec800302d2424c7488e9b080601dc74a4043800a27ec71a402f9d2607ac0048e9d000e3a6404980051c6a0b8c0318e95005e381c02180e9001a0724046c067011900be74982e303d6002474e80071d32024c0028e35005e3704033803d01de02367a88d7e805f018c74a8e9305c6002474e83f91d2e01b401781eb000e3a640498003000203dc2f695032112202c042c1b5017e44e2031ce9305c607ac0048e9d000e3a6404980051c6a13cc02b8dc100c601a4005806d1c9e3a5c03c843b00fb0ff474d4079800e3a641ce80051c6a012c00183bb0faa1f6c3e98767084204e42bb81b5036e2b6c7344063800e3a6404980091d3a3a4c0f582e300ae370403180f701d203d474d8e071d2201dc3ea87df143a064a03bc0071d320e740028e351bd618b415e8e8480c7001c74c809303d60b8c02b8dc1073a001471a84f30096000c7d08fd7227a1d943ec8fa30f0e0eec21c843f1c0e44440da8169210a3a4400982b3054a3a3a02bc06701de3d4408b4045822a39a2004c0091d3d005e4ef84fd0f5900360028e3503820052004c0091d2e001c74c80051c6a005c022800d0a2214b446280771c9d01160028e35002e3a5402580071d32002474b839f08fe000c2f285fd1d3603dc21d84a5100a3e743ec8771077a190c31581c508d2095200bc0071d32002474b839f08fe01b40028e350006000420084051d36370407b803d1fe208ec39e87810fbe0f844a48e9303d64c947478875040608147348e4f036e41941b49424801b001c74c80091d2e11fc0368093000a38d400180011d2a003424784071b8203bc7f7873b0e7a312442482cf01c6080c1028e691c9e06dc093400d80123a540038e991d3610ec07b8e97001a39a4101800f0f6e20144018f9d0fda1dc44db89490aee4fc2007c73b00021afc35c8e910f3e) (ReplayFast.packedGroup 6 0x2912017d1731e361a2c95693fb075e303a014d44f168900960ce922480330c44347885d244e1c2c561897503fe053c5a1401598e60f8c8b9400f910e4ad49408592801b2b54583400980121cec0068021006a0d2a006c73b00122d94002826316f637ca004c73b0dea002430f8005048e1aa4a408df28013001499f91dd01a6091c4869285000a4cfc8ee80d3048e098c5bd400580120014a4e86230d164f3c0018abd183e289449e952b11060a8c1ab4009800a1a2c00d89230012132c3ac40098da60c4c3ac40058e66006c0048003294e49bca978693076e0f5427286150dce187c15588e1000a027400682c7137e1bf400787cd08da0ba4013400f971e2e445ae88c90d32409c341400d813a0a7c159893d171e2e445ae93bd10c61ffc2238449082a232425190ff17010016349952f0c3e1b9c52082cb05ca009a001c0050006002604c80950d260b2a001c009001a101420180030c4a0334067835316e21ad4924400d800a49ba004c0050012003431e93d30dce188ca428720801b3dac0028625020a2902004cf6b00060014399801b07ce0024312926e80130aac06680cf020e041435a8e8b00122d741fc935912e5000e002801b0dea4f34a4e93cf034a0fe41ea84050dda1b9c9638ef7000622dca5a8119024225a41a98f6b1dea076c0828af51d162abc5748e4080070014345802b0005001600280531dea031c45b8df2800b1bd400283f90c6a10144af400b805600c44924009801a191c4504005825200145b2803307ce014c7b58ef5019e041c34986d10862014c77a8129020e001e7b5801b055600344b98b5d04da2f7a002c033005604a402983530e22058c2db834c8007190431d83d50c4a031c45b4001801239cc007843900023a5400583f51d36001c74c843d1c0e28841d1805b000600346e080051c6a00f40798ff10e7e3d7c0da8a111cd2045409c84f12a4a0f6a007c003001a37040028e35007a002c0008e9507ea3a6c0798ff10e8e202c0038e9908ee005474e80091ce6129425385e71d3e07fc0074001800a38d40068dc1007a000439f80ba8003001471a80151d3a13cc001800d1b82001c74c839d007a19b474280091ce600043eb8f5f077610e421f8e0726d606d40e58045210900560028e35001a370401e800b001239cc0038e990126000c1fd83f71d363a54079953b008e10ec1ce92ab0e7a1d1c31687d310163a144db8d171bba15dc33a8e9105623c4c74f8e930b6a0342006c00b07f2005474e800d1d36002c0038e99000a38d40018e9500960e7421d84f30776425c3ed85771046006c2b585670bca144400c401587fe002a006c3fd0017002473980071d32001471a80031d2e11fc0058025005206d400a800d08063a542038e9d1dd613cc85587e11ebe29bc84281251aed00366e080051c6a00a401280071d323a5c0048e730006350c03788c51c0e1fa43a3948d01e2003474840158052002473981b5002a381c74d800b008603cc0174043800e3a640128e97118a1fa43a38029001239cc0da80151c0e002c0028e3500065234017cf4d1b8100a6012800b1d2e002473980071d32001471a8003005e3a6c0148ef91b8200f40798102805300bc74d80251d2e001c74c8d430bca00a40218e0701da10f4aa44043a22206e42328df8805300bc74d80071d323a5c23f80291b8100be00580091ce600bc30486010c0e3a7c02180091ce607f40038e99000a38d4001816d110e456487f8e690af20dfa021c0091ce600bc3009226805f0024739800b03fa000411a4029801239cc0038e99000a38d4001803d01e6011c7f88e950e8e202c2528439087a288470340258a220024739800b03fa05aa005ce97001239cc0008e4f0016009428e85171d3e3a7482d81b51ed6381c2038014804b393c0038e991d2e23140028e3500061f9478382508017393c74b80071d32001471a80031b8200f400580431189002e0278dc10016393c74b85110a3a145c74f8e9d001239cc2ff81ff000a38d401e80071d323a5c1cf847f0006009474d80f31fe21cf43a387df0fa6202c9838bcf084600bc25340259d2e002473980071d32000c77e80290aee117c5e78e07004a1fba027c0051c6a370401e800b1c9e044c0038e991d2e0e7c23f80091ce6000c74a806b009e3a7c28885171d3a17fc0318e9b1dfa15dc5e787ef1f3a1d043ec9307010619ac1de4063801239cc0ff80071d3211fc001953b01e61cf43a391150fa6202c3b789b71a2e00be34c857727e23a82014c0091ce617fc0ff8e97000e3a64000848f1dfa133c2bb8bcf0e761fbc3e28f9d12924c1a005c0051c6a393c08980071d323a5c23f80091ce6000c0008d430872002c74d80291d2a10fc703802f1b8201ac74f848f0c02133c02785111df62b4474293cd144a01d202bc01b170d013e02590ab00871f943f48f070e8e242c726402f800a38d408980071d3211fc0048e730006013c8888a11080e06d47348e9d03de145c84281550ec100a6727800b1d363a5c0148e070392001c74c8003080201c474e40299c9e002c74d80071d323a5c23f80091ce6001471a80031a8629ac0e58e6903de00a474884031b8200f407881710a2e3fc40aa873c805329ac006c2c10751002e21c80051c6a044c0038e991d2e0e7c03680091ce6024c001843d0876381c74a805b1442))) (q (ReplayFast.packedGroup 6 0x3d243868023010e1c840369337139a4f5438a8ccf154a0b320b2c6f113ad057626784912209056e7328d7282b308941ca415599e61c6a0a9c1d7072d05260ff814880b3091c02c414f965a333a0a3c1ff2a5905068ec9345058d04f60a18f6b1f7e309a09cc887115a1512025ca1500962b2c0998ab2826f0dac08d413584ba0ee419587bb0f7a214436b413193e21512097d343236504ae1c882b106bd04a61b28964824f1c2c92e9187244e080c58a872082431814ab9411f84262a545478673055504761d8840a819b009c1ca8721019a036c11a40f98ab217ba075ce0b01f203ac6ce411b8036294208bc2391b8a22aa005c01f001504563138bca82271bec381411180362f62081c7070a4903fe37889ea81b708bc06d40fb866a2bda07bc52f142503d62b7812a81e7032c30740e98ca64f4a06fc01b1721035e9a181ac81a3519c5f740c9803e124418889750e5611844da40c186d6014205fc01b178902ee34794a7183e4f6c5618913155a005205cc3c5244902de26f8b5081231ee4000407b908a4eaa028cb3d00f601445cc407b824a3032028c0511202302c33c8c0c80a30dbc5fd4047a68a0e4201ac7070e4200d410589d30036480201ac035071a08ac112920f1a5d00d62d586f711fe23e4023805115120e544ce813d0b0a0b0401a81df0406178c459835280a323fc2d586f710fe516c7da80bd040602ea023c5ab0dee251c26f941f0eb61f9c02f813b02ca4c34444400f87e636d40078e5d017d003e05f8047298202e400780dd098e1ad2007c0bf008e530490380bd01220d4405b8047298201ec2cd91510e12006c00784072512014205fc5cb0e4902e62e5859b0916124406b40b7808e01eca6085cb0b36454437486df0b22122c22784312842450205ac0e7234e3782023c047240e172c2cd87230e4a1ba436f86ad0d5e164473d8227037625dc01990b50861011e0238b888157192475c40918b96166c5018591118e024405b80b48123481c2e5896f0156066c04840b78b3631c477840b58b36172c06480ab140616442188033035625dc41f85cc8157172c2cd8e7b0b2a1c7c2768edb1bbd02467da8a9f113902165e18085178101f603e85731906028c048821115f608646118a8904122f0c2b780b91b610246055807d191a15bc05185730a9e1bdc4848bc3190630f446b8841108621349168777178631bc1b980c115f62fac64e8153190e0614645812d06521864a02940880fb15cc2b78091123601f463a8bc5187e13641b58373181a2c0405b8c9d044a324c5af893719322fbc37586f90c32107418d835f053e48da03ec5730122246c05a80ab014615bc2a780c101a2246c05185730ade02fc1b9807d0b562be45758337083a2c3203ec91b0dee1c6c94f807d18f62be405c8225126e1c1c1558667190101f62be8337031601f41b080b90dd6089449b40d197b22f045ca8baf09b216cc25185ee817f028c2b78ad701a20dac05f8bd881a3301c03a83368183489c42e8b5f1df6080c1ca925d15ae16ac54480bb8582077a048c0b5014615bc2a780c1017602445fe40bb81760dbc5e08b951146394205dcc210b8a02ea060c573167502d605580a30ae602d45e28bd904222b2405fc56f178215cc5e2854f14522ebc9d4885a816b082405580a30ae615bc2a780b5043202fc0608c33184228a460d84a3153a4e5a060c5ab0dee2a2477880b906d6301c0608bff0946306205cc0b901be2642060d3971e7a062c0ef898500e902fe1088b0f1186246c57584a300fa4e5a05dcc2127ca2f7205ac573014602ac104856f016a02dc107839306a652e43d740b78dee16ac05d80b703bd02ee0cc8b3b01730e4c5af8352816f2cec4c2871a816b15cca3540ab92ba02ac24d8bc2815715bc2b980a30156153c05a8bc5178216cc19b8e51082a210482b8829010b02145d740b58ade15cc05180ab06e64e1c5808af900fa0cda055c209041e3d24a4c870b18720062051c01b0086028c052c373143d028e4ae854f0ae6006c54d80ab016a298405280a30ade010c54685ab14fa2a64474884106d6294441488d12a2a2a0c1b781a10bba176c52b8f032996038a05ac8850145029600d8a99014615cc00d8a8d0ade29f42a780a5082a25045418a2900f10296051856f003629f42b98a8d016e02d4431882f1d8e029205bc043014615cc00d8a8d0ade29f42a78b7f272e0dac541898314a102d600d8a9b24420aac3838ae315264f7ca2240ab803615cc54680a30b6215bc53e85b3014b2a0c021898306d62942051c01b00fd02861b7804281230d5c2fa408f86d6010a046c3b711b10216a8a885a805f1bd43459363005d01fe50f8373148901f65868afb083a2baa03ccaa1153101c6a4f863a805f01c401780791e32131c914807d0bca2abc189801b02861adc57a8e431c7e11ec39d8913003e00cc05a8ef5086a013c6d48e3d007610f4254407d898e107c1ab407980f21a2c2e985d107c61b3436984cd0f8901e603886f512ea4ecc9878ad8805f130403883cd15c628bc017873280ef04d45ca407595ca305a038c68b00e21b2c037916a80e31bd43458ee680df18142fd828e80db1bd43f9406b80362afa034c2310452533c3aa80e280c70fc438682170ade276a027caf51571012e098812f1725011e2cd9572808b09b400040438036) (q (ReplayFast.packedGroup 6 0x11142c1945b0dca130a01ac8cf13ee00d44f2894d088a017c4dd806304222a244784063806a27dc4f2894d00be26ec0498003066e275202fc1330abe280201ac94d006a00de1b5897e806b247c5cd802b11e2068444b91550c060d8c390887501b62bc2015c3731299002600d8bfc800f2d9c5ce40038006137c37b800707a200245a9870d042e26f4031803100561c64443816102461cd40358361113a290c5bb40098e7600240018709029900ce7f082cc801300244ae806a8013001c1e8800906de00a2016c01b003b199c1554009800e0f4400d82ab166a199c6154007805a0764004805d0ade45dc4a390af0006137c1c1925702320074003854b0261001e1aa89ed128e08dc2b79177215e00cc07a933f06aa42bc003401d928e00240ec84df0ade017492b8119070600b4001835513da08dc8bb90af0d12007411c810720ed00b6016939500060d4c446402d801227b42b790af1e3600d4188830f005900d64a381d90ade45dc0048f1b00ba000c26f89ed215e08dc1aa838324ae1a8408c8033847200761aa8237003601e40028e7c8013000c07a93950e3242bc0ec8947003a2ad41658ec913da00d42b79177070600cc2a589f1085e1a84004854480672ad400d800b006604348174035803a42bc0ec89ed0ade0c44187902f005b0fb4207401da72a1c644a390af03b2000c07a856f058e0b3476491110c9a193c0658f6906a6045a005c34f055625cc5ae804517bd0026067886a8007002437b805f0006002c38884df1271002e0ec894700ba38143ae856f09be2a2c3ad40098006017c38884df0dee0074005800902762d244a383c3006a00b401b8257230e04945fe402d805a1bca01ac00909be2d24005813b00be1bdc4dc801d176a258a004c00b0ade137c01a85071266002201ac00b0ade42bc38884df0dee1c6428281d10161002e2b790af0006017c38884df0dee507c04381d91c0a50bc38c83d30016220c4e480bc803b15bc857800300be1c4426f86f7003a381401a941f010e50bc38c80bc806b0074001805f1c0a00b42b790af0e22137c37b875d0b5602dc12b9187006a139c6d78b9f10de175446e40358e220074001805f1c0a00b43ae80b704a60d3437b871100be137c00e80031c0a00b43ae80b704ae2c8c8c385ab03663c0c01a853d244d00d6857856f28a624140ae401d8ade137c3ad8163215e017c38886f7232a288c074801d016e22245028adb1266497438c80b0803b154c001801d01a60354481803481d3507c0ec871907a6220c01b40c58e22058c1a640b181620aba001c4df07a2273c0014009801204fa05ec629152202c601088b080bf02c402f832306420c7c2b781d9128e03f409f40b180be0c8c190831f017a16a434a847101624b8401b813f075651ca05ec05f01d20c8c190831f0dde137c2d4869508e202c49708037027e0ed44f1842b0179017e02f8321064624541e883210646017c074902d027e0314a0f405f81d20c8418f805f00b6307438c81e3017103a618f832101d202c42b780fc8163137c34a80b107ae01743e040fd89be24cc38c85ab183a142c78a82ae81d31cec074856d0b461422074c3210e7603a405b823681d31cec58180e906420c8c39d803712360c7c388838d165a03f438c80b709be1bdc09f88f30a1a28844ab40fd86420c7c38884df0dee2a245bb88f3201103a6349873b06460c841e48036818b1c641328882806b15bc26f92490d6a1d6c01a8c46817b0c8c18f828922d23d2a05cc01b15ad021e1e181d88067006c11b8357000a000473c8e711b6639f46fd828d087e2d7200fcaf51c4d002e005871102c600241e784eb09de080c019801f0062175c1ab83d9035d002e582871109d6058c2778087001615c400483cf04060c8c01581af230e0d341758ad30f5d002e00f803104ca00cc00f802b00621bd4005408780120f3c38884eb02c613bc3ad8453160a36b2005c635060d00266d0814307a21bdc0b1871109d61d6c5cb4005841e0852001c005000624b41b2892906de04a2002c00301aa034c924800523f21ad2002c6f507ce002c00483350205000e043800500064f349e9870b004e2c145eb8acd01d1021e0028003279a4f4c1ab863d0d2609ec0624003810e1bbc311861f0c66000c3858759183e23eca384003810e188430f86ef000a49249138ac70fe214b4001840e810f098c00286f50e16021c27493eb07d20ed418f83850d2602f405c833f0e4e03f44fa93ed271a2b6205ec087000a0fa41da84e9070a1c2c1f380fd0e460f9c00283e9076a13a41c292ad0e1603fc34987212ae64cc4555840b138e02f490540ff8a5a512a07ed2ad24924cc4074c85d244e1bd444e869305920e5407e8c50810f1bd4a40870b0b6e021c01b40af87aa0f142db86f507e2187c08a88ea800b02bc00240c785de1ad2057c3d5078a16dc38886f50c6e18d431c80878de6091c07f400b8e221bd41f880e915c6002c1e283d5022a000c78284e527aa031c7a484ce80db153c14083f10e1a0594a67836111a604e2011c2810bc2153c930870d063e008c8b3875b06c20d5c2618ece80470c7c14085df0bc21c342a7802328e20c7c140854f24c2533c1b088d315b5008e18f853700da1784930816306be177c13f827d06c20ce446d8adb13a602bc0118265111205140ad4023814e) (ReplayFast.packedGroup 6 0x80c13440d19102022c03540c18e160302064cb9504da2c9a060cb61244d002e00d800a817b1b1c39040bb8d5a293486d407f8e0e0aac3858709069e4cfc4a480010e3a01fc05540af958a3c82015c0af2449005e0158016816f00ac4b840b180564042052c3b904ba04d436c86db0c5e214c27d409da67e0502012c02500363234022c01b008a321c7a4809c8143414c1ca409d855619ac5bc4045811626247a4868b01764b241558b79069e01145f540938d5e0c2c366408b8d1623ecab991f929ca107ca5380c91225022626390370ae2173c147402580360092034c6eb06be2f5c38386b50e4a54a49f740258112279ca118c8b0116302424d832500d22fac18d80250dd21bac37c87090e0e0d7c155829f0c364ef442f886518ae01f45a7402589360c944f386b70e461c8424e8093122e1e945bc89910cea0094643409393ce023e03488cc811b210443885f3041226a436040698e1601a2045c36b01132f0c33c8b1a80f307f4457401d823e042c6cf801d01ed01de55d806f8e0e19bc155404b8e160d4c023c06f0dbe1ba41c983910212012c0458047061a02242cf83b300f21c942cc86ad124d011e045804b0e0e1c2c0238001072655cc00782090e161c1c2cf859d0b42023400d80d117d22f7c5fc807717c6128c8c0855125f902362d087070dce1baca97812b011a037c5a08ad6811b09b43e382aa81171c1c12f8b8881130c34362872500f3176c20d404b8e0e0e441c9806f00f208a418a8b8900f21c1c3858393045e011c00d82ab009601143b9404b845e0484ab985a30aaa050c0258e4080f31c2c383804700f21c2c3838001010f006c03fc2ab182203442d9807e80f31c1c3858047072601e41c8407f97d201145b940798036097c38586e70dbe021cab9869300f216ac11291890aea00c40b68287208618ea03cc25f010e0c24084870b00de01e403f82b11e1a249c8248efb120e3ac47528e6f06b62f6a043c707171101fe37395730d2618fc1e886910b5d01e637590e506c101be9d991f280d30c7c2614063891e229a021c199072a077c1598362803f26ac924922710ba2512003c0431f8e203441390d90b62204c3fe8443093e007c003896f00d2018c05f40699f8e203441388130ffa135443685810f39018e26a85810181001e003804280bf0dcc580404380863232003cae11f8e13544068827000e0dcc2c08ac0800f2b242c080068087007c02188611916488415587fd10da320c4f380690e0e1d541ca89610e45010e4098fc717864a74018401fa8462b847e38813102e1ff43bd8447088603b40df809d03162cd45b68abf10da2cec2d3801f03be0784104812d0312061401d9199235500de263806f139500c6021803100be00dc270837306d6287c08d8983289a028c58440379532017c01b8a8d150601e4018804306e60dac50f811b000616acab9812714fa2a4c52584d928223b1a02fc91b0063010c05280a114ae017c05985ad0062105488484b1044a010c09b81510d2a16b40508a5711a2160c4cd8a9f0a45017e018841500f2023c08d891f289900c60438a9b00c60a7c5378a99008622ac03f80311526450c12e885f109e017c8e140318142295c188868f11a223ec4898031083e1b3425b81a329fd021e0318043014a22ac33a8a93271a22ac54c829f006e2a34530866f0556021c34388630cea1ffc549808d10d9021e0508a5711a21a5c92489dc80c7010c03180a50142295c455804306d6046c8c3835301120c4404340898142295c8c383530d261bd416481530e35018e0508a57008622ac1b583730236287c8c3835300c6021e54d866f13a60aaa031c68f16460c449528b770592072c78f403780fe007e031888100c600bc54d803714c2007c54c80a114ae2a0c03c808714de022404593d30555022e26a822f0b4e48846f2885f10c616c4408882f10ce153c43b40899506021c53784d5006e018c0178a9b0142295c2d38a61153223441db86710b622f946f2882b055620447e3854f0ab9021e03183d100c6007c468879a80c7028452b8063014624ba031c063025a2a4c0508a57045e169c01b8a61153229bc1dc8087013a077c0c5800f150651bc79993c6810f018c01b9141067a2a4c5308a6f077204b40508a57045e06d400f85e50086021c37e93f7200205146fe8d9b1c0600e412e8222810f29845418079162651ba031ca991526028452b822f0b4e00dc53094ab03ba02740c5808714de003c541807900c5021e0508a570b4e08bc0ee818b2956027401b8003162e29f404384e12659021e54c8a61150601e426c844722b63b52031c3b922e24f1a01bc0a114ae109c03f401f8142295c01b812d003e1a540438af50dee018a043c0b32955007e02181370086029400f884b104e298401b812d0142295c54c85a7045e52ac0ee92830586062c5418a89278e29ba01bc25b0142295c021808f023600dc00f88550f7e0dcc50f822f29724cbc52540378142295c02180a50b4a08bc01b9184803f007c5498a9904b6470c1db80a114ae29847008a6f0b462c5c051805d125e0222031c71b28b6168c57a401f8dea1a4c021837328b6287a002c357028608dc002801e80bf0edc1dc924514c100de48d81430166528a01ac697269100ae00d894d00560dbc4cb402b806a00ac4784035929a00dc01a85a70116)))) (q (q (ReplayFast.packedGroup 6 0x1bd437b83fb198a358c6c080f1053a010488f873f0e8a1d2c3da807519f644cc8d981431a9e04640da82d31a1a0bfc04f838719c20d54039832d10f6349203ac02f1ac6010414e86f50dee2e244c6864307e201d468680d182e622aa03ac02f1ac61c5c064872f1a9e0cb403a408b8e76013c37a86f70a9e103c06580d1011632b444f8b8902ea05fc2888c5f195e32c44d184c912f9034637a86f7025e032c0c1818102f61b7c37b8cf519ce33ac0648cef01a20a04300872281a307f406886f50dca1bdc1f8801d00522e8c15584bb0c8e310467e836b077201e41af8c1281a304941df83f102d9032e00d8030819300bc37a8715048e0ce48ec8b76811f1b8436f937711da198a045c6f50dee04ba03bc061005e1bd437b8715165a44841ed845f0065013e0278cb880eb0a4416992d721dd013e0178d57053a013c37a918300cb006ca3e404f805e0e42024c041007e34ca017d565005d010e58f8704805b0d4c016402f80360194045802f071a0894016402f80920194045802f07261bd437b803123062e2404580750e2e1b941a98077271e013c09e8143011e010c1b580c8809f1bd437b8a470062460c09980750e2e33ac6738179134a33ec8208ef50c4a101c6138575009e08f467a8cf90882024203bc3530dea1bdc5238031230604cc38b86df0dc60ce4100820502be30a49fc85931466050c0068ce9031a385a032c02f009201dc071831700ca0e4c42e835280cb012401880750e2e1bd437086df0dca1bdc38a838d1712460c52383ef0266198c0aa90eb25960d1c153402f861e042408280cb00ea1bd40178031115619dc434402f86ae346c6de817d005e019471040cd8cc62e22064c6f518262e7412e8b46801b1bd400640918dea399a047c6f5011e32bc6588cb322662692047c6f5011e33fc6898173226633aa047c6f50dee05f40bb8ce7025e3402017c02f1a0d00b638b86f70e2a050c016407f8dc24f2a03ac0752aca0c2418786df14c501d603f807500362fca03ac07f00922ee438a88f701160d3c03a86df1ad21a8c5cd8917299e0cc468d944712b635c40f58dff054e335c033800100760b7c19783f11a1e341c6b7852d0239022e0248bbc80ff1b7c372807f05ce51c203fc049175a01d4259895b264e190c28886f707e20d5c6de8d231a3635c46b684791bb61c4c1f28d6b1a0e1f840b1874b28f227ec71040778dbe435a03ac049006f1bd45c4402f997205dc68d402d931a0552003c707003600bc5c48007004e131c36f9153062200dc1ca4007803600bc38380070d6e00a400d802d2699001e01386df1db21c2c00d8707004e001c08884c705561a3c1a780c90121001e013870b0036003c38382ab005e011c3848c5700ea1be403b8ca919462fe46408c8d189a263c18d841d2aee001c43c90df0c8e0cca03bc0270dbe4c3c035402f80ee009c01781110ef22aea03bc0771dae009a03bc02700ee216c3bc8ab680ef009c007870918ae1c1c155870b0df201dc3378b2680ef186c00780e90ef2300203ac01b004e01d43bc936880eb1c1c00d82ab18ca19ac5b440278036009a037c0230729017e0118392808f185c30d8ca0804f009c023811100be01fc5e6405f81162c9a023c02700de2c9a013c70705561c2c3848047011e009c63a8bef1702017c61f836b00a201dc64c88970d32186cabb8c8280bf4e3402f4027811e033402380d1011e009c06d8881192a1c248e5802509464e5c1b5807481b7034404787070556009c38587090df21bac44b8c5701b631fc6258c8b09464efc79e40db8d32186c06d80e98636219442f92210cde232206dcbe917d62dd45ef40d1811e011c9c680cd80ee15ea047c047011e01fc635408f808e1c1c15580270e161c2437c86eb011e2fe4640831b09a61e74654861b10ca1b7442f881509ee48341af8897271a0a7c64691ff1899023e03f804680ef1adc03b4047808e2e1c38382ab00d219bc6514069a62e0dcc583894b2699011e034808b16d21c245b9831b004e011c38382ab0c2e1be490b408b8e0e19ac15540698e0e0aac385866b1665011e5ae86df06e6261c55840278e120a02011d3b30046003c1178231004e1c8c39085630291009e011801f008d008e00d80230006009c074872301b61c82013c0230006414c7c480271e9201a4390808b126d01a6a748300804f414c18088f31e1a008c0018069123e012c37b8721004e0d4c036c31f266e30a2034c06912d9008e00d93b320a60824076870917364e8c48e80d70b62023c57a85af2ae6009406880cd01e6008c03640d181a216e2079cbf10be221044078f3926d1023e07693b30e12245c04740ed81da489c023872281db15d482980ed0e1649240d4918724ba30a45af80db115e161c07d8659083e1ebc0a39573029e103a076c0ed01b6011c39040eda0a620ca074c897133201f42ba4047919a1c241c6804681af4e7c39140d181ae526a066c563004d02ee3aa94cf0d464ecc0798afc812717740d39314811702845cd800f0b3a4e043d5871d019901fe0458015001101c605d94b712a9005634980710dde1b9c05d872327861a4c0499529002901c6349809300e254ac55e93b3002901c6068801b250a1a4c31d8093011600bc7a480710e4a1c8c356907f00fd01c69d9869300e24a140178aa701a60f1428d40d380c6) (q (ReplayFast.packedGroup 6 0x4c6bc8d5b1a1203c414e817b0e764bbc7fc8d470e8a0bbc3da880913be3472009c00d005e1c54366803f00260a6c14a8d2d2ad63502009c021006e0fec1fa8039005e00fc682817b1ab20104041873d0ed63ddc0268d412202004c135404d809a00da01fc04101e20a740408745006e00fc026c00d005e1c5436682ef07ea0fec4e684cb229e126425c922e807f1ed4006802f0e2a1b34265914f0d6e01346a2873b13be00fc68a404d8082012600686b7032d00fe0ff87c480730034017914f0d6e36046b1911f01e20a743a287b51afa0b544ef83051a4a0e1c37f4037805e2e340064021801a00bc5c6801da29e14f4102800d0e2e1b7c38a86e30996131c038400d801a007401780370c8600fc0248021196e354c6a095610f2a3ddc39e802f0dea1bdc87a80811a5a00e401e9343028a33c2010c049007e00dc321800d003a00bc37a8715009a4d0c5bb8021047e015cab0805b1a9a0b4caa98faf1eee1ec439e82ff070e016202dc6bf01bd016637b8081007a051471040578092037c00e80568093003402c829d00910166017800d00b500fe006802f007e016402dc04f1a81016601f829d007e0034024c04f196900fe01f82b7003a0924890806100ba00e4006802f01be012407580570d7e353466f82d3010202d43a287b525d901260178d61196e335406c8d5a807f00dc321800d003a00bc37a86e10dbe1bdc38a804901be01346b08cb71a5a350401f82410cc60b3403f8245041a0fac39e86730c5a3ddc5238b731ab609cc02d83f701860f6c6b184390aa244ba026c00d0092037c00e804d00af1afc661404d801a012406f801d009a1afc6a6404d806e003402480df009a00fc3218e3b2aa9013600e86bf1a710126024804d19660a44694404d852e0a2a024c02f196e34b41468d40808700bc38a82c6801b00bc38a800d23da00c6163802f0dea1c541238b76801b007401787170dea1c540218d61001a091c02b80591ab611cc66a803116ed0036006802f008632dc696829b01bd00360178043196e00746b086430d72359c32c8d5d081a1044024802f00ae34b412286f5230611e401786f70e7a1f7c1f2851106a60d5c2ba81251f6a0032024c02f1aae010e321801d0086012435d86bf1b2e19646c3840d009a015e0308db8809b0a7401795610e2a34e401f912d1b1e2d6c166404980860a7406f4043803a330c35f802f0e2e1bd438a80df053232cc1238db900b201842398cab16ee32f4018d1d908820494048401d805e00c4068801d081e010c65b8cc51966036c14c80488087034400e840f006200bc0218d631a5a356c14d862d00931bd437b8b89170e2d8c1f88e1e8087034400e840f0062012437a86f701e20a74040873d1eee010c0268b890c860fc434284bb00362e1c5238b5d077234ccaaa8d46809b010c018801d009203c414e80810e8a215c068840f0dea1bdc01b8643139a0fc406f86bb1a7a360c31688950cf9010e01880d11a7600746c0862d053a1bd402b401d81a200747bd8d9101a20074662802f1ac600c469d803f07ea022c6c4401d87ea0324063873b005e01dc0398043003a01340778d1906da01d46b2401d805e1c5401880e7058e0fd406889ad036a040437a86f70086414403980770192031c39d86e10dbe023c01f809f01161d0c3c680b701d2362c68588bf1a3e412403c84b50cba0072074c48f00c60a1426740b78dee51e2047c3f50dee34d4676808b8dea022c51c404d806200bc37a8d5d1a5a0a6c01f808b2259010e039807700620fd406480c701a21cec01786f50dee10e425d84af08be2b7402681e5011e3574696829b007e199489685111936199c021408f809a0a740478d3519a211fc01d80b705aa34c2047c03f013e1cfc3a58e6d19b628e432186450d6a3392039c077006200bc04784390896117c69b8d5f00e63372047c07700620fd406480c701a21cec01786f50dee039c08089ad16b6016c0da8d851a6e357c1ed803f013e0e6439e87430fbe1e348c78d930922133c07185e5044e07947f58d2080ef00c41fa80c9018e023c6608b5b00ed031e37086df05de197401b408f818e00bc65b803119660a6406883f5011e1cec0738101135a133c0da85e5044e32c42168cba81cf00c403b40c787ea32fc1cf80d1011e00c4659802f196e032421c845f195639b43a68f9d231e4c1c6648643018d036e659862d197903468a783fb0dea1b8436f80d10cba2e22068c3fb01921cec018802f0dca1c5417782cd058e0404066c24f00c6546a064c6f50dc21b7c066409f852e1372047ccbf198a1b8436f86e50dc6122c24784af1982331c2a18c590036144ca204077805e1c541664075805e03c40268d5d0c9e144c44f8cf080e70a5c25f8e6c809b00bc07880e719a901260248cbd009a32ca018c077006100361b9800c809f00bc14a8293196d00c602786f50dc21b7c039808f006200dc33191330192339a018c04f00e6023c20786f50dc21b7c01880751959023e39d802f0dea1b8436f86f7171226349bb8663011e124413f8357272605640714031805e00c46ad829d013e034467a409f8dea1b8436f8075a266198c01b403186a6052c092803102e605dc03a802f0dea1bdc67b8cf119d6447c304873d0aea1f7c28893330117190c5c440758dea1b7c3729133069901ce045804f005e) (ReplayFast.packedGroup 6 0x128c0218079082a1074012803300ce0dc4026944d12f24b4447384d10b62018403a80f9019500ce0118093173600f2014c00b005a00a2007c02d001600a40388043001e009420e802d003601e405d875526921a5c359944500d6217c1138811219a061c03a854f00fa4d7402f402d8066004401a803300221a4c01680bf005e02ec054402d8066004438380710016044403c84a3005a008c39194cf072a035c2d8830f113a023439c809310520212016c00b022201c425185e500660044349804300f61b0443887f9101e01ac0168025158a4ff2016c8e729c201d4016805e8067012c005866f022100b610d80ae80571a4c0158278804f128c038400b8132009c347802d013e1b2c36986ad07c6002c2ce85dd007d002e04f80270d1e1b2c35686d307c654ac005808100fa009c04f868f0d961ab436983e32a56025c09383130d2e3f4c00a8f490065002e04b809f004e1a3c36586ad0da60f8ca95812706261a5c7e980151e92002c019c00700661c8c18c80d306c6010c14f80468017009c34786d31e92025c04f86cb0d5a0f8ca958127013a107c4ae938700220d3ca2891110002002c043805507f20f0c0ab80aa81033d2435688b480671c8ca9487c4804f3d24013952b002a0284a1b803312ba066418c86eb063e0d8c390829f0d2e010c023c0110036011c08980812405028601380a10d8e02f439286eb2a510286050806a815301341b88066804f025c05480e10d5e50d438480270e4a4e042f140a9a76631ca04fc0151205026e2eb80248133004c00440978d1e00bc0358013862227bc009403f800e1c8a009c97504be008c009401b803600fa023c01b008d001600d80048123006c3ce40858036021203ec01b00f9023e00d8b348117006cab44089803628ca041c01b14e9020600d8c5680ff006c6f1407b8036517203cc01b129d01de00d8c0680eb006c5e04073803630ca038c01b175d01b600d8c1a80d3006c626406780362eaa031c01b1739018600d8b9480bf006c5dd405d80362ffa02dc01b1831016600d8c0280af006c4c0405380362d1a027c01b16b9013600d8ac88097006c593404980362d5a022c35300bd010e00d885b156e006c42d9253008a169c01687790085011600d885b141a01140218c9d000e0dbc61884c30dde0c9c6f940458036216c4a591b08087006c01f801b149d00c6018802480831de4117839506120c3c902822f0b4e008416081df008221fc031886680830c3c18485a7045e008416081df008200940c58311003a153c2b9801b007e291c5278e6b14a90106902819b0852099c2c6896e807f2f349a689ff263200fc5cd80390126008c01ec03d072900fe98c803f192601044ff8ca3179a0dcc583801d188a008c2518395061e0c245c3866f05561c1c35187210b621ce434b808d10522b9a020c02d06224c6401f83950046167c9c38041000e25b2020c08900d22f3201fc0bb00320aac0118975194619bc5c3403d913a012c06b403b86de006c610400d801a01b201cc00d24c900de006807a806700344b54031801a49e2017c00d28b500b600689ca8043003438d401d801a261a00cc00d1db1005e003891c801b003438a801700a644841248aaa802f1c5401782cd1ed60032009c01906a50036006802f0e2a1b4c26580130dea1d6444589628027008400680130dc21b7c00e8663229e16c401787170dca1bdc38a86e3002e132c26384bd15da0d8400d8721005a0aac1ba86970d5e1f142cb8809018201141ca8031058a2dbc63c40318dbe004c370801d0cc6006c1558d7b0c923512016d14f001a005c2638aed097a132c36f87210f864fb200bc02d006200bc0068395003a1adc6698dbd06ae019c6b88d571ad2000468d84770522005a016c7170dc600840188597229e003401787150d9e127400e80130dea1bdc0ff8efb0bfe1abc20583c714fe11bc1138931005900c68a7800d005e1c54367849d0042007400986f7013600c435785dd001e038c0728033078e0a042ba8d95198a353c6b18d891afa3384688829105a611e40f88b8a806700bc00687150d9e453c04d849d0062177435780e3001e004c37b810f16b6314a016c02d20a24f02018d14f001a00bc38a86cf093a008437a86e5086e0d845968ba1058d0086010803116b6453c2c78203012e003436f871512aa4fb405493508063453c010858f092a003401787170dea1c541668033165a4d0c21788d5283500860108097229e003401787150da61b3426582ed00c5008600986e10dbe00743318021197e00dc65a4021804200348a7820300861b941af802f0e2e1bd437b86e300c22cb49a187a9199e02cc0d88edc8043019c372800d002600748a7835f04061adc0178031004255842058039009235246a38d4d1a8a352c23c82d5087602c40fa87a31a0500e6009840b001a00748a786b7005e35846ae8d5b1ab2354c6af8d4108f20b6421d80b103ea1e8c6824021a29e080c0068021012e132c3e240378c920042018c03d008200ec67a886f19b100868a78097001a007401787150d9e132c1788062803b1b7c390800d006e132c8a786e505de007404c80cc803b00bc38a8030802700bc009800d0dbe1b9437b87150da641b41fd801d198a32bc65d804d196a0d34027832f1651004e8a7800d0d6e00bc38a8021006e0fec1fa86cd0072))) (q (ReplayFast.packedGroup 4 0x1944062401f8002007a009c0131431008e000806a802b0ee400d400f817e009c0884001803a003c92e803303161c2c000801b0086186400592270e4216c434b857f00d219d4027400f801e0074022400f8002006c007800b011e0dbc33a8048800f04cc06540018d2600845448029000e1c8c00093b3064a0672000c015271a1a4c0008a8900de008c00393b301ae00e444e87a500824f4a000c00f0086005402380010d26035407080cf0076489400840018086011c9c682ad0d26003c00a8001012a02b4053802f244a004401d80dd05524be42ec83e906cd0006023938d055a1a4c017800f008600541ab8000808f4e34007836f00d9000620e82610d2625cc5b591db099e48941418ea9020e00046e4829100c900ee2d8873900761a641b780728077186c5ac803a8083080ca5d8394807b010405c4039800e1c8201ac041001e02e2012c587004900ce0d0802480531684012401f803e00a2016c099012100a600587ae801f003c01c800f003202fc014805f228a0094014805f000e003c00c80bf005a013439185b111c6032a016c01d001d00a648d800f805200d4005811100e2003c05f84a3008600b400d861900f200f4a2288630ffe211c43683b70116000c03a8b75004a00cc8bb80670a9e26c4051403d80160444038800f017e) (q (ReplayFast.packedGroup 3 0xa041b58071001e254401893a70085002600180090006004c001836b0022003401f4011801a017c00580070bca003c03c80710b62026c26a804317ca379441680110ffa00ac00a93fc80270dac03a400d800601fc544800300160dac349918280130d6401640078006001c1ac8008800f001c01a80be800f0dac001c00d0012003401e800d0016016c009800d00ba007c001805900c6015c029802b0036001c052401f8086003402e80b90016016c02884a3011201dc0289573193a00a404193a6802700443378052801b008c0228001863e000492e918700261c3c00f82b900421c8c390816f004a00dc422800d2776) (ReplayFast.packedGroup 1 0x2246c001400180060064000801d0005000605c8005002e00041a94003800601fc00380090a2200342f280030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40878 : (runProg 6 (evenMask 217) (s40878,get4 s40878 0) p40878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h86 h90 h95 h100 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z742 71),(R Z4695 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1855 100),Z5548,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2489,Z6942,Z2489,Z2489⟩⟩,⟨⟨(R Z164 u36 36),Z3858,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z964 u84 84),(R Z4880 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5814 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2735,(R Z7450 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),(R Z4138 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u22 22),(R Z5040 u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2175,Z6178,Z2175,Z2175⟩,(R u57 Z3032 57)⟩,⟨⟨Z561,(R Z4416 u124 124),Z561,Z561⟩,⟨(R Z1577 u63 63),(R (R Z5176 u84 84) u124 124),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6614,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3727,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z783,(R (R (R Z4752 u76 76) u84 84) u90 90),Z783,Z783⟩,⟨Z1893,(R Z5623 u124 124),Z1893,Z1893⟩,⟨(R u121 Z2541 121),Z7064,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z269,(R (R Z3978 u76 76) u84 84),Z269,Z269⟩,⟨Z1034,(R Z4907 u84 84),Z1034,Z1034⟩,⟨Z2038,(R (R Z5858 u117 117) u124 124),Z2038,Z2038⟩,⟨Z2848,(R Z7596 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4182 u84 84) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R (R Z5083 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,Z6326,Z2213,Z2213⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z635,Z4543,Z635,Z635⟩,⟨(R u1 Z1675 1),(R Z5343 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2384 126),Z6733,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R (R Z4792 u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z5738,Z1937,Z1937⟩,⟨(R Z2612 u116 116),(R Z7133 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4027 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u86 Z1118 86),(R Z4946 u90 90),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2070,Z6006,Z2070,Z2070⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7759 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4295 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1387,(R Z5110 u84 84),Z1387,Z1387⟩,⟨Z2235,Z6406,Z2235,Z2235⟩,Z3353⟩,⟨⟨Z663,Z4593,Z663,Z663⟩,⟨(R Z1738 u36 36),(R (R Z5388 u90 90) u124 124),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2425 u63 63),(R Z6808 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z897 86),(R (R Z4857 u76 76) u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1965,Z5774,Z1965,Z1965⟩,⟨(R Z2662 u116 116),Z7278,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4082,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z4985,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z6086,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2951 121)⟩,⟨⟨Z532,(R Z4362 u124 124),Z532,Z532⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5150 u84 84),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2258,Z6514,Z2258,Z2258⟩,Z3412⟩,⟨⟨(R Z703 u94 94),Z4639,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1788 u36 36),Z5464,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2446 127),(R Z6892 u95 95),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R Z4711 u117 117),Z758,Z758⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5564 u124 124),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2498,Z6976,Z2498,Z2498⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3863,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z969,(R (R Z4885 u76 76) u117 117),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z5830 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7506,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4152 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u86 Z1210 86),Z5048,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2185,Z6202,Z2185,Z2185⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z572 u28 28),Z4440,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1614,(R Z5184 u84 84),Z1614,Z1614⟩,⟨Z2330,Z6638,Z2330,Z2330⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z794,(R (R Z4758 u76 76) u84 84),Z794,Z794⟩,⟨Z1899,Z5640,Z1899,Z1899⟩,⟨(R Z2556 u117 117),Z7076,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z288,(R Z3994 u76 76),Z288,Z288⟩,⟨(R u86 Z1051 86),(R Z4914 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2054,(R (R Z5869 u117 117) u124 124),Z2054,Z2054⟩,⟨(R u127 Z2856 127),(R Z7691 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4260 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1305 30),(R Z5092 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2219,Z6350,Z2219,Z2219⟩,Z3317⟩,⟨⟨Z644,Z4563,Z644,Z644⟩,⟨(R u65 Z1695 65),(R (R Z5348 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2391 126),(R Z6738 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),(R Z4804 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5745 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u52 Z2623 52),Z7158,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4038 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z4950 u90 90) u124 124),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u100 Z2074 100),Z6026,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2920⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4304 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1391,(R Z5116 u84 84),Z1391,Z1391⟩,⟨Z2239,Z6422,Z2239,Z2239⟩,Z3372⟩,⟨⟨Z679,Z4602,Z679,Z679⟩,⟨Z1746,(R (R Z5404 u90 90) u117 117),Z1746,Z1746⟩,⟨Z2429,(R Z6842 u28 28),Z2429,Z2429⟩,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3822,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z922,(R Z4862 u76 76),Z922,Z922⟩,⟨Z1971,(R Z5781 u124 124),Z1971,Z1971⟩,⟨(R u52 Z2668 52),(R Z7322 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4099,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5006,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z6106,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z541 u76 76),Z4382,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5155 u84 84) u124 124),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2267 u36 36),(R (R Z6534 u28 28) u95 95),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3420⟩,⟨⟨(R u7 Z710 7),Z4651,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1793 100),(R Z5479 u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2461,Z6896,Z2461,Z2461⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z771,(R (R Z4733 u76 76) u84 84),Z771,Z771⟩,⟨(R (R u100 Z1869 100) u116 116),Z5574,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2505 u128 128),(R Z6996 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,(R Z4891 u76 76),Z976,Z976⟩,⟨(R u71 Z2013 71),Z5840,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2815 126),(R Z7578 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z387,(R Z4161 u84 84),Z387,Z387⟩,⟨(R u86 Z1223 86),(R (R Z5073 u84 84) u90 90),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,(R u121 Z3060 121)⟩,⟨⟨Z621,Z4451,Z621,Z621⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z5190 u84 84) u124 124),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R Z2342 u125 125),Z6658,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z804,(R (R Z4762 u76 76) u84 84),Z804,Z804⟩,⟨(R Z1920 u117 117),(R (R Z5648 u117 117) u124 124),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2592,(R Z7085 u28 28),Z2592,Z2592⟩⟩,⟨⟨(R u86 Z292 86),(R Z4010 u76 76),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1103 86),(R (R Z4919 u84 84) u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2058,Z5970,Z2058,Z2058⟩,⟨(R u127 Z2868 127),(R (R Z7738 u28 28) u95 95),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z453,(R Z4272 u90 90),Z453,Z453⟩,⟨(R Z1364 u28 28),(R Z5099 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2224,(R Z6366 u95 95),Z2224,Z2224⟩,Z3323⟩,⟨⟨Z650,Z4571,Z650,Z650⟩,⟨(R u65 Z1703 65),(R Z5373 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2401,Z6760,Z2401,Z2401⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R (R Z4824 u76 76) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,Z5755,Z1954,Z1954⟩,⟨Z2652,Z7220,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4044 u76 76) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z4966,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z500,Z4314,Z500,Z500⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5121 u84 84),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2243,Z6446,Z2243,Z2243⟩,Z3378⟩,⟨⟨Z685,Z4611,Z685,Z685⟩,⟨(R u100 Z1752 100),(R Z5409 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u127 Z2435 127),Z6884,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3827,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,(R Z4868 u76 76),Z938,Z938⟩,⟨Z1975,Z5796,Z1975,Z1975⟩,⟨(R u52 Z2675 52),(R Z7401 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4115 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1177 u95 95),Z5015,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,(R u121 Z2963 121)⟩,⟨⟨Z547,Z4398,Z547,Z547⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5162 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u100 Z2273 100),(R Z6550 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3427⟩,⟨⟨(R u7 Z719 7),Z4662,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1799 100),Z5496,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6910,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,(R Z4743 u76 76),Z777,Z777⟩,⟨Z1874,(R Z5584 u124 124),Z1874,Z1874⟩,⟨(R u57 Z2512 57),Z7054,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3943,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z983 52),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u71 Z2021 71),(R (R Z5848 u117 117) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2826,(R Z7591 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),(R Z4170 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5079 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2200,Z6306,Z2200,Z2200⟩,(R u126 Z3207 126)⟩,⟨⟨Z628,Z4514,Z628,Z628⟩,⟨Z1659,(R Z5333 u90 90),Z1659,Z1659⟩,⟨(R Z2347 u125 125),Z6713,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3755,Z35,Z35⟩,⟨Z808,(R (R Z4784 u76 76) u90 90),Z808,Z808⟩,⟨Z1924,(R Z5715 u124 124),Z1924,Z1924⟩,⟨(R Z2607 u116 116),(R Z7129 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4020 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u86 Z1109 86),(R Z4942 u90 90),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2064,(R Z5990 u28 28),Z2064,Z2064⟩,⟨(R u52 Z2884 52),(R Z7751 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z462,(R Z4282 u90 90),Z462,Z462⟩,⟨Z1375,(R Z5106 u84 84),Z1375,Z1375⟩,⟨Z2230,Z6382,Z2230,Z2230⟩,Z3337⟩,⟨⟨Z654,(R Z4582 u124 124),Z654,Z654⟩,⟨Z1729,(R Z5379 u90 90),Z1729,Z1729⟩,⟨Z2408,Z6795,Z2408,Z2408⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R Z4850 u76 76),Z859,Z859⟩,⟨Z1959,Z5768,Z1959,Z1959⟩,⟨Z2658,(R Z7256 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),Z4062,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z4981,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z6070,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z515,Z4338,Z515,Z515⟩,⟨Z1447,(R Z5142 u84 84),Z1447,Z1447⟩,⟨Z2249,(R Z6498 u95 95),Z2249,Z2249⟩,Z3385⟩,⟨⟨Z696,Z4627,Z696,Z696⟩,⟨Z1758,(R (R Z5415 u90 90) u124 124),Z1758,Z1758⟩,⟨Z2440,Z6888,Z2440,Z2440⟩,Z3635⟩⟩,⟨⟨⟨Z155,Z3835,Z155,Z155⟩,⟨Z943,(R (R Z4872 u76 76) u117 117),Z943,Z943⟩,⟨(R u7 Z1984 7),Z5804,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2684 52),(R Z7445 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4130 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1191,(R Z5027 u124 124),Z1191,Z1191⟩,⟨(R Z2160 u58 58),Z6150,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3018⟩,⟨⟨Z553,Z4411,Z553,Z553⟩,⟨Z1556,(R (R Z5170 u84 84) u124 124),Z1556,Z1556⟩,⟨Z2310,(R Z6570 u95 95),Z2310,Z2310⟩,Z3437⟩,⟨⟨(R u7 Z725 7),Z4675,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1848 100),(R Z5506 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2482,Z6932,Z2482,Z2482⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4699,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1857 100),(R Z5549 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2491,Z6951,Z2491,Z2491⟩⟩,⟨⟨(R Z165 u36 36),Z3859,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z966 u84 84),(R (R Z4881 u76 76) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5821 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7490,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4140 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1206 u22 22),Z5042,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2177,Z6182,Z2177,Z2177⟩,(R u57 Z3033 57)⟩,⟨⟨Z564,Z4431,Z564,Z564⟩,⟨(R Z1578 u63 63),(R Z5178 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2321 u61 61),Z6626,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z784,(R (R Z4754 u76 76) u84 84),Z784,Z784⟩,⟨Z1894,(R Z5630 u124 124),Z1894,Z1894⟩,⟨(R u121 Z2542 121),Z7068,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z3986 u76 76) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1044 u22 22),(R Z4908 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2044,(R Z5860 u124 124),Z2044,Z2044⟩,⟨(R Z2849 u63 63),(R Z7648 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4184 u84 84) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2214,Z6330,Z2214,Z2214⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z637,(R Z4546 u124 124),Z637,Z637⟩,⟨(R u65 Z1689 65),(R Z5344 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2386 126),Z6734,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R (R Z4793 u76 76) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5740,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2613,(R Z7134 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),(R Z4030 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u86 Z1121 86),(R Z4947 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2071,Z6010,Z2071,Z2071⟩,⟨Z2907,(R Z7765 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4300 u90 90) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1388 u95 95),(R (R Z5111 u84 84) u117 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2236,(R Z6410 u28 28),Z2236,Z2236⟩,Z3355⟩,⟨⟨(R u30 Z664 30),Z4594,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1740 100),(R (R Z5395 u90 90) u124 124),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2426 u63 63),Z6817,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3574⟩⟩,⟨⟨⟨Z87,Z3808,Z87,Z87⟩,⟨(R u86 Z909 86),(R Z4859 u76 76),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1966,Z5776,Z1966,Z1966⟩,⟨(R Z2663 u116 116),Z7293,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4084,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R Z4987 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6090,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2952 121)⟩,⟨⟨Z535,Z4370,Z535,Z535⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5151 u84 84),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2261,Z6518,Z2261,Z2261⟩,Z3413⟩,⟨⟨(R Z704 u94 94),(R Z4642 u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1789 u36 36),(R Z5471 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2449,Z6893,Z2449,Z2449⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z765,(R (R Z4715 u117 117) u124 124),Z765,Z765⟩,⟨(R u100 Z1866 100),Z5569,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2501 u128 128),Z6987,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z194,Z3864,Z194,Z194⟩,⟨Z971,(R Z4886 u76 76),Z971,Z971⟩,⟨(R u71 Z2007 71),(R (R Z5833 u117 117) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2809 126),(R Z7512 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4154 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u86 Z1212 86),(R Z5049 u124 124),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2186,Z6206,Z2186,Z2186⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z599,Z4447,Z599,Z599⟩,⟨(R u30 Z1620 30),(R (R Z5185 u84 84) u124 124),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2332,Z6642,Z2332,Z2332⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z798,(R (R Z4759 u76 76) u84 84),Z798,Z798⟩,⟨Z1902,(R Z5641 u124 124),Z1902,Z1902⟩,⟨Z2560,Z7078,Z2560,Z2560⟩⟩,⟨⟨(R u86 Z289 86),(R Z3997 u76 76),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1054 86),(R Z4915 u84 84),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R Z2055 u36 36),Z5954,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2858,(R Z7693 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z436,(R Z4262 u90 90),Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5095 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2220,Z6354,Z2220,Z2220⟩,Z3318⟩,⟨⟨Z646,Z4566,Z646,Z646⟩,⟨(R u65 Z1698 65),(R (R Z5350 u90 90) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2393 126),Z6744,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R (R Z4811 u76 76) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,(R (R Z5748 u117 117) u124 124),Z1951,Z1951⟩,⟨Z2629,(R Z7192 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),(R Z4039 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4956,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u100 Z2075 100),Z6030,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨Z493,(R (R Z4306 u90 90) u124 124),Z493,Z493⟩,⟨(R Z1392 u95 95),(R Z5118 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2240,Z6426,Z2240,Z2240⟩,Z3373⟩,⟨⟨Z680,Z4603,Z680,Z680⟩,⟨(R u100 Z1749 100),(R Z5405 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u127 Z2430 127),(R Z6844 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,(R Z4863 u76 76),Z924,Z924⟩,⟨Z1972,(R Z5786 u124 124),Z1972,Z1972⟩,⟨(R u52 Z2670 52),Z7337,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4103,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5010 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z6110,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z543 u76 76),Z4386,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5158 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2268 u36 36),(R Z6538 u28 28),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3422⟩,⟨⟨(R u7 Z713 7),Z4654,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1794 100),(R Z5486 u124 124),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2463,Z6897,Z2463,Z2463⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z773,(R (R Z4735 u76 76) u90 90),Z773,Z773⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5575 u124 124),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2506 u128 128),Z7039,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z977 52),(R (R Z4892 u76 76) u124 124),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u71 Z2016 71),(R Z5841 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u86 Z2816 86) 126),(R (R Z7588 u28 28) u95 95),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4162 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u86 Z1224 86),(R (R Z5075 u84 84) u90 90),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2194,Z6294,Z2194,Z2194⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z623,(R Z4455 u117 117),Z623,Z623⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5317 u90 90),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R Z2344 u125 125),Z6670,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z805 u76 76),(R (R Z4763 u76 76) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1921 u117 117),(R Z5650 u124 124),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2593,Z7096,Z2593,Z2593⟩⟩,⟨⟨(R u86 Z293 86),(R Z4012 u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u86 Z1105 86),(R Z4937 u90 90),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2059,Z5974,Z2059,Z2059⟩,⟨(R u127 Z2869 127),(R Z7742 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z456,(R Z4274 u90 90),Z456,Z456⟩,⟨(R Z1365 u28 28),(R (R Z5100 u84 84) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2225,Z6370,Z2225,Z2225⟩,Z3326⟩,⟨⟨Z651,(R Z4575 u117 117),Z651,Z651⟩,⟨(R u65 Z1704 65),(R Z5374 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2402,(R Z6783 u28 28),Z2402,Z2402⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R Z4829 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1955,Z5758,Z1955,Z1955⟩,⟨Z2655,(R Z7250 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),(R Z4050 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z4971,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6050,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z503,Z4326,Z503,Z503⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5122 u84 84),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2245,Z6450,Z2245,Z2245⟩,Z3380⟩,⟨⟨Z689,(R Z4614 u124 124),Z689,Z689⟩,⟨(R u100 Z1753 100),(R (R Z5410 u90 90) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u127 Z2437 127),Z6885,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R Z4869 u76 76),Z940,Z940⟩,⟨Z1976,Z5799,Z1976,Z1976⟩,⟨(R u52 Z2677 52),(R Z7413 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4126 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5018,Z1182,Z1182⟩,⟨Z2151,(R Z6130 u28 28),Z2151,Z2151⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z548,Z4402,Z548,Z548⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5163 u84 84) u124 124),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u100 Z2279 100),(R Z6554 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3428⟩,⟨⟨(R u7 Z720 7),(R Z4665 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,Z5500,Z1817,Z1817⟩,⟨(R (R Z2478 u46 46) u64 64),Z6918,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z779,(R Z4744 u76 76),Z779,Z779⟩,⟨Z1876,(R Z5606 u124 124),Z1876,Z1876⟩,⟨(R u57 Z2518 57),Z7055,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3955,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z986 52),(R (R Z4901 u76 76) u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u71 Z2022 71),(R Z5850 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2828,(R Z7592 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),(R Z4177 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R Z5080 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z6310 u28 28),Z2204,Z2204⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z629,Z4518,Z629,Z629⟩,⟨(R u1 Z1663 1),(R Z5337 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2377 126),Z6723,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z809 u76 76),(R (R Z4786 u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1925,(R Z5723 u124 124),Z1925,Z1925⟩,⟨(R Z2608 u116 116),(R Z7130 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4021 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u86 Z1112 86),(R Z4943 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u100 Z2067 100),(R Z5994 u95 95),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u52 Z2885 52),(R Z7753 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z473,(R Z4284 u90 90),Z473,Z473⟩,⟨Z1376,(R Z5107 u84 84),Z1376,Z1376⟩,⟨Z2232,Z6386,Z2232,Z2232⟩,Z3339⟩,⟨⟨(R u30 Z655 30),(R Z4583 u124 124),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1734 u36 36),(R (R Z5380 u90 90) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2412,(R Z6796 u28 28),Z2412,Z2412⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,(R Z4852 u76 76),Z864,Z864⟩,⟨Z1960,Z5769,Z1960,Z1960⟩,⟨Z2659,(R Z7258 u95 95),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),Z4066,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z4982,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),Z6074,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z518,Z4350,Z518,Z518⟩,⟨Z1461,(R Z5143 u84 84),Z1461,Z1461⟩,⟨Z2252,Z6502,Z2252,Z2252⟩,Z3386⟩,⟨⟨(R Z699 u94 94),Z4630,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1763,(R Z5429 u124 124),Z1763,Z1763⟩,⟨(R u127 Z2441 127),Z6889,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3637⟩⟩,⟨⟨⟨Z158,Z3837,Z158,Z158⟩,⟨Z954,(R Z4873 u76 76),Z954,Z954⟩,⟨(R u7 Z1986 7),(R Z5805 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 (R Z2689 u36 36) 52),(R Z7446 u28 28),(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4131 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1200,(R Z5034 u124 124),Z1200,Z1200⟩,⟨(R (R Z2161 u46 46) u58 58),Z6154,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨Z555,Z4412,Z555,Z555⟩,⟨Z1558,(R Z5172 u84 84),Z1558,Z1558⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6574 u95 95),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3439⟩,⟨⟨(R u71 Z733 71),(R Z4679 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1849 100),Z5514,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2484,(R Z6936 u28 28),Z2484,Z2484⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R Z4703 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1859 100),Z5551,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2493,Z6953,Z2493,Z2493⟩⟩,⟨⟨(R Z166 u36 36),Z3860,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z967 u84 84),(R Z4883 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z5825,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7491 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4147 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1207,Z5044,Z1207,Z1207⟩,⟨Z2180,Z6190,Z2180,Z2180⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z569 u28 28),Z4434,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1579 u63 63),(R Z5180 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2323,Z6630,Z2323,Z2323⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z787,(R (R Z4755 u76 76) u84 84),Z787,Z787⟩,⟨Z1897,(R Z5636 u124 124),Z1897,Z1897⟩,⟨(R u121 Z2547 121),Z7069,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z3988 u76 76) u90 90),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1046 u22 22),(R Z4911 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2052 u36 36),(R (R Z5864 u117 117) u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2850 u63 63),(R Z7649 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4254 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z5085 u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z6334,Z2216,Z2216⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z638,Z4554,Z638,Z638⟩,⟨(R u65 Z1692 65),(R Z5345 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2388 126),Z6735,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5741 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u52 Z2619 52),Z7146,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4034 u76 76) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z4948 u90 90) u117 117),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2072,Z6014,Z2072,Z2072⟩,Z2908⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4302 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1389 u95 95),(R Z5112 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2237,(R Z6414 u95 95),Z2237,Z2237⟩,Z3357⟩,⟨⟨(R u30 Z666 30),Z4595,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1741 100),(R (R Z5401 u90 90) u124 124),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2427 u63 63),(R Z6829 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4860 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1968,(R Z5777 u124 124),Z1968,Z1968⟩,⟨(R Z2664 u116 116),Z7301,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z4989 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z6098,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2953 121)⟩,⟨⟨Z538,Z4372,Z538,Z538⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5152 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2264 u36 36),Z6522,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3415⟩,⟨⟨Z705,(R Z4643 u124 124),Z705,Z705⟩,⟨(R Z1790 u36 36),Z5476,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2454,Z6894,Z2454,Z2454⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z769,(R (R Z4716 u117 117) u124 124),Z769,Z769⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5570 u124 124),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2503 u128 128),(R Z6993 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,(R (R Z4887 u76 76) u124 124),Z973,Z973⟩,⟨(R u71 Z2010 71),(R Z5835 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2812 126),(R Z7527 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4158 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1217,(R (R Z5052 u117 117) u124 124),Z1217,Z1217⟩,⟨Z2187,Z6218,Z2187,Z2187⟩,(R u121 Z3058 121)⟩,⟨⟨Z609,Z4448,Z609,Z609⟩,⟨Z1649,(R (R Z5187 u84 84) u117 117),Z1649,Z1649⟩,⟨Z2334,Z6650,Z2334,Z2334⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z799,(R (R Z4760 u76 76) u84 84),Z799,Z799⟩,⟨Z1908,Z5644,Z1908,Z1908⟩,⟨(R u52 Z2576 52),Z7082,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3998 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1060,(R Z4916 u84 84),Z1060,Z1060⟩,⟨(R Z2056 u36 36),Z5958,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u127 Z2859 127),(R (R Z7734 u28 28) u95 95),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z440,(R Z4264 u90 90),Z440,Z440⟩,⟨Z1341,(R Z5096 u84 84),Z1341,Z1341⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,Z3319⟩,⟨⟨Z647,Z4568,Z647,Z647⟩,⟨(R u65 Z1700 65),(R Z5367 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2394 126),(R Z6754 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),(R Z4819 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1952,(R Z5750 u124 124),Z1952,Z1952⟩,⟨Z2632,Z7198,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4042 u76 76) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u86 Z1128 86) u94 94),Z4963,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2076,Z6038,Z2076,Z2076⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z496,(R (R Z4307 u90 90) u124 124),Z496,Z496⟩,⟨(R Z1393 u95 95),(R Z5119 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2241,Z6430,Z2241,Z2241⟩,Z3375⟩,⟨⟨Z682,(R Z4606 u117 117),Z682,Z682⟩,⟨(R u100 Z1750 100),(R (R Z5406 u90 90) u124 124),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2431,(R Z6845 u28 28),Z2431,Z2431⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,(R Z4865 u76 76),Z926,Z926⟩,⟨Z1973,Z5793,Z1973,Z1973⟩,⟨(R u52 Z2671 52),Z7338,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4107 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5013,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6114,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z544 u76 76),Z4390,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5159 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2269,(R Z6542 u28 28),Z2269,Z2269⟩,Z3424⟩,⟨⟨(R u7 Z714 7),Z4655,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1796 100),Z5489,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2472,Z6898,Z2472,Z2472⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,(R Z4736 u76 76),Z774,Z774⟩,⟨Z1871,(R Z5579 u124 124),Z1871,Z1871⟩,⟨Z2507,(R Z7043 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z980 52),(R Z4895 u76 76),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u71 Z2018 71),Z5844,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u86 Z2818 86) 126),(R Z7589 u28 28),(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4163 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,(R (R Z5077 u84 84) u90 90),Z1228,Z1228⟩,⟨Z2196,Z6298,Z2196,Z2196⟩,(R u126 Z3204 126)⟩,⟨⟨Z625,(R Z4462 u124 124),Z625,Z625⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5325 u90 90) u124 124),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2345 u125 125),Z6674,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z806 u76 76),(R (R Z4765 u76 76) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1922 u117 117),Z5710,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2596,(R Z7097 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z295,(R Z4014 u76 76),Z295,Z295⟩,⟨(R u86 Z1106 86),(R Z4938 u90 90),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨(R u100 Z2061 100),Z5978,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2874 u117 117),(R Z7743 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z459,(R Z4276 u90 90),Z459,Z459⟩,⟨Z1369,(R Z5104 u84 84),Z1369,Z1369⟩,⟨Z2226,Z6374,Z2226,Z2226⟩,Z3327⟩,⟨⟨Z652,Z4578,Z652,Z652⟩,⟨Z1706,(R Z5375 u90 90),Z1706,Z1706⟩,⟨Z2405,Z6789,Z2405,Z2405⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R Z4832 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1956,(R Z5759 u124 124),Z1956,Z1956⟩,⟨Z2656,(R Z7253 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),(R Z4058 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z4976,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6058,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2940 57)⟩,⟨⟨Z509,Z4330,Z509,Z509⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5124 u84 84),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2246,(R Z6454 u28 28),Z2246,Z2246⟩,Z3382⟩,⟨⟨Z691,(R Z4615 u124 124),Z691,Z691⟩,⟨(R u100 Z1754 100),(R (R Z5412 u90 90) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2438,Z6886,Z2438,Z2438⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3831,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z941,(R Z4870 u76 76),Z941,Z941⟩,⟨Z1977,(R Z5800 u124 124),Z1977,Z1977⟩,⟨(R u52 Z2679 52),Z7418,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4127 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1187,(R Z5019 u124 124),Z1187,Z1187⟩,⟨(R (R Z2157 u46 46) u58 58),Z6138,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z550,Z4403,Z550,Z550⟩,⟨Z1554,(R Z5166 u84 84),Z1554,Z1554⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6558 u28 28),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3430⟩,⟨⟨(R u7 Z722 7),(R Z4666 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1845 100),(R Z5501 u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6926,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z780,(R Z4745 u76 76),Z780,Z780⟩,⟨Z1879,Z5614,Z1879,Z1879⟩,⟨(R u57 Z2522 57),(R Z7058 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z247,(R Z3974 u76 76),Z247,Z247⟩,⟨(R u52 Z989 52),(R (R Z4905 u84 84) u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u71 Z2023 71),Z5854,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2832,(R Z7593 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z421 65),(R Z4178 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6318,Z2207,Z2207⟩,(R u127 Z3254 127)⟩,⟨⟨Z631,Z4531,Z631,Z631⟩,⟨(R u1 Z1666 1),(R (R Z5338 u90 90) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2380 126),Z6726,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z810 u76 76),(R (R Z4790 u76 76) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1928,(R Z5730 u124 124),Z1928,Z1928⟩,⟨(R Z2610 u116 116),(R Z7131 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4024 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u86 Z1114 86),(R Z4944 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u100 Z2068 100),Z5998,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2888,(R Z7754 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z484,(R Z4292 u90 90),Z484,Z484⟩,⟨Z1377,(R Z5108 u84 84),Z1377,Z1377⟩,⟨Z2233,Z6398,Z2233,Z2233⟩,Z3351⟩,⟨⟨Z657,(R Z4584 u124 124),Z657,Z657⟩,⟨(R Z1735 u36 36),(R Z5383 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2422 u63 63),Z6805,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z879,(R Z4853 u76 76),Z879,Z879⟩,⟨Z1962,Z5771,Z1962,Z1962⟩,⟨(R Z2660 u116 116),Z7265,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4070,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z4983,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),Z6078,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z519,(R Z4354 u117 117),Z519,Z519⟩,⟨Z1490,(R (R Z5146 u84 84) u124 124),Z1490,Z1490⟩,⟨Z2254,Z6506,Z2254,Z2254⟩,Z3388⟩,⟨⟨(R Z701 u94 94),Z4631,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1765,(R Z5441 u124 124),Z1765,Z1765⟩,⟨(R u127 Z2443 127),Z6890,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3641⟩⟩,⟨⟨⟨Z162,Z3840,Z162,Z162⟩,⟨Z958,(R (R Z4874 u76 76) u124 124),Z958,Z958⟩,⟨(R u7 Z1987 7),(R Z5809 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 (R Z2690 u36 36) 52),(R Z7447 u28 28),(R u52 (R Z2690 u36 36) 52),(R u52 (R Z2690 u36 36) 52)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4134 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1201,Z5036,Z1201,Z1201⟩,⟨(R (R Z2162 u46 46) u58 58),Z6166,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨Z557,(R Z4414 u124 124),Z557,Z557⟩,⟨Z1564,(R Z5173 u84 84),Z1564,Z1564⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6586 u95 95),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3441⟩,⟨⟨(R u71 Z736 71),Z4683,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1851 100),(R Z5519 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2485,Z6938,Z2485,Z2485⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z754 u95 95),(R Z4704 u124 124),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u100 Z1862 100),(R Z5557 u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2495,(R Z6961 u28 28),Z2495,Z2495⟩⟩,⟨⟨(R u100 Z180 100),Z3861,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z968 u84 84),(R Z4884 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),(R Z5826 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7500,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4150 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1208 u22 22),(R Z5045 u124 124),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2183,(R Z6194 u28 28),Z2183,Z2183⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z570 u28 28),Z4438,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1606,(R (R Z5181 u84 84) u124 124),Z1606,Z1606⟩,⟨Z2325,Z6634,Z2325,Z2325⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z788,(R (R Z4757 u76 76) u84 84),Z788,Z788⟩,⟨Z1898,Z5638,Z1898,Z1898⟩,⟨(R u121 Z2548 121),(R Z7072 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u86 Z287 86),(R Z3990 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1049,(R Z4912 u84 84),Z1049,Z1049⟩,⟨(R Z2053 u36 36),(R Z5866 u124 124),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2851 u63 63),Z7672,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4258 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z6346,Z2217,Z2217⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z641,Z4562,Z641,Z641⟩,⟨(R u65 Z1694 65),(R Z5346 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2390 126),Z6737,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R Z4803 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5744,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u52 Z2620 52),Z7147,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4035 u76 76) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z4949 u90 90),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u100 Z2073 100),Z6018,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2914⟩,⟨⟨(R Z491 u90 90),(R Z4303 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1390 u95 95),(R (R Z5113 u84 84) u124 124),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2238,Z6418,Z2238,Z2238⟩,Z3359⟩,⟨⟨(R u30 Z669 30),Z4598,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1743,(R Z5403 u90 90),Z1743,Z1743⟩,⟨Z2428,(R Z6841 u28 28),Z2428,Z2428⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3821,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,(R Z4861 u76 76),Z919,Z919⟩,⟨Z1969,Z5780,Z1969,Z1969⟩,⟨(R u52 Z2667 52),Z7303,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4095,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5005,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z6102,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z540 u76 76),Z4380,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5154 u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2266 u36 36),Z6530,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3417⟩,⟨⟨(R u7 Z707 7),(R Z4644 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,Z5478,Z1791,Z1791⟩,⟨Z2459,Z6895,Z2459,Z2459⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z770,(R Z4723 u124 124),Z770,Z770⟩,⟨(R (R u100 Z1868 100) u116 116),Z5572,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2504 u128 128),(R Z6995 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z974 52),(R Z4889 u76 76),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u71 Z2012 71),Z5838,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u86 Z2813 86) 126),(R Z7568 u28 28),(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨Z386,(R Z4159 u84 84),Z386,Z386⟩,⟨(R u86 Z1222 86),(R Z5054 u124 124),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2188,(R Z6254 u28 28),Z2188,Z2188⟩,(R u121 Z3059 121)⟩,⟨⟨Z620,Z4450,Z620,Z620⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R (R Z5188 u84 84) u117 117) u124 124),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2336,Z6654,Z2336,Z2336⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z800,(R (R Z4761 u76 76) u84 84),Z800,Z800⟩,⟨Z1919,(R Z5645 u124 124),Z1919,Z1919⟩,⟨(R (R Z2585 u54 54) u58 58),Z7084,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z291,(R Z4006 u76 76),Z291,Z291⟩,⟨(R Z1075 u117 117),(R Z4918 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u100 Z2057 100),Z5962,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u127 Z2860 127),(R (R Z7737 u28 28) u95 95),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z452,(R Z4270 u90 90),Z452,Z452⟩,⟨Z1358,(R Z5097 u84 84),Z1358,Z1358⟩,⟨Z2223,(R Z6362 u28 28),Z2223,Z2223⟩,Z3322⟩,⟨⟨Z649,Z4570,Z649,Z649⟩,⟨(R u65 Z1701 65),(R (R Z5371 u90 90) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2396,Z6757,Z2396,Z2396⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R Z4821 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1953,Z5754,Z1953,Z1953⟩,⟨Z2651,(R Z7217 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4043 u76 76) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z4964 u124 124),Z1129,Z1129⟩,⟨Z2080,Z6042,Z2080,Z2080⟩,(R Z2928 u128 128)⟩,⟨⟨Z499,(R (R Z4308 u90 90) u124 124),Z499,Z499⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5120 u84 84),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,Z3376⟩,⟨⟨Z683,(R Z4607 u117 117),Z683,Z683⟩,⟨(R u100 Z1751 100),(R (R Z5408 u90 90) u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u127 Z2433 127),Z6869,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R (R Z4866 u76 76) u124 124),Z935,Z935⟩,⟨Z1974,(R Z5794 u124 124),Z1974,Z1974⟩,⟨(R u52 Z2673 52),(R Z7359 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4111,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5014,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6118,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z545,Z4395,Z545,Z545⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5160 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u100 Z2270 100),(R Z6546 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3425⟩,⟨⟨(R u7 Z716 7),(R Z4659 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1797 100),(R Z5492 u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6900,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z776,(R Z4741 u76 76),Z776,Z776⟩,⟨Z1873,(R (R Z5582 u117 117) u124 124),Z1873,Z1873⟩,⟨(R u57 Z2509 57),Z7049,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3935,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,(R (R Z4896 u76 76) u124 124),Z982,Z982⟩,⟨(R u71 Z2019 71),(R Z5845 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,(R Z7590 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),(R Z4166 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1233 u84 84),(R (R Z5078 u84 84) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2198,Z6302,Z2198,Z2198⟩,(R u126 Z3205 126)⟩,⟨⟨Z626,(R Z4463 u124 124),Z626,Z626⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5327 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2346 u125 125),Z6686,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z807 u76 76),(R (R (R Z4766 u76 76) u84 84) u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1923 u117 117),Z5711,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2605,(R Z7118 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z304 7),(R Z4018 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u86 Z1108 86),(R Z4939 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u100 Z2062 100),Z5986,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2878,(R Z7750 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z461,(R Z4278 u90 90),Z461,Z461⟩,⟨Z1370,(R Z5105 u84 84),Z1370,Z1370⟩,⟨Z2228,Z6378,Z2228,Z2228⟩,Z3328⟩,⟨⟨Z653,Z4579,Z653,Z653⟩,⟨Z1712,(R Z5376 u90 90),Z1712,Z1712⟩,⟨Z2406,Z6793,Z2406,Z2406⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R Z4836 u76 76) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z5766 u124 124),Z1957,Z1957⟩,⟨Z2657,(R Z7254 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),(R Z4060 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z4977 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),(R Z6062 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z514,Z4334,Z514,Z514⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5125 u84 84) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2248,(R Z6494 u28 28),Z2248,Z2248⟩,Z3384⟩,⟨⟨Z693,Z4623,Z693,Z693⟩,⟨Z1756,(R (R (R Z5413 u90 90) u117 117) u124 124),Z1756,Z1756⟩,⟨(R u127 Z2439 127),Z6887,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨Z942,(R Z4871 u76 76),Z942,Z942⟩,⟨(R u7 Z1981 7),Z5802,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2681 52),(R Z7434 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4128 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1189,Z5026,Z1189,Z1189⟩,⟨(R (R Z2159 u46 46) u58 58),Z6142,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z551,(R Z4407 u117 117),Z551,Z551⟩,⟨Z1555,(R Z5169 u84 84),Z1555,Z1555⟩,⟨Z2295,(R Z6566 u28 28),Z2295,Z2295⟩,Z3434⟩,⟨⟨(R u7 Z723 7),(R Z4667 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1846 100),(R (R Z5504 u117 117) u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2481,Z6928,Z2481,Z2481⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z782,(R (R Z4749 u76 76) u124 124),Z782,Z782⟩,⟨Z1885,Z5617,Z1885,Z1885⟩,⟨(R u121 Z2535 121),Z7062,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3976 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1023,(R Z4906 u84 84),Z1023,Z1023⟩,⟨Z2030,(R Z5855 u124 124),Z2030,Z2030⟩,⟨Z2838,(R Z7594 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z422 65),(R Z4179 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R (R Z5082 u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z6322,Z2212,Z2212⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z632,Z4535,Z632,Z632⟩,⟨(R u1 Z1672 1),(R Z5342 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2382 126),Z6732,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R (R Z4791 u76 76) u90 90),Z811,Z811⟩,⟨Z1931,(R Z5736 u124 124),Z1931,Z1931⟩,⟨Z2611,(R Z7132 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z314 7),(R Z4026 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u86 Z1115 86),(R Z4945 u90 90),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u100 Z2069 100),Z6002,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u52 Z2897 52),(R Z7755 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4294 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1381,(R Z5109 u84 84),Z1381,Z1381⟩,⟨Z2234,Z6402,Z2234,Z2234⟩,Z3352⟩,⟨⟨(R u30 Z660 30),Z4590,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1736 u36 36),(R Z5387 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2423,Z6807,Z2423,Z2423⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z887 u22 22),(R Z4854 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1963,(R Z5772 u124 124),Z1963,Z1963⟩,⟨(R Z2661 u116 116),Z7273,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4072,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),Z4984,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z6082,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2949 121)⟩,⟨⟨Z531,Z4358,Z531,Z531⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5148 u84 84),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2255,Z6510,Z2255,Z2255⟩,Z3390⟩,⟨⟨(R Z702 u94 94),(R Z4635 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1787 u36 36),(R Z5462 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2444 127),(R Z6891 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3642⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3854,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z961,(R Z4876 u76 76),Z961,Z961⟩,⟨(R u7 Z1990 7),(R (R Z5812 u117 117) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 (R Z2691 u36 36) 52),(R Z7449 u28 28),(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4136 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u22 22),Z5039,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2166,Z6174,Z2166,Z2166⟩,(R u57 Z3022 57)⟩,⟨⟨Z559,(R Z4415 u124 124),Z559,Z559⟩,⟨Z1574,(R Z5175 u84 84),Z1574,Z1574⟩,⟨(R (R Z2319 u46 46) u61 61),Z6610,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3443⟩,⟨⟨(R u71 Z740 71),(R Z4688 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1853 100),(R Z5540 u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2487,Z6940,Z2487,Z2487⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40878 ok40878)
