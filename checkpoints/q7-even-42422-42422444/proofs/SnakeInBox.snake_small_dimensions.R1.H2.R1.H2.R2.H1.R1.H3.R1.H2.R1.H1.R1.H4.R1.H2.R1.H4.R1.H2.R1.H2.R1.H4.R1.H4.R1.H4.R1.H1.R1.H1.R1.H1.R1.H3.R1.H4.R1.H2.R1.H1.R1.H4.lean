import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s27439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328607284) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 1035945568885194804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1477229061188665412) (lf 8190984947447971807240) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 2023651)) (node (node (lf 1138699) (lf 125353386082376) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1008926169741606970) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 8191327221019652587528) (lf 119311441748167) (lf 119311441748167)) (lf 3482023)) (node (node (lf 10403111059) (lf 1116978477548503068) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 9372063002007264231514) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 891813891221798932) (lf 14832803997) (lf 14832803997)) (lf 3244351)) (node (node (lf 120407060603027) (lf 954857684640268332) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019871287656622) (lf 134702523744288) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15504007367) (lf 7453376406470775062560) (lf 15504007367) (lf 15504007367)) (lf 3424627))) (node (node (node (lf 1597573) (lf 125351036878859) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1080990361923141684) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 7305586267904576503816) (lf 5302214727) (lf 5302214727)) (lf 8523800663)) (node (node (lf 95118293049477) (lf 1080981567373705302) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 9150539929242110165056) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 8781316788803793485836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211535)) (node (node (lf 14295408773) (lf 1144008871808172072) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 1103490769484300296) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862815) (lf 7305604289999667413014) (lf 140202833862815) (lf 140202833862815)) (lf 3162443)) (node (node (lf 121506840682637) (lf 864791188308672564) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 134702523793446) (lf 1597507) (lf 1597507)) (node (lf 136355549855972) (lf 7969786164642314584102) (lf 136355549855972) (lf 136355549855972)) (lf 3441023))) (node (node (node (lf 1409392645) (lf 1116992772206690358) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 9150539923744552026166) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698586323) (lf 7305649318299359805448) (lf 14698586323) (lf 14698586323)) (lf 206716307161176)) (node (node (lf 1433745) (lf 774704901707366428) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1008923970718318664) (lf 12819226795) (lf 12819226795)) (node (lf 14564384981) (lf 828753600296828940) (lf 14564384981) (lf 14564384981)) (lf 3162395)) (node (node (lf 10134659209) (lf 116553870278696) (lf 10134659209) (lf 10134659209)) (node (lf 16711688377) (lf 1103500665357533196) (lf 16711688377) (lf 16711688377)) (node (lf 15101321433) (lf 999900282413105174) (lf 15101321433) (lf 15101321433)) (lf 3342681)) (node (node (lf 6375596055) (lf 131948912001076) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 134703463465030) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574823) (lf 8781650069469870669862) (lf 69826572574823) (lf 69826572574823)) (lf 954848891969896476))) (node (node (node (lf 1105927) (lf 136347495383051) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 119852807815226) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1531272257522401300) (lf 7453277314084833198088) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 140204310257855)) (node (node (lf 11879456909) (lf 819740897981153308) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 9150593983432754987092) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510733373595) (lf 7231817312605183361044) (lf 121510733373595) (lf 121510733373595)) (lf 3162411)) (node (node (lf 14563942537) (lf 94562832252972) (lf 14563942537) (lf 14563942537)) (node (lf 35738356244535) (lf 134702523662358) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859747) (lf 6493992592248802672672) (lf 1859747) (lf 1859747)) (lf 3506533)) (node (node (lf 10625612834976808796176) (lf 125351037042740) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630151028807) (lf 1103500669518282826) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974385) (lf 999906881764573252) (lf 1974385) (lf 1974385)) (lf 117656804573224)))) (node (node (node (node (lf 155655) (lf 9328721972) (lf 155655) (lf 155655)) (node (lf 3422855203) (lf 1008926169741606964) (lf 3422855203) (lf 3422855203)) (node (lf 1486237360290619402) (lf 5903624711100845686792) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1859763)) (node (node (lf 614411) (lf 963886874261880843) (lf 614411) (lf 614411)) (node (lf 3288703013) (lf 1026943867054456890) (lf 3288703013) (lf 3288703013)) (node (lf 119311441649815) (lf 5903624713299868942348) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 14161240211) (lf 8855392004271011168284) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 9372063005305799114848) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 7305793440084505690132) (lf 69825498701915) (lf 69825498701915)) (lf 3195205)) (node (node (lf 981871590588432522) (lf 1144008871808401452) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019320927797406) (lf 1103503965234642976) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16040911015) (lf 6494019616045590200356) (lf 16040911015) (lf 16040911015)) (lf 3408249))) (node (node (node (lf 1204363) (lf 136347495333899) (lf 1204363) (lf 1204363)) (node (lf 29139809902627) (lf 1144046255204073524) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731143) (lf 5903651732698609958920) (lf 7449731143) (lf 7449731143)) (lf 7986667575)) (node (node (lf 253969) (lf 1035951068658057312) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 9150548936441364922432) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603593) (lf 828747003226963980) (lf 48934106603593) (lf 48934106603593)) (lf 3326223)) (node (node (lf 10256632915856606773254) (lf 123151745187880) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 1103512759717183496) (lf 100617327796375) (lf 100617327796375)) (node (lf 1144037465621479638) (lf 7305649325995941199894) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3342667)) (node (node (lf 990879889489084556) (lf 1008906378532012084) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570617411) (lf 1103500667102363686) (lf 5570617411) (lf 5570617411)) (node (lf 16644964582) (lf 909828290939273254) (lf 16644964582) (lf 16644964582)) (lf 85770966892555))) (node (node (node (lf 4630683653) (lf 4832313355) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 9371981917422762115126) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 828753600028393480) (lf 14430134467) (lf 14430134467)) (lf 16712130777)) (node (node (lf 1433735) (lf 85765799706652) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 1035947767908483144) (lf 16040583343) (lf 16040583343)) (node (lf 15101272277) (lf 8191102043237306908684) (lf 15101272277) (lf 15101272277)) (lf 3293467)) (node (node (lf 12416458903) (lf 963886874261880872) (lf 12416458903) (lf 12416458903)) (node (lf 11584834533905444192282) (lf 1103472078591655956) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101304993) (lf 7453376400973216923670) (lf 15101304993) (lf 15101304993)) (lf 3211615)) (node (node (lf 12819112095) (lf 954868679756480564) (lf 12819112095) (lf 12819112095)) (node (lf 14295802051) (lf 134706147819630) (lf 14295802051) (lf 14295802051)) (node (lf 13503584177088541343790) (lf 891813893100847152) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 1026906486007955484))) (node (node (node (lf 581639) (lf 954868683447631936) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 131948912115770) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834406084) (lf 909828288926007304) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204243140798)) (node (node (lf 1187977) (lf 954848888547131420) (lf 1187977) (lf 1187977)) (node (lf 132504104607917) (lf 9372062998708729348180) (lf 132504104607917) (lf 132504104607917)) (node (lf 999920078253867162) (lf 7231844334202947633172) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178801)) (node (node (lf 972865490509791368) (lf 1008900880973856812) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 69823350956063) (lf 1103500666028621846) (lf 69823350956063) (lf 69823350956063)) (node (lf 195719848542244) (lf 7231871362397781671968) (lf 195719848542244) (lf 195719848542244)) (lf 3162479)) (node (node (lf 106113677910173) (lf 139646433034292) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821732469624815622) (lf 1103512765085892696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974511) (lf 999907981276201030) (lf 1974511) (lf 1974511)) (lf 136348502523944)))) (node (node (node (node (lf 286739) (lf 117656804573236) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 1035951066443415604) (lf 6644097059) (lf 6644097059)) (node (lf 1794251) (lf 7305577260705321746440) (lf 1794251) (lf 1794251)) (lf 2007269)) (node (node (lf 1663115) (lf 1026937272333533268) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 1117018059967332410) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653068487) (lf 6493920523659648335884) (lf 135804653068487) (lf 135804653068487)) (lf 3293449)) (node (node (lf 10182836931262867980292) (lf 9150593952646429409308) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 1103466580228128776) (lf 65424633159703) (lf 65424633159703)) (node (lf 105784551419033653416149022) (lf 8781532965983954173972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342661)) (node (node (lf 15944730714125) (lf 8486457131592242069548) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 134702523777060) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 7231916400593078714404) (lf 131407143526599) (lf 131407143526599)) (lf 3506553))) (node (node (node (lf 1597587) (lf 100059450884107) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 1008906378532044854) (lf 55528357437477) (lf 55528357437477)) (node (lf 1974417) (lf 6493974564656153624584) (lf 1974417) (lf 1974417)) (lf 16712130743)) (node (node (lf 385031) (lf 1035953267681312868) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 9150593972437638709312) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882121) (lf 6493974566855176880140) (lf 66526426882121) (lf 66526426882121)) (lf 3277077)) (node (node (lf 84023517546408279781031942) (lf 105557411708968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 1103469879031496716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144036915530088606) (lf 7305658333195195957270) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3473749)) (node (node (lf 2214846491) (lf 105557411708980) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 1103489672657010736) (lf 14161584323) (lf 14161584323)) (node (lf 16040681643) (lf 7305793449980110340134) (lf 16040681643) (lf 16040681643)) (lf 85770966990876))) (node (node (node (lf 11074084997) (lf 117653516009483) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199971) (lf 981890277923356730) (lf 30239724199971) (lf 30239724199971)) (node (lf 8043744303020015894674) (lf 7969741112153366380552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1999068)) (node (node (lf 1140957193) (lf 963856087936040988) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 1144037459110920264) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 891813890684928012) (lf 1794139) (lf 1794139)) (lf 3277089)) (node (node (lf 14564139159) (lf 1117009263874179112) (lf 14564139159) (lf 14564139159)) (node (lf 483357) (lf 1103489670777962516) (lf 483357) (lf 483357)) (node (lf 6913040483) (lf 828750302701420570) (lf 6913040483) (lf 6913040483)) (lf 3375457)) (node (node (lf 14966579355) (lf 1026926274868150324) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 1103492972534120516) (lf 14295801989) (lf 14295801989)) (node (lf 17114734831) (lf 7969876242132420296752) (lf 17114734831) (lf 17114734831)) (lf 100064618266664))) (node (node (node (lf 1630343) (lf 1035933476472012864) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 1008922871206674490) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834291348) (lf 7969849198544423469064) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3187075)) (node (node (lf 1204243) (lf 1026906483658801180) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 9150593984532266614870) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101305051) (lf 828753600833699860) (lf 15101305051) (lf 15101305051)) (lf 3309873)) (node (node (lf 972878685320413320) (lf 864785690750566444) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691372719) (lf 1103472078994309146) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369543845) (lf 7305703374689027883040) (lf 15369543845) (lf 15369543845)) (lf 3342703)) (node (node (lf 12953329821) (lf 1026937269984591924) (lf 12953329821) (lf 12953329821)) (node (lf 117661100425350) (lf 5682227753418909384712) (lf 117661100425350) (lf 117661100425350)) (node (lf 974931) (lf 7305793463174249873470) (lf 974931) (lf 974931)) (lf 94567328546860)))) (node (node (node (node (lf 1106053) (lf 119856096297012) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 1035953265466703924) (lf 15235063971) (lf 15235063971)) (node (lf 1810629) (lf 8781316786604770230280) (lf 1810629) (lf 1810629)) (lf 8121147495)) (node (node (lf 9887652990688889487364) (lf 1008923973335646294) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96768634470564) (lf 1008911876090298432) (lf 96768634470564) (lf 96768634470564)) (node (lf 9076798002144061571270) (lf 7305577262904345001996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301)) (node (node (lf 10537312403) (lf 94562832187432) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 1103478674856214536) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202833862875) (lf 8781541973183208931348) (lf 140202833862875) (lf 140202833862875)) (lf 3260743)) (node (node (lf 88521223397517) (lf 9150593961442522431532) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624272048) (lf 1103500666968145956) (lf 106115624272048) (lf 106115624272048)) (node (lf 16175128805) (lf 7969885242734605287460) (lf 16175128805) (lf 16175128805)) (lf 3416479))) (node (node (node (lf 872488965) (lf 954863185621057590) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 981884780365283382) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 7453205256490795139080) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 81605370723245044590002182) (lf 85765799608348) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 1026937269984591944) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769417) (lf 7453205258689818394636) (lf 66526963769417) (lf 66526963769417)) (lf 3227927)) (node (node (lf 14429905047) (lf 136347495383080) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 134702523580428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457315872) (lf 7969786155846221561878) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424599)) (node (node (lf 2080595991) (lf 119852807700532) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 1103503966308384816) (lf 15235342531) (lf 15235342531)) (node (lf 15973564586) (lf 7969885243834116915238) (lf 15973564586) (lf 15973564586)) (lf 819740903148535836))) (node (node (node (lf 13221601413) (lf 125351036928011) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 1080969471201902650) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933972254741) (lf 7453250292487068925960) (lf 48933972254741) (lf 48933972254741)) (lf 1720444884563640382)) (node (node (lf 3288473609) (lf 1035913683047710748) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 8412679184486756958292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1558297154224275482) (lf 7305586274501646270484) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227943)) (node (node (lf 12416360585) (lf 1117018059967332392) (lf 12416360585) (lf 12416360585)) (node (lf 434221) (lf 1103469879702585366) (lf 434221) (lf 434221)) (node (lf 1892579) (lf 855785094605422618) (lf 1892579) (lf 1892579)) (lf 3514795)) (node (node (lf 1318945) (lf 116553870278708) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1103492972668338246) (lf 1630279) (lf 1630279)) (node (lf 17114718439) (lf 8191327243009885143088) (lf 17114718439) (lf 17114718439)) (lf 9060286504))) (node (node (node (lf 9740205138888510980100) (lf 116557561364552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 1008923970718318650) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48934106488855) (lf 8191237149027105013768) (lf 48934106488855) (lf 48934106488855)) (lf 3285391)) (node (node (lf 10134659219) (lf 1144000075715264540) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8412724223781565628506) (lf 1466419) (lf 1466419)) (node (lf 15101305045) (lf 8781397857995132813332) (lf 15101305045) (lf 15101305045)) (lf 3424567)) (node (node (lf 85231410240267290920763402) (lf 1008900880973905964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117023) (lf 1103492969715548186) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029808136231) (lf 7305766425083811184672) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 123708011454621) (lf 1144030862041055284) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964805) (lf 828739306377019400) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 8191246189211708604484) (lf 2023669) (lf 2023669)) (lf 100064618266676))))) (node (node (node (node (node (lf 155653) (lf 105557411659787) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1080981565829988404) (lf 1335331) (lf 1335331)) (node (lf 12101460469257547055112) (lf 8781280757807751200776) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 2023635)) (node (node (lf 106507) (lf 126452897726536) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1026940568519524410) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881991) (lf 8781623031379431981064) (lf 122610110881991) (lf 122610110881991)) (lf 3514795)) (node (node (lf 12013723795) (lf 7896161312436369653788) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 9150612004428334268512) (lf 12282388627) (lf 12282388627)) (node (lf 1810589) (lf 999900282278887444) (lf 1810589) (lf 1810589)) (lf 3309887)) (node (node (lf 711654513434574986) (lf 981879282807144492) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1144019871287656606) (lf 1103489671583268896) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15504007335) (lf 828753601907441700) (lf 15504007335) (lf 15504007335)) (lf 3539315))) (node (node (node (lf 1204359) (lf 126452897726516) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 1117019159478976564) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 7453160220494521352200) (lf 6375989323) (lf 6375989323)) (lf 8523800631)) (node (node (lf 11611119757) (lf 1117010364392734806) (lf 11611119757) (lf 11611119757)) (node (lf 3288719403) (lf 8265105220901695832128) (lf 3288719403) (lf 3288719403)) (node (lf 9076798001593970114710) (lf 7231799293808627335180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 117108525670533) (lf 4832264232) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 1103492968507588616) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202699612375) (lf 7231844335302459260950) (lf 140202699612375) (lf 140202699612375)) (lf 3195211)) (node (node (lf 121506572181645) (lf 100060390408244) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 1103489671985922086) (lf 4765294659) (lf 4765294659)) (node (lf 136355549855972) (lf 855785095410728998) (lf 136355549855972) (lf 136355549855972)) (lf 3473791))) (node (node (node (lf 2483134469) (lf 105557411708939) (lf 2483134469) (lf 2483134469)) (node (lf 125355399856260) (lf 8412724203990356328502) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916739) (lf 7453223270889304653832) (lf 14295916739) (lf 14295916739)) (lf 25233924214)) (node (node (lf 1302667) (lf 7822194192156302082076) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 1117010363385823304) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930391) (lf 7231871351402665394188) (lf 136904298930391) (lf 136904298930391)) (lf 3195163)) (node (node (lf 12416376981) (lf 117653516124200) (lf 12416376981) (lf 12416376981)) (node (lf 136352328261814) (lf 1103503963892465676) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025179297) (lf 7305793441184017317910) (lf 123710025179297) (lf 123710025179297)) (lf 3391835)) (node (node (lf 6375858207) (lf 136347495383092) (lf 6375858207) (lf 6375858207)) (node (lf 11953868501719538221060) (lf 134703731900490) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129856897071) (lf 855785095679164458) (lf 62129856897071) (lf 62129856897071)) (lf 963856091224653852))) (node (node (node (lf 73735) (lf 136348770959418) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 123151745351738) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530437) (lf 7969786148149640167432) (lf 119311307530437) (lf 119311307530437)) (lf 140203773386943)) (node (node (lf 1187981) (lf 7896026204447548293148) (lf 1187981) (lf 1187981)) (node (lf 132503030849709) (lf 9371954912317672259668) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066907) (lf 7305604288900155785236) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 14564139169) (lf 954857684640104492) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956091) (lf 1103489670912180246) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 7010501426313609642016) (lf 1876069) (lf 1876069)) (lf 3359079)) (node (node (lf 10625756950164884652048) (lf 126450682888244) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687899719) (lf 1103503968053215306) (lf 56630687899719) (lf 56630687899719)) (node (lf 24696987758) (lf 1071964475802632260) (lf 24696987758) (lf 24696987758)) (lf 123154362794024)))) (node (node (node (node (lf 155659) (lf 116557292929076) (lf 155659) (lf 155659)) (node (lf 6644080675) (lf 1080983764853276724) (lf 6644080675) (lf 6644080675)) (node (lf 12175256455500754599946) (lf 6124985639985762959368) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1728691)) (node (node (lf 1155211) (lf 963886877818667092) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 1035951066443415610) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631495) (lf 6051198665889813790732) (lf 122609976631495) (lf 122609976631495)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 8412679153700431380508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1103458883646619656) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 7453367392674450538516) (lf 69825498701911) (lf 69825498701911)) (lf 3227973)) (node (node (lf 1286173) (lf 7896161321232462676012) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1103512761327796256) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 7010528450110397169700) (lf 16577781959) (lf 16577781959)) (lf 3424633))) (node (node (node (lf 1335435) (lf 136348770959412) (lf 1335435) (lf 1335435)) (node (lf 55528088969251) (lf 864791188308705334) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449862223) (lf 828747002958528520) (lf 7449862223) (lf 7449862223)) (lf 17114800375)) (node (node (lf 385041) (lf 1117015861950873696) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 8412697187890150195264) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 7231817308207136849932) (lf 66526426882133) (lf 66526426882133)) (lf 3178773)) (node (node (lf 10256777031044682629126) (lf 126450682724392) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 1103463281961631756) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708973726) (lf 7969732112650693017622) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3375445)) (node (node (lf 990878240020267148) (lf 1035927976698888244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 1103503965637296166) (lf 6644359235) (lf 6644359235)) (node (lf 16644964580) (lf 972878685722574886) (lf 16644964580) (lf 16644964580)) (lf 9060024331))) (node (node (node (lf 4630814725) (lf 9328721978) (lf 4630814725) (lf 4630814725)) (node (lf 30239321546787) (lf 105557948629050) (lf 30239321546787) (lf 30239321546787)) (node (lf 14430134419) (lf 7231871349203642138632) (lf 14430134419) (lf 14430134419)) (lf 16711884985)) (node (node (lf 1433759) (lf 864776894657495068) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 1144034160575987784) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711885013) (lf 7231916387398939181068) (lf 16711885013) (lf 16711885013)) (lf 3178785)) (node (node (lf 14563942551) (lf 981901273039798312) (lf 14563942551) (lf 14563942551)) (node (lf 532539) (lf 1103473178103300116) (lf 532539) (lf 532539)) (node (lf 15101272225) (lf 7969885235038023893014) (lf 15101272225) (lf 15101272225)) (lf 3277151)) (node (node (lf 14966595743) (lf 963875879145439284) (lf 14966595743) (lf 14966595743)) (node (lf 15369543875) (lf 1103490773108179006) (lf 15369543875) (lf 15369543875)) (node (lf 110621361578709332299202606) (lf 972878686393663536) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1035913685262712860))) (node (node (node (lf 1122439) (lf 963875882433953856) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 136347495497786) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834406036) (lf 972878683709308936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140203706269886)) (node (node (lf 11879587985) (lf 963856087936090140) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 8412697199984778100822) (lf 132503030833297) (lf 132503030833297)) (node (lf 999920078253801626) (lf 7305631310497920057364) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211569)) (node (node (lf 972878685320429716) (lf 1026915279751774252) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 69823216705591) (lf 1103503964563554326) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603336999258325028) (lf 7305658338692754096160) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244399)) (node (node (lf 123705863954589) (lf 963886874261880884) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768226848774) (lf 1103512765488545886) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175194289) (lf 1071965575314260038) (lf 16175194289) (lf 16175194289)) (lf 139647037456424)))) (node (node (node (node (lf 548883) (lf 117653515960331) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1080987063388209204) (lf 11208532131) (lf 11208532131)) (node (lf 1663173) (lf 7453151213295266594824) (lf 1663173) (lf 1663173)) (lf 2007253)) (node (node (lf 1155085) (lf 1035944471588290644) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1117019159478976570) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976533143) (lf 828743704692031500) (lf 122609976533143) (lf 122609976533143)) (lf 3326217)) (node (node (lf 10182981046450943836164) (lf 9372062967922403770396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 1103469878763061256) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658228184424395685918) (lf 7453376399873705295892) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162439)) (node (node (lf 18143888187405) (lf 9150539918246993887276) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 1103489671851704356) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941383) (lf 7969786163542802956324) (lf 135805726941383) (lf 135805726941383)) (lf 3539321))) (node (node (node (lf 1597603) (lf 100064886734902) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 1116992771199549494) (lf 55528894308389) (lf 55528894308389)) (node (lf 16175079569) (lf 828750301493461000) (lf 16175079569) (lf 16175079569)) (lf 17114783975)) (node (node (lf 385055) (lf 1117019160485757030) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 9371954901322555981888) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332425) (lf 828750301761896460) (lf 53332287332425) (lf 53332287332425)) (lf 3293461)) (node (node (lf 14429642899) (lf 4832313384) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 1103472078054785036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 8191102048734865047574) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 2214846487) (lf 4832313396) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1103490772168654896) (lf 15235326147) (lf 15235326147)) (node (lf 15235375275) (lf 7969876236634862157862) (lf 15235375275) (lf 15235375275)) (lf 85770967089180))) (node (node (node (lf 13221568645) (lf 119852807700491) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 1008911876090232890) (lf 56628540203047) (lf 56628540203047)) (node (lf 1744981) (lf 8191102041038283653128) (lf 1744981) (lf 1744981)) (lf 2089087)) (node (node (lf 2214731789) (lf 981870486713958428) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672361) (lf 1117018059967332424) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232909905995) (lf 8191210129628363997196) (lf 52232909905995) (lf 52232909905995)) (lf 3195173)) (node (node (lf 10805747849) (lf 1144030862041055272) (lf 10805747849) (lf 10805747849)) (node (lf 532533) (lf 1103490770289606676) (lf 532533) (lf 532533)) (node (lf 15504023779) (lf 7231844337501482516506) (lf 15504023779) (lf 15504023779)) (lf 3408225)) (node (node (lf 12819095703) (lf 1035933474257109044) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 1103500669115629636) (lf 15369543813) (lf 15369543813)) (node (lf 16175194287) (lf 8191237171017337569328) (lf 16175194287) (lf 16175194287)) (lf 100059182333963))) (node (node (node (lf 1122313) (lf 1116998270033264704) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1035944469373550650) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 1543675923) (lf 1035913683047759900) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 9371954913417183887446) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853205) (lf 7231871355800711905300) (lf 14832853205) (lf 14832853205)) (lf 3391797)) (node (node (lf 1269787) (lf 94562832302124) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 134702523695130) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099004218327990436) (lf 882806692772347936) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375473)) (node (node (lf 15100813469) (lf 1035944469373550644) (lf 15100813469) (lf 15100813469)) (node (lf 126457193447558) (lf 5903588682303826657288) (lf 126457193447558) (lf 126457193447558)) (node (lf 811091) (lf 7969876249829001691198) (lf 811091) (lf 811091)) (lf 94567060160556)))) (node (node (node (node (lf 1138821) (lf 123154362794036) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 1080989262411497524) (lf 11476983971) (lf 11476983971)) (node (lf 1613965) (lf 5903633718300100444168) (lf 1613965) (lf 1613965)) (lf 8121147479)) (node (node (lf 95118293082253) (lf 1008923973604081750) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768634470540) (lf 1116998268757803072) (lf 96768634470540) (lf 96768634470540)) (node (lf 8191327264458147414166) (lf 7453151215494289850380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260685)) (node (node (lf 14295408787) (lf 954857684640038952) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957911) (lf 134702523547656) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025195679) (lf 8191264177221939052564) (lf 123710025195679) (lf 123710025195679)) (lf 3293511)) (node (node (lf 86322065875085) (lf 9150611975841031946284) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272032) (lf 1103503965503078436) (lf 106115624272032) (lf 106115624272032)) (node (lf 16711999717) (lf 828755801064947750) (lf 16711999717) (lf 16711999717)) (lf 3359103))) (node (node (node (lf 1409359877) (lf 954863185889493046) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 1008906378532159542) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 7969714090555602108424) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 1187979) (lf 963856087935942684) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 1117009263874179144) (lf 12819243183) (lf 12819243183)) (node (lf 12691792317210438565960) (lf 6125057699778824273932) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3277079)) (node (node (lf 100615985488019) (lf 105557948629032) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 1103489670241091596) (lf 12953526455) (lf 12953526455)) (node (lf 193520556769312) (lf 882806692101259286) (lf 193520556769312) (lf 193520556769312)) (lf 3490135)) (node (node (lf 4228112411) (lf 123151745237044) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1103512762401538096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15168258218) (lf 8191246172719034187814) (lf 15168258218) (lf 15168258218)) (lf 85765799510027))) (node (node (node (lf 11074183301) (lf 126452897726522) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1144019866924613690) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1531272257522516036) (lf 828759097586614280) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1720444884563509310)) (node (node (lf 3288604689) (lf 1080949679992504348) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 9150548947436481200212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1558297154224209946) (lf 7969669061156398088212) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260711)) (node (node (lf 14563844233) (lf 1144039658134208552) (lf 14563844233) (lf 14563844233)) (node (lf 434205) (lf 1103472078725873686) (lf 434205) (lf 434205)) (node (lf 15504007363) (lf 891813891624452122) (lf 15504007363) (lf 15504007363)) (lf 3375461)) (node (node (lf 35736342749213) (lf 117653516124212) (lf 35736342749213) (lf 35736342749213)) (node (lf 47833655337027) (lf 1103500669249847366) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040911023) (lf 972881985465417790) (lf 16040911023) (lf 16040911023)) (lf 9328721960))) (node (node (node (lf 79791760605864921497911300) (lf 117656804573256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 1026938369496236090) (lf 11745468587) (lf 11745468587)) (node (lf 52232641372183) (lf 7453376393276635529224) (lf 52232641372183) (lf 52232641372183)) (lf 3293443)) (node (node (lf 10403094675) (lf 954848888547246108) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 9150593986731289870426) (lf 3691421747) (lf 3691421747)) (node (lf 1843421) (lf 7305703368091958116372) (lf 1843421) (lf 1843421)) (lf 3522871)) (node (node (lf 85232590831888008332066826) (lf 1026915279751823404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551833775) (lf 1103472079396962336) (lf 140200551833775) (lf 140200551833775)) (node (lf 13208400242012121219110) (lf 7305793446681575456800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3482023)) (node (node (lf 12953329809) (lf 981902372551442484) (lf 12953329809) (lf 12953329809)) (node (lf 40136939708425) (lf 7231754255613330292744) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 8781623064364780814404) (lf 2007267) (lf 2007267)) (lf 100059182432267))))) (node (node (node (node (node (lf 286725) (lf 9060286516) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1117010363385823284) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 5534689829625983565832) (lf 1663051) (lf 1663051)) (lf 2023603)) (node (node (lf 221195) (lf 136348770959432) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 1035947767908483130) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610110881943) (lf 5534689831825006821388) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 14161207443) (lf 8043735265026314502172) (lf 14161207443) (lf 14161207443)) (node (lf 100067571941522) (lf 9371972933313251541088) (lf 100067571941522) (lf 100067571941522)) (node (lf 1826911) (lf 1071957876316946452) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 8043492070650799079562) (lf 1008900880974020652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019871287591070) (lf 1103490771094913056) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16577847527) (lf 7231871364596804927524) (lf 16577847527) (lf 16577847527)) (lf 3252619))) (node (node (node (lf 1335431) (lf 126450682724363) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1144040757645852724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 7969669054559328321544) (lf 7449731147) (lf 7449731147)) (lf 7986798679)) (node (node (lf 6346382602072256233604) (lf 1117010364661170262) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 8412679173491640680512) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 7969669056758351577100) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 954848892909928580) (lf 116553870114856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669463) (lf 1103500665089097736) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202699612319) (lf 7305631311597431685142) (lf 140202699612319) (lf 140202699612319)) (lf 3244363)) (node (node (lf 720662262378037388) (lf 954863182198259764) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 1103490771497566246) (lf 5033730115) (lf 5033730115)) (node (lf 16108011748) (lf 882806693175001126) (lf 16108011748) (lf 16108011748)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 105562444922938) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 9150593966940080570422) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916691) (lf 7969732104954111623176) (lf 14295916691) (lf 14295916691)) (lf 206716307161176)) (node (node (lf 1433739) (lf 8412490002516081475612) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 1144031961552699464) (lf 12819226791) (lf 12819226791)) (node (lf 15101272279) (lf 7305658327697637818380) (lf 15101272279) (lf 15101272279)) (lf 3244315)) (node (node (lf 14563860629) (lf 123151745351720) (lf 14563860629) (lf 14563860629)) (node (lf 3959775259) (lf 1103464382010146836) (lf 3959775259) (lf 3959775259)) (node (lf 15101321377) (lf 7453367393773962166294) (lf 15101321377) (lf 15101321377)) (lf 3440987)) (node (node (lf 10805829787) (lf 139646432919604) (lf 10805829787) (lf 10805829787)) (node (lf 11953940559313576148996) (lf 134704671424600) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826438291535) (lf 972878685991010346) (lf 69826438291535) (lf 69826438291535)) (lf 981870489734168604))) (node (node (node (lf 188423) (lf 139646432919563) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 125351037042746) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117112149942421) (lf 882806691161735176) (lf 117112149942421) (lf 117112149942421)) (lf 140204243271902)) (node (node (lf 10805715081) (lf 864776894657544220) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607919) (lf 9150611997831264501844) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245001371) (lf 8191048004439824875540) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 14564139145) (lf 963864884029063212) (lf 14564139145) (lf 14564139145)) (node (lf 35738356211759) (lf 1103490770423824406) (lf 35738356211759) (lf 35738356211759)) (node (lf 55531981545509) (lf 7305649331493499338784) (lf 55531981545509) (lf 55531981545509)) (lf 3408231)) (node (node (lf 10625756967207516225552) (lf 131948912115764) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98530627489893313900199942) (lf 1103512764146368586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 202317723713584) (lf 909835988728627270) (lf 202317723713584) (lf 202317723713584)) (lf 125353386082344)))) (node (node (node (node (lf 286731) (lf 116553870114827) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 1144034160575987764) (lf 2886000675) (lf 2886000675)) (node (lf 14698504387) (lf 6493920521460625080328) (lf 14698504387) (lf 14698504387)) (lf 1108019663920054450)) (node (node (lf 1269899) (lf 1008922873824018516) (lf 1269899) (lf 1269899)) (node (lf 3288702989) (lf 1117015860944044090) (lf 3288702989) (lf 3288702989)) (node (lf 122609976631447) (lf 6124985642184786214924) (lf 122609976631447) (lf 122609976631447)) (lf 3227913)) (node (node (lf 1220629) (lf 9150548916650155622428) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1103463281693196296) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701855) (lf 7969876226739257507860) (lf 69825498701855) (lf 69825498701855)) (lf 3260741)) (node (node (lf 18143888236565) (lf 8265096202707324796972) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 1103473179177041956) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577781927) (lf 828759099465662500) (lf 16577781927) (lf 16577781927)) (lf 3449251))) (node (node (node (lf 1597579) (lf 139646432870411) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 100060390441014) (lf 55528894275619) (lf 55528894275619)) (node (lf 1974497) (lf 7305604282303086018568) (lf 1974497) (lf 1974497)) (lf 16712130791)) (node (node (lf 647185) (lf 1117015860944044043) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 8855419045659984740416) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348809) (lf 7305604284502109274124) (lf 53332287348809) (lf 53332287348809)) (lf 3195157)) (node (node (lf 10256777044238822162438) (lf 136347495333928) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322663) (lf 1103464381473275916) (lf 135802505322663) (lf 135802505322663)) (node (lf 1144037465621479582) (lf 828753600967917590) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3391829)) (node (node (lf 990879889489035404) (lf 1116992771199516724) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277955) (lf 134702523875376) (lf 13356277955) (lf 13356277955)) (node (lf 16040878283) (lf 999900283486847014) (lf 16040878283) (lf 16040878283)) (lf 117656804573195))) (node (node (node (lf 9463472261) (lf 116553870163979) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 954868679756480570) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698569923) (lf 7305658325498614562824) (lf 14698569923) (lf 14698569923)) (lf 1121531563521802424)) (node (node (lf 783713206245867654) (lf 85766739230748) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1450033) (lf 1026943867054456904) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 7305703363693911605260) (lf 16711950553) (lf 16711950553)) (lf 3211553)) (node (node (lf 12416376969) (lf 1008922871206674472) (lf 12416376969) (lf 12416376969)) (node (lf 483381) (lf 1103478675661520916) (lf 483381) (lf 483381)) (node (lf 1013431976714764448) (lf 8191246163922941165590) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3318163)) (node (node (lf 10671579287) (lf 981890277923356724) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 1103500668712976446) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503584176538181550126) (lf 7305793455477668479024) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1116978478555529244))) (node (node (node (lf 1237127) (lf 1008911878707740736) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 139646433034298) (lf 22542605918217) (lf 22542605918217)) (node (lf 9002984002601856041108) (lf 999900281473581064) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1148553160883421374)) (node (node (lf 1319057) (lf 981870486714007580) (lf 1319057) (lf 1319057)) (node (lf 132504104607889) (lf 9150566962934502342742) (lf 132504104607889) (lf 132504104607889)) (node (lf 990912328639266970) (lf 8191075026037589147668) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337)) (node (node (lf 972878684649324680) (lf 1116987273641361452) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 96111964126363120197550110) (lf 1103512760656707606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848296484) (lf 7305676353091263610912) (lf 195719848296484) (lf 195719848296484)) (lf 3285391)) (node (node (lf 12953329823) (lf 981901273039798324) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768159698950) (lf 5460866824533992112136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194289) (lf 999917876880851032) (lf 16175194289) (lf 16175194289)) (lf 139646432772107)))) (node (node (node (node (lf 548899) (lf 117657073008692) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1117015860944044084) (lf 11476967587) (lf 11476967587)) (node (lf 1810635) (lf 7969660047360073564168) (lf 1810635) (lf 1810635)) (lf 2023543)) (node (node (lf 80999653353768227677749252) (lf 1117009264881107028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1144040757645852730) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068439) (lf 7010429357724455305228) (lf 135804653068439) (lf 135804653068439)) (lf 3178765)) (node (node (lf 10182981059645083369476) (lf 94561490010152) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437512784544503578646) (lf 1103472077786349576) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105785658223678075989245982) (lf 7969885233938512265236) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211591)) (node (node (lf 2214830101) (lf 8265105209906579554348) (lf 2214830101) (lf 2214830101)) (node (lf 106115288670369) (lf 1103490771363348516) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 882806693040783396) (lf 131407143297191) (lf 131407143297191)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 864791193073483830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 8265006136212335362102) (lf 55528894341157) (lf 55528894341157)) (node (lf 16107962512) (lf 7231844327605877866504) (lf 16107962512) (lf 16107962512)) (lf 17114783959)) (node (node (lf 647199) (lf 774704900767809564) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 963886874261880904) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 7231844329804901122060) (lf 66526963769429) (lf 66526963769429)) (lf 3162391)) (node (node (lf 12282224791) (lf 117653516009512) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 1103473177566429196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018337) (lf 7231916392896497319958) (lf 53332690018337) (lf 53332690018337)) (lf 3359063)) (node (node (lf 4228128799) (lf 116553870164020) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1103492971191943216) (lf 13624729795) (lf 13624729795)) (node (lf 15973761226) (lf 8191237165519779430438) (lf 15973761226) (lf 15973761226)) (lf 85765396856843))) (node (node (node (lf 10000375941) (lf 119856096297018) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 1026926274868150330) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972369429) (lf 8781397851398063046664) (lf 48933972369429) (lf 48933972369429)) (lf 69826438225983)) (node (node (lf 3288473613) (lf 1008892084880834588) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 1144050653250650184) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909840411) (lf 7305793435686459179020) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 12416458901) (lf 1026943867054456872) (lf 12416458901) (lf 12416458901)) (node (lf 532525) (lf 1103500665894404116) (lf 532525) (lf 532525)) (node (lf 1876195) (lf 7305631313796454940698) (lf 1876195) (lf 1876195)) (lf 3440993)) (node (node (lf 14966579351) (lf 1080969471201902644) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1103503967650562116) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203907735783) (lf 7969885249331675054128) (lf 140203907735783) (lf 140203907735783)) (lf 9328607272))) (node (node (node (lf 40134926016521) (lf 116553870278663) (lf 40134926016521) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 1117009263874179130) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775721031) (lf 7453367386077380771848) (lf 52232775721031) (lf 52232775721031)) (lf 3227907)) (node (node (lf 1812111379) (lf 1080949679992553500) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880016) (lf 9371972927815693402198) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1810651) (lf 7305658332095684329492) (lf 1810651) (lf 1810651)) (lf 3359031)) (node (node (lf 50031738724379) (lf 954857684640153644) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117047) (lf 1103489671180615706) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 891813892027105312) (lf 1892455) (lf 1892455)) (lf 3408241)) (node (node (lf 106113677893777) (lf 1080980466318344244) (lf 106113677893777) (lf 106113677893777)) (node (lf 126458200121478) (lf 6124949611188743929864) (lf 126458200121478) (lf 126458200121478)) (node (lf 811059) (lf 8191237178713918963774) (lf 811059) (lf 811059)) (lf 94561892663307)))) (node (node (node (node (lf 1204357) (lf 123154631229492) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 1117018059967332404) (lf 12013854883) (lf 12013854883)) (node (lf 1810573) (lf 828744803935240200) (lf 1810573) (lf 1810573)) (lf 8121147447)) (node (node (lf 10537279629) (lf 1026938371845161046) (lf 10537279629) (lf 10537279629)) (node (lf 95119165653132) (lf 7896161332227578953792) (lf 95119165653132) (lf 95119165653132)) (node (lf 9076798002144061571222) (lf 7969660049559096819724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326221)) (node (node (lf 10537312389) (lf 1008900880973791272) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091751) (lf 1103486371437723656) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202833862871) (lf 8191327227616722354196) (lf 140202833862871) (lf 140202833862871)) (lf 3342663)) (node (node (lf 121506572230805) (lf 9371972904725949218860) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624206496) (lf 1103475378334548006) (lf 106115624206496) (lf 106115624206496)) (node (lf 16712081639) (lf 828759099599880230) (lf 16712081639) (lf 16712081639)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 963870384875814966) (lf 2483101701) (lf 2483101701)) (node (lf 94569074278532) (lf 1116992771199664182) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107619411) (lf 6125057697579801018376) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 1187975) (lf 1026906483658653724) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1144030862041055304) (lf 16040468655) (lf 16040468655)) (node (lf 12691900407449987498056) (lf 6493992581253686394892) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3293463)) (node (node (lf 7896026205551422750854) (lf 963875879145439272) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136902151184567) (lf 1103490769752735756) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321437) (lf 891813891356016662) (lf 15101321437) (lf 15101321437)) (lf 3178841)) (node (node (lf 6375596059) (lf 125351036928052) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 134702926594110) (lf 1613893) (lf 1613893)) (node (lf 130857051963562) (lf 8191327237512327004198) (lf 130857051963562) (lf 130857051963562)) (lf 85771235573788))) (node (node (node (lf 13221666949) (lf 126450682773515) (lf 13221666949) (lf 13221666949)) (node (lf 127005338427555) (lf 116553870278714) (lf 127005338427555) (lf 127005338427555)) (node (lf 1531272257522515988) (lf 7231916385199915925512) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 140204310388959)) (node (node (lf 9731940489) (lf 1116978477548339228) (lf 9731940489) (lf 9731940489)) (node (lf 91882494649641645491191824) (lf 9371909876321398472788) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558295504352788506) (lf 8191029990041315360788) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309863)) (node (node (lf 14564139157) (lf 94561892728876) (lf 14564139157) (lf 14564139157)) (node (lf 368669) (lf 1103473178237517846) (lf 368669) (lf 368669)) (node (lf 15504007331) (lf 972878684917268506) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 53328528777233) (lf 119852807815220) (lf 53328528777233) (lf 53328528777233)) (node (lf 56629748359235) (lf 1103503967784779846) (lf 56629748359235) (lf 56629748359235)) (node (lf 17114718383) (lf 891820490707484740) (lf 17114718383) (lf 17114718383)) (lf 116557292929064))) (node (node (node (lf 9740205152083120300038) (lf 123154362794056) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11611234467) (lf 1035945568885194810) (lf 11611234467) (lf 11611234467)) (node (lf 103367511432038939215151174) (lf 7969885227341442498568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3318163)) (node (node (lf 12013707411) (lf 981870486714122268) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 8486529214475047567450) (lf 3959857203) (lf 3959857203)) (node (lf 15101304989) (lf 855785094202769428) (lf 15101304989) (lf 15101304989)) (lf 3391803)) (node (node (lf 85232590957989897410068490) (lf 1035922479140782124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833759) (lf 1103473178908606496) (lf 140200551833759) (lf 140200551833759)) (node (lf 13208400238163494748198) (lf 8191237162221244547104) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359091)) (node (node (lf 15100813457) (lf 1008923970718318644) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964745) (lf 7305541231908302716936) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 8191327255104513048646) (lf 2007251) (lf 2007251)) (lf 100064886702132))))) (node (node (node (node (node (lf 548869) (lf 4832264203) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 1144031961552699444) (lf 2885984291) (lf 2885984291)) (node (lf 1486230763019452426) (lf 5682263782215928414216) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1859795)) (node (node (lf 352267) (lf 963886877550231636) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1080983764853276730) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415303) (lf 5682263784414951669772) (lf 135804250415303) (lf 135804250415303)) (lf 3383707)) (node (node (lf 12013756563) (lf 8265096193911231774748) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 9371981940512506298464) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 7305766418486741418004) (lf 53332690034775) (lf 53332690034775)) (lf 3178821)) (node (node (lf 981871590655615114) (lf 1116987273641525292) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9371810785588483047582) (lf 1103500666699710496) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911047) (lf 7969741127546529169444) (lf 16040911047) (lf 16040911047)) (lf 3375481))) (node (node (node (lf 1597575) (lf 136348502523956) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 1117024657037197364) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 8191029983444245594120) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 139275) (lf 1026943869403299936) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 8855401031261475225664) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348821) (lf 6125012663782550487052) (lf 53332287348821) (lf 53332287348821)) (lf 3293455)) (node (node (lf 1237015) (lf 117653515960360) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1103503963624030216) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202699579551) (lf 7969714098252183502870) (lf 140202699579551) (lf 140202699579551)) (lf 3293515)) (node (node (lf 990879889489084564) (lf 963870381587218484) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033746499) (lf 1103492970520854566) (lf 5033746499) (lf 5033746499)) (node (lf 16644882660) (lf 891813892429758502) (lf 16644882660) (lf 16644882660)) (lf 85771235328007))) (node (node (node (lf 2483200005) (lf 9060286522) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642884) (lf 9371954895824997842998) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698602707) (lf 6494001586253917896712) (lf 14698602707) (lf 14698602707)) (lf 25233924184)) (node (node (lf 1302663) (lf 819740897712701468) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 1008926169741606984) (lf 16040452263) (lf 16040452263)) (node (lf 16711885015) (lf 7453232280287582666764) (lf 16711885015) (lf 16711885015)) (lf 3277083)) (node (node (lf 10805764233) (lf 136347495497768) (lf 10805764233) (lf 10805764233)) (node (lf 34638576050203) (lf 1103469879568367636) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305049) (lf 7969876227838769135638) (lf 15101305049) (lf 15101305049)) (lf 3162463)) (node (node (lf 10805829783) (lf 105557948629044) (lf 10805829783) (lf 10805829783)) (node (lf 11953940565910645915652) (lf 134705074077790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503521126143398363182) (lf 882806693846089776) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1008892087498440732))) (node (node (node (lf 319495) (lf 105562176553024) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 126450682888250) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307415701) (lf 891813890416492552) (lf 119311307415701) (lf 119311307415701)) (lf 140204243271870)) (node (node (lf 11879456905) (lf 85766739279900) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 9371981933915436531796) (lf 106114751766673) (lf 106114751766673)) (node (lf 999920078253867210) (lf 828750302298767380) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326251)) (node (node (lf 828750302433935496) (lf 981879282806980652) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823350956087) (lf 1103492969447112726) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848542276) (lf 828753601639006240) (lf 195719848542276) (lf 195719848542276)) (lf 3457383)) (node (node (lf 10805829789) (lf 136347495497780) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 1103503968992739416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 24696987696) (lf 972886383511928902) (lf 24696987696) (lf 24696987696)) (lf 126452897726504)))) (node (node (node (node (lf 548875) (lf 116557561364532) (lf 548875) (lf 548875)) (node (lf 3422871587) (lf 1026943867054456884) (lf 3422871587) (lf 3422871587)) (node (lf 1663171) (lf 828743704423596040) (lf 1663171) (lf 1663171)) (lf 2040053)) (node (node (lf 1400971) (lf 1008922874092453972) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 1144037459110920250) (lf 97318390292645) (lf 97318390292645)) (node (lf 118211661586583) (lf 6272559594774731063308) (lf 118211661586583) (lf 118211661586583)) (lf 3260681)) (node (node (lf 46732801187861) (lf 8265123215508996046876) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 1103464381204840456) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 8191237155624174780436) (lf 69825364451415) (lf 69825364451415)) (lf 3293509)) (node (node (lf 18143888236557) (lf 8412670155297269645356) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362477601) (lf 1103478676735262756) (lf 4362477601) (lf 4362477601)) (node (lf 15503777959) (lf 7010555471708161441828) (lf 15503777959) (lf 15503777959)) (lf 3473785))) (node (node (node (lf 1335443) (lf 139647305891892) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 954863182198292534) (lf 29140078370853) (lf 29140078370853)) (node (lf 1843345) (lf 6125039683181291503624) (lf 1843345) (lf 1843345)) (lf 16712130775)) (node (node (lf 253963) (lf 1117015862219309152) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 8412724209487914467392) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 6051252709085342334988) (lf 66526963769431) (lf 66526963769431)) (lf 3227925)) (node (node (lf 10256777044239291965446) (lf 139646432870440) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322647) (lf 1103466580496564236) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144037465621446814) (lf 7231871356900223533078) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3424597)) (node (node (lf 1302559) (lf 1144014369366392884) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1103486374122078256) (lf 13624713411) (lf 13624713411)) (node (lf 16040878251) (lf 1071957877524906022) (lf 16040878251) (lf 16040878251)) (lf 123154362793995))) (node (node (node (lf 10000343173) (lf 116557561364538) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 963875879145439290) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569875) (lf 7453232278088559411208) (lf 14698569875) (lf 14698569875)) (lf 2007261)) (node (node (lf 1187857) (lf 954848888547082268) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 1117015860944044104) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867454570708) (lf 8191147079233580695564) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244321)) (node (node (lf 14563860617) (lf 1026937269984591912) (lf 14563860617) (lf 14563860617)) (node (lf 483373) (lf 134702523645972) (lf 483373) (lf 483373)) (node (lf 1859683) (lf 6051252716781923729434) (lf 1859683) (lf 1859683)) (lf 3342687)) (node (node (lf 12819095707) (lf 1008911876090232884) (lf 12819095707) (lf 12819095707)) (node (lf 15369674949) (lf 1103490773510832196) (lf 15369674949) (lf 15369674949)) (node (lf 16175194343) (lf 7453367408067613327408) (lf 16175194343) (lf 16175194343)) (lf 9060122664))) (node (node (node (lf 1368199) (lf 1008911878976176192) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 963886874261880890) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002017000365523092) (lf 1071957875511640072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 1450129) (lf 1008892084880883740) (lf 1450129) (lf 1450129)) (node (lf 1080969475564880044) (lf 8412724221582542372950) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 999919527894007962) (lf 8191093040436098662420) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260721)) (node (node (lf 972878685320429704) (lf 1144008871808237612) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 96114251527134608588390430) (lf 1103469879971020826) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789637) (lf 7231916398394055458848) (lf 15369789637) (lf 15369789637)) (lf 3309935)) (node (node (lf 10805813393) (lf 1008922871206674484) (lf 10805813393) (lf 10805813393)) (node (lf 127008023044291) (lf 5534653800828964536328) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974449) (lf 1071978769453793374) (lf 1974449) (lf 1974449)) (lf 94561490010123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807651339) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1144037459110920244) (lf 12013838499) (lf 12013838499)) (node (lf 1663117) (lf 8191020976244990836744) (lf 1663117) (lf 1663117)) (lf 8523817079)) (node (node (lf 9887580933094851559428) (lf 1117009265149542484) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 792728653582860428) (lf 954868679756546112) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804116066455) (lf 7231790286609372577804) (lf 135804116066455) (lf 135804116066455)) (lf 3195149)) (node (node (lf 10182981059645553156100) (lf 94561892663336) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11437512780695877238806) (lf 1103473177297993736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195735) (lf 8191246162823429537812) (lf 123710025195735) (lf 123710025195735)) (lf 3227975)) (node (node (lf 88521223397525) (lf 8412724198492798189612) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194036617376) (lf 1103492970386636836) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870067985174806694) (lf 891813892295540772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847))) (node (node (node (lf 1089541) (lf 100064618414134) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 954863182198407222) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728595) (lf 7305631303900850290696) (lf 1728595) (lf 1728595)) (lf 17114783927)) (node (node (lf 647215) (lf 85765396955164) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 1008922871206674504) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 7305631306099873546252) (lf 66526426865737) (lf 66526426865737)) (lf 3211543)) (node (node (lf 14429708439) (lf 123151745237032) (lf 14429708439) (lf 14429708439)) (node (lf 9076626847213796245654) (lf 1103478675124649996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818520) (lf 7305703369191469744150) (lf 193520556818520) (lf 193520556818520)) (lf 3408215)) (node (node (lf 6375612447) (lf 117653516009524) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1103500667773452336) (lf 14161600707) (lf 14161600707)) (node (lf 15973761194) (lf 8781532975879558823974) (lf 15973761194) (lf 15973761194)) (lf 85771235524636))) (node (node (node (lf 11074117765) (lf 123154631229498) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1035933474257109050) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734814781461) (lf 7305676339897124077576) (lf 46734814781461) (lf 46734814781461)) (lf 1720444884563640414)) (node (node (lf 2214731785) (lf 1026906483658752028) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446953) (lf 8265105231896812109908) (lf 62126769446953) (lf 62126769446953)) (node (lf 1558297154224275530) (lf 7231799298206673846292) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211559)) (node (node (lf 14563942549) (lf 1117015860944044072) (lf 14563942549) (lf 14563942549)) (node (lf 532509) (lf 1103512760522489876) (lf 532509) (lf 532509)) (node (lf 15369789603) (lf 828753601236353050) (lf 15369789603) (lf 15369789603)) (lf 3490145)) (node (node (lf 14966841503) (lf 1144019866924613684) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 1103512763743715396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203907735727) (lf 8191246178216592326704) (lf 140203907735727) (lf 140203907735727)) (lf 105562176487464))) (node (node (node (lf 9740061023700435124228) (lf 116557292929096) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994466657705893576714) (lf 1144030862041055290) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 52232775720983) (lf 7969876220142187741192) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 1812127763) (lf 1116978477548388380) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564863632) (lf 9372062999808240975958) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14832853149) (lf 8191102047635353419796) (lf 14832853149) (lf 14832853149)) (lf 3408183)) (node (node (lf 50031738740763) (lf 981879282807029804) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117039) (lf 1103490770692259866) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029808365639) (lf 7231979448788838760480) (lf 61029808365639) (lf 61029808365639)) (lf 3441009)) (node (node (lf 123705863938193) (lf 1117009263874179124) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035945575395639430) (lf 6493884492663606050824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1666396739890462770) (lf 7969885257028256448574) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94567328596012)))) (node (node (node (node (lf 1335429) (lf 125353386082356) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1144039658134208564) (lf 15235080355) (lf 15235080355)) (node (lf 120959836651660) (lf 7231799291609604079624) (lf 120959836651660) (lf 120959836651660)) (lf 8523800679)) (node (node (lf 11611021453) (lf 1035945571099918422) (lf 11611021453) (lf 11611021453)) (node (lf 96768634421388) (lf 8265096213702441074752) (lf 96768634421388) (lf 96768634421388)) (node (lf 9076770979996205891734) (lf 8191020978444014092300) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162383)) (node (node (lf 14295474325) (lf 1116987273641295912) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091735) (lf 1103489669972656136) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025162911) (lf 7231817313704694988822) (lf 123710025162911) (lf 123710025162911)) (lf 3457353)) (node (node (lf 88521223348365) (lf 100059450884148) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115221553312) (lf 1103478676869480486) (lf 106115221553312) (lf 106115221553312)) (node (lf 16712081637) (lf 7231916401692590342182) (lf 16712081637) (lf 16712081637)) (lf 3408255))) (node (node (node (lf 4630585349) (lf 1008906381418037302) (lf 4630585349) (lf 4630585349)) (node (lf 125355869642914) (lf 8265096208204882935862) (lf 125355869642914) (lf 125355869642914)) (node (lf 14430150867) (lf 828752500516749320) (lf 14430150867) (lf 14430150867)) (lf 2039929)) (node (node (lf 1302673) (lf 774704901304713244) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 981902372551442504) (lf 11745452199) (lf 11745452199)) (node (lf 123709622509781) (lf 6272640659568023879692) (lf 123709622509781) (lf 123709622509781)) (lf 3326231)) (node (node (lf 10805764245) (lf 1116998268757737512) (lf 10805764245) (lf 10805764245)) (node (lf 16711622839) (lf 1103492968776024076) (lf 16711622839) (lf 16711622839)) (node (lf 123710025212065) (lf 972878684648833046) (lf 123710025212065) (lf 123710025212065)) (lf 3277145)) (node (node (lf 4228112407) (lf 126450682773556) (lf 4228112407) (lf 4228112407)) (node (lf 46734143692867) (lf 134703329247300) (lf 46734143692867) (lf 46734143692867)) (node (lf 1957999) (lf 8781623047872106397734) (lf 1957999) (lf 1957999)) (lf 85771235688476))) (node (node (node (lf 13221798021) (lf 126453166161978) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298467) (lf 117653516124218) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531270608053633044) (lf 7305703361494888349704) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 140204310388927)) (node (node (lf 10805715085) (lf 1144000075715215388) (lf 10805715085) (lf 10805715085)) (node (lf 91882494649641645491159056) (lf 8412724220483030745172) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610379350219) (lf 828747003763834900) (lf 122610379350219) (lf 122610379350219)) (lf 3326247)) (node (node (lf 12416458889) (lf 864785690750517292) (lf 12416458889) (lf 12416458889)) (node (lf 1564735) (lf 1103478675795738646) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 7305793443383040573466) (lf 1859779) (lf 1859779)) (lf 3457381)) (node (node (lf 53330676293661) (lf 123151745351732) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 1103512763877933126) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144046262788341934) (lf 972885284000301124) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 116553870016523))) (node (node (node (lf 79174032212100) (lf 123154631229512) (lf 79174032212100) (lf 79174032212100)) (node (lf 783720904639398026) (lf 1117010363385823290) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 103367511405016791359471638) (lf 8191246156226359771144) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3449251)) (node (node (lf 14161191059) (lf 1008892084880998428) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 9371972930014716657754) (lf 3959873587) (lf 3959873587)) (node (lf 1810645) (lf 882806691967041556) (lf 1810645) (lf 1810645)) (lf 3162431)) (node (node (lf 120407194837147) (lf 1144008871808286764) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144030826654) (lf 1103478676466827296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911075) (lf 8781532972581023940640) (lf 16040911075) (lf 16040911075)) (lf 3391859)) (node (node (lf 15101075617) (lf 1026938369496236084) (lf 15101075617) (lf 15101075617)) (node (lf 48933166948361) (lf 7453115184498247565320) (lf 48933166948361) (lf 48933166948361)) (lf 2007219) (lf 3892740107))))))
set_option maxRecDepth 524288 in
private def p27439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b409e40a5811602922b9c6110ae511c6309847088db184c23644698c2611a2237c61308dd1936307864c888b02342224185811a06120c1c08d03050fd603883f49e970ed47184f4980a2388a7a3c0e91d6538060378e009e8b0b2406646e18dc209da763cec700ed3d0e140823c9e83157c01a4e8181b23a0279fc2a701b60e3416c4eed8376019c1878eec9e7b15147164f3b8a9610d21fbc07107ed3ce6296852f088e13b279bc5d10cd51c0e3a687028e531c1439446c18f2a1b0279ac08301aa0a2c02180949e6703cc0944f31811a074478a4f2f8bd60bc2793c06f1e4d3cb60e380cc9e07084c12146e38dc609e2352c53303c902e635280b880ff009400f807e8dab1b5404c46b18eda1ac235cc1f1073d1a8e03180b900c61a8c3c286b91e0604a2795c38d03c13ca60df8f129e4f16241314f25810e3b0a070c0cd01c203ac0d64f238e261a2276ec06f1db93c861d3840a9d473a8c05c4e7d855639f278fc0ef1e391c8e3cb87229e3b023c15b80cc85d70bac0664ea581723a940954f1b81de3c6603782b901993c5e11b835305b13c5607780cc9e270c3c36e4f11819e0332787c30b07113c3601c80989e133c2405c4f0b88620332784c6a30d1a01ea354c6a901713c1e031812a9e0b0d840f04f038616098234fc69f01711e662f78434848f091c12b477f8f321dfc2fb4f0180c609b401e80769dff1a343764efd81ae09bc15286dc9d6b0e3416f4e8b835e02fc06586550b960dbc2f0838b05e91b760318eb50e9a1b7412a8011000a3a2a75ac0630d221af475a4ea39d46096277dc5ef05e13a4600b80b91d2219ca372c74d0dc91c2e3c2870a9df3085414d471d8e0a1c7277bc5eb05e93bd61a688e68dab1b5405c4ef380ae0a4c10a823c8d431a8405c4ec79d8e078274dc2131d353bc603180d1012a01e4777c68d0d313bb607b812884eb0d1c13a4eeb93d20d345364ee9887a141c26c4ee78a0e2c12772c43b08b53b8e04382749dc30d4c4d946fd8f321bf276fc06301ae06cc0f081291d4e1b3a76ec58f07e93b6e2f782f49db3163c70c4e3f857209823a1c7990e8538e629c8e3f0c891e2e3c6878a8d4f1a9c05c472d8f321cb2370c6e11c720b6276bc1f907393b56310850b0cb53b4e0e783888f371e743cd8e608d5b1ab43cb868a809b03740264ed1869a23022e2c0670d4a1b6c05c85c504b51b8e05c8e910dc53b3e3ca86e09d9b150424f4ecb83ae0332764c20d0af2096a36cc7850db13b1e367868d8f0a1a32762c18d03c13a06033826f1d013b0e03280b91d4a04c2756c6e31d5a0b6a740c03b00ed1a5e3cb86968eb717dc740875a9d831e5c3714ea39d461b6275fc1f9073d3ae60338eb89d4306c40c780b9012e1b5634f87950d2919f606a828b05b50136045804d014919c636a86dd0ce219f4344871b1d413af635180b89d433a8403d47178f0a1c5a75dc6dd0e9a1c6a75cc20d04ad3ade1d3847b07d93ad603b800302513ace0288e209d6303b40664eaf8d2e3ab63cb86ea9d5702440664ea99d4a02e233cc67901713a9e3c286b89d4b1ae4751c7850d4519e633c86a48de319f43784ea1800e0f9a35ac7950d693a7e032803d01ae3a7603b8e79817239e43444e9b858a01bc18e82608d8f1db436346bb809a385a33cc6790d7604a2743ce870da93a660dc81289d2f1e5436a4e9586760e7a361c7970d851c4e3ca87129d2702e43618e918f2e1a82747c6cb03c5061e04681869d1b1aec3b686da9d1704a403b8e898d6a3a1e3ca86889d0b1b34741c7970d593a063ce877c9cff19f436e42478dba02e433e86a6847f08fc00f8246831302340c44e7d841a09520c4c101031139ee16c80b90dd239e63ca869e9cef01bc162821304c11de63d185e50d031a043bc4e7581de0bc2343c6170d0e1962739c021006608f2738c0531c2d39be04681888707185c32143818706032c1c04e6d8baa199a735c63d067604e418083348df712e472146858d0a1bea734c21d043e1832725c5031c951a0e22e87330c8a1a0c3c84e679caa1a1e343879a9ccb04e419b4e63821a05a2730c6170cb51bce3cc86f28d0f1a1c3c386449cbf03b41004e5d8c4a0f8c23e4e5b8c62183c19e864c9cb3185c3224e57842e00d272ac6230cb51bd63ce86f49ca7184c21f84c10a02047c2354e5188761172727c4f50ca11e063c085f68e5f1e3439746f98c56199a33fc67f0df20c5239ac79d0e6939361ce82ed85da0b940664e4b83ea02740d44e498bf6383a723c2c104fd391632b85e30f361e743b94e438c82390629b8e3f8f161e343aa4e3d895210e422d4e3b8926122c0854e398f2a1ba237fc7950dfd0fc603883f30c720fc271bc7191c6b1db435d4e3380e20fcc2c5c5810b16183210bc21704321832718c07107e138be315862f0a5138b60e5852a8e8f1e543a34e2b817a031c1004e298c1e18ac3264e278a8a10d2712c5ab0b4a18b43264e2380d6039c03f4e2180d601fa70fc0eb072a0bd2250c2bd0bbd126e2508603093538762a486509c3714f43284e1980e20eb41f94e1780d603a403f4e15839615142964e1380d60fca708c5fd1c1f140c3284e0d843609fa705c6430ad238263c4875d8f321d72703c5fd1c0b13ec3284e038f3a1e6a222c1090309110e22184450069380610d82bf04d137fe283843d09ad) (q (ReplayFast.packedGroup 6 0x3ff642f8dc114523ff43984a9593f227bc4fa89250a162a5280dc34d06a20d2c08686310c5e18ac2fc89a11196275c4e5836b023e272442f9019939e405e27e8650a02b217c253850b1b820d7c396839b0ea6076429c500f8aa215a26e0c439094e117254ac24f0b82370242fc43910bd26ae2a8875d0ad1196e318862f0c5618b44d5865a950b142c76a853914e71d5c3d249ab869a0d441a5810d13a6289450088d913560d040f8811f06d60e6c1cf89f3057610e41c481d710b6284442fc4a71daa117439787a090b7133427e854c8cb718b44df835b06a623cc52b834110b618b43178a7d0c562a54086861503e2047c1cd8a7306be10e422e872b1c062a1432d485b8c5a216c42f84a5201e26fc545835b06a623cc52b81f109fa0d04800497d8c6218ac4df835b06b20d4c479897d14ae404e0f8834107360e7c15d82e70712073c0e981a502ce02847104a858c5e29f43158a950bf2143c2858a85151640462788650a01f404454984b5095e29cc53e8e53201d4046252862f14fa129c5399011023e403a808c60308d61404807c9bf06b623ca806c4f90ca1402e27c8468a013111c274500781f6060a802c3410c99400e1da83f2a00315347ffc39f1f0a0e6a7fec6810bcd3fee279844108d5159e396875d0ace17cc22d4ff989ea185c2aa841109ce16d42df85050cad3fde21f846a9feb0f3c2b94ff38aaa16d27f8c4f50822139a7f7c7530a6d136e28484da9fdb1e443224feb8c2219422f8c7530eaa1cb43c5845d0be219127f4c12308dd3f9e25a845d021a06b47f2c1d90a750bae17182ea9fc7175c7ee41f78bae03320f5c1f703d603327f0c11f08d53f7e174839c90bb05740d34825904a0d3442e4fdd886603327edc43b09b93b4e1608ed29fb3019c38d87171cfe3f5e75e8fd5801a095a7e9c089084a1a7a725c5031c96033404581a89fa313d42764fcf875a38c27bac1e11eea02527e6c05b04853e260768f889f970f9c791807a9f93072c7584fc7832602527e2c61104853f0e2ac85b49f83035402280989f7f035402286d49f7b13f40d64fbb807e0fec1f38f2300f137366e88dd507fe37326e8c3fb07fa37427dcc1cd0202060a7dbc6350ccd3ed60738fb380a638827d8c1bf061e04a27d7c44709e2145c2734fad81f607140cb81829f570eb47d4c4931c61061e0c181870212139a756c283040e3ab27a0c5470ca1164e2b08f408b2316442c9860c9f4f13fc7d2c6130ca13e8e28086509f430ee41db860c8dc7021c15683470dc53e7e3a585129f3b0aec1c88eda9f370a0411f4f99840a3c0474382549db703bc76d4f9780da074c0664f958c2208fa7c9c6350a3a19a27c8ceef012d3e3e1c8837e9d1f1ad47474f8d83a60aec1c8831f06fd3e2e2e885b89e5f0af47974f2d80da3cb27c4c54504013e1e1a381bb02f13e1615d81d71e293e0e0eb8f449f03177c2ac85ba9eff0e8c1f24f7d81f204f27bdc1d300da3d127bcc1e31eef025c7bac6970d993dce24983f49ee315542dd4f6f8d5e1a627b6ce8d04b13dae3318f589d931a343578ea71d9201e27b4c03900ed3d9e0958f659d1a096a7b1c30b06853d8630786509ebf04ac35a86aa9ebb11ec0984f5b8d3e3a3a7acc2c90bbd3d5e22c81129eab198c1c443818cc60e027a9c20d1d2e0954185837e9ea313fc3284ead85463ab413b4f4f8ae20f5a799c41d0ca13c8607b81b10d321a6c75386d1025207841858f0d87160dfa783c0951d461a6277ec68d00f917de18986850bed3bc61d683d68dc3021c14182070dc13b2608984a902553aee0d08650876713ec10043b187660ec43064eb780ee3a2474c4eb58c6a14743324ea38d1a01da198c3310c0a0ce2750cebb07cd1a8e03786a29d1710ac74546e185461b8236ac0830da9091e03382469d3f019c75145c5856617123cec0d31d4119c603486708f2f06cc74f4275810e09d23cac2a71d691e360448f208f0b01a4764478388463ada3c0c0831de11df60d98f328ef701c478a477183663c1a3b7c1b31df91db60418f0c80f7018c03d407780c601da03cc06300f101f6031807c82f302140bc425580ce095204cc083013109de043827682f702140bd417d810a05f21f4c06907d10f9e03483e6812b020c04a44078112101a1f2c06907c90fb603483ec87d701a41f5425b80ce096a12bc06704ad0966033825882630194098412b80ca04aa096c065025904be032812e8253019409444098112102204bc083012d09e604382788817022420547698f1a1e0239cc78d0e7119d63c286748d5f1e14357469f8f2a1a7a337c7950cdd1d663ca87688e431e5439047578eb21d5a39dc7590e751cce3ac87328ecf1dec3b3471f8ef61c7a3afc77b0ebd19ee3ce867a8ec71e743b147058e0a1dc23a7c7050e9d1d0638287408e231c14388474d8e9a1dba3a5c76d0e951cfe3b6873e8da31db436846738f2e19ca384c7970e111b4e3cb86d28bef1e0c2fb467b8efa17da00bc67b002d19de33b80168ceb19d400b46738ce6005a337c66f002d3b1e06b80631d8d0db61a381bb055a0db273ec0671cf93a6607b80651d3138fe0378e3e9c8f023c7234f4d81d210d2713c0ed1c4d0986037826084d301bc134426580de0992131c06f04c5099e037826684ff023c13f4e0d811e3832235c61308d50fce03883f2827b) (ReplayFast.packedGroup 6 0x206627e81f9035115fe2bf860c8ffb022c00d808f005619447e2829c8d0b1a1432147b78122023c7c5479383fe153a33fc67f0f411a1634287928a9f14742a640c5818a20cc1a8834d0f6d0dfe01c80791dde1db2062c8330052030c09e902b108a20ac41d882b0052030c09e8e5310660314045808d06fe07c441f81a50352043427b854f069a1ff22a7c091011e0bfc30e834d101e207440c843b096a1174395867b0a9e16ea41dc83b109f07c41cd483b909e394c047808d107e20ec6e183451ab120fe045808d09fa07cc0d4483b907e12d44348361107520fe4378361107d213e047808d1aba37141a38dda908b022c046814902860692415c029018640ac09e8833105607c40a4902d069621ca415c029018640ac09e808b011a06940a1902d069a20aa419c029018604f481387bd205621140a18833205a218a419d0270f7a00a40618845027e043409e8e53109e20cc045808d0c3a06a427b84fd10aa215c21d84b50d05211681387bd011602340d281f1108a0d4c400502d8c5e1932815c08b011a05140a581a4a05318bc263864ca04f0d6c4005025857e086c1314e899d1204a2110c22104461832811c08705461a9a810c21304c5407e2a1852ea03b019c102866ea03710941d3857907d9406607b885ea02b0224211869ea027035406d8bf2a003073c0c146598c3e1962075c0eb1fff072406642ef8bde0e541774ffd81d63d5e0e580cc9d530adc752c28f1ccf085413f479b8f361e1a704c56d1c12190a717c06d1c5d39162f286810f1d38be038849a99f30a941548cf89457135420549a180923d5a4bec08f0582033229fc3ff08b214fc03c46ad81e603dc643453f8d5a044a0d0c53f03420802460c6730d15217e0328ea490b7017c2b882428fe7017c01a47a58ab618ec30642778546081c14182768f4701fc131479f839a040409e477989060fd23b9c1b31d5204ba2f8c1cf05820dfa17bc5f10a6d0bbe17b80c105dd1da61b58e668cb7140c05181ac8aef18ac318865b0aee0d441a6834f0ed21dcc3f988d5202625a23b9c34d06a20d2c2fc901911951da631586310cb615dc1a58351069a0d3c3b4862f0c5a17e43b989cb11962684285836b1daa1e943ab86510a023ff44e44773869e0d341a883410ee61de445f477386820d2c1a8834d069e1da480988d911a2231c285836b1daa1e8c3d286810eae1dcc1cf81d90a7212b44664773859a0ba43cf88da8ed3275c4b7901311bd15de32d86310c5615dc42d835b06b21dcc3b488f9202625fa42dc62b0c62196c2bb87f3138a1da44dd47f3868213340ff816b07360e7c0e987b385760e223b9c5770cb618c4315835b0ee6404c3d988ee8ee70d641ad83410fe61fdc71788c103fe3ffc42d47698aee0d0432d86310c561da41ad83590ee623043bcc1f107360e7c15d8389039e140c0d347738ed20d6c2bb83410c5a196c4be86310c5e18ac80988eb0a161dcc1cf839903b20d7c76a87a50eae14e425688e68ee7238417482e111ea22e413385c1049e12846d747698aee0d04316865b12fa18bc30a89b70a163d643b488c906ba2574515839905d2217c4e087730b821de2515c8c906ba2574285835f1daa1e8c3d286810eae217c1cf81d90a7212b44d9485f859a0ba44e0879f8b8217923b4c50b03e20e6c1af8ed50f4a1d5c3cf45778c6218bc31585f91c8a15dc1ab8353119226dc4cf83670ed226ec2858ed50f4a1d5c328879f8a023ff44da47698aee0d4c1ab879f119115de315865b1c8a26c42bb885f14a515de1ad88e50c6228ac17d862f149e18b44be86150bf2142c2bb86570f4a1d5c80086508aef18bc527850b0c2a18042fc85bf0b6a1944202850109ee29345288439094e37fc3a287390aee1da2800c501149a3ff6253853690bf26c41ad88e50f3f17e480b47799c06195a32dc62b0ef21e7c722810d0c6218bc2fc865b136e267c4d8836706ae232408f8651136a13f442f89ba8cb718ac3bc879f1c8a196c08686310c5e18542fc835b06a623945158a4f023e0bec5268651087213dc27e8a5114a6141c6e084a70e56380c39a867b0cae15de2bb847c9c8b296c1a989c49c5f26ec54ac35912f11e7e3cf81f106820e6c318862b073e0aec1c481d3017e04743248e2102dd1e7e1a08779021a18bc31585f90f3e0d6c47588f90f6623bc285901511d2132c47384ad0ca213cc7178dec8f670d04318862b0f651e7e1a08779021a18c4317862b138a26dc3cf89b5202a26ec3d9c1ff07360e7c15d838903ae07fc32484fb0a991e7e2fc8f508ef3196c318862f0c5618543008351069a406c1a08779023e132c46f87b711a2231c3d9836b05fe2a5446a850b1daa1e7c3a18f5909e6234c21e8dff0efe10142a888d70b6a167c2df8e4511b53d662fc8650952b07fc27c90008ef3406c1a0834f069a0d4408686310c5e18ac3bc88bf11be234446388cf06d6217c46a84cd03fe0e6c1cf82bb05ce0e240e989af82de25960278e208ef3196c80d8341069e0d3408686310c5e18ac30a81f107360e7c1af82bb059a0e240eb885b12ca0ba480e8779134a26bc42f89a68ef318ac317834d069e0d7c3bc896592d225944b1885f12dd1de616682bb06be18c4317862b0c5a18541748f5904ce2a54503877914052a5630a901d1ffa2a5280eca1714261de62e087790cb1))) (q (q (ReplayFast.packedGroup 6 0x1bc2f7876b180e0fec6a0476b80d601c44398ce7017a10d42f785e1018e01bc0368061187a37746f08da51a7635cc21485790a5e0acc06b81b30ca6172c3b587050db23f543544c3d80e201bc036806107f600fc6d38d3d1aea372415980d7036601dc344868b0d223f4c34b86f11bca0b7c20b81df012e33423eec4a509822fcc1fd80bd00de10d43ee85ef187a32b46a0cda51a6709bc6e34cad804e00647a74c3d9b1a36523eec25305ef1fa417b87dc984f415c00783ec97e711cc05e807100da34f46ba843501ae2fcc6ad80f70ee238d43478c0700ee00e401f8cd108363772603c07100de369c2f7905e97e701c45e0886d00e22f047274bf18ae2416a44fc0830072025c34c86950d1a3a9c34f8077049a04a241ac1931069224e4498d55032232da449c193031a32b2448c4f510d9220630b865690fb10442da487b861e0ac43b948778af2172a438c1b9203121b606380231c1e0612433c6351105211e41b8c0917da063c6034837906e2fcc0c88c28906f064c0c68bf0906b025c7b7811290170acc1528c6f0bd6316a3f3c015000a3f2a3f2c4391cb91f3e174839e8eb70d34423462f9142167441e45f785f61d6a21bc3a31f750ce61198c3c84a70ce444f88371bae0cfc12987cf0fce309c3f288350c5e36ec440843710e61be41af8867110620e4449880b1122189c2a882fb0bed219e063852b0882221c43b84ad111920d6317860f018e01c4036849f1c9e14aa411c823094e12cc43d482390fa12a444c47e58f9e1f9c6138019004a090c411845300de009c00c83d70fca12cc40d88a704660f046c2482390da12cc433481f895a12cc3f088830fb91f9e44087e7103e0d4c438481f849e0d4c41a47e78ff2093c4114253913e0cfc41b83391bae094a3e8c26b04da318a129c0c900de01ac00c80251a8217842cf824304a631446c38edb0bd200f440f8da11b7e09c406c82a91bb201da129c019004a18bc6a0859f0486167412987d104da35323e8c06b188a09bc69942538bc2032403887d10fce094c2f48c831db636f46cc8dd4990701c40358c830af231f26ccc019004a090c03880d91b7a366440f8f011bb33bfc16d4dbd8fb2009c00c83fb0af20f8c6fd87e111060f5a6ddc0c700e201b42978def0a593536037806b18a2032400c80251db6309c631824304d63112699c0c90032009476d8c270486364a613c0bd184d1d6e2a8900f0c4e1d6a441c07100da10fc24f462f818e18bc4414c278b3e10d2440c0bd0b3a10d241bc89f06820ce441b806f1b7a37b461380c911020ce403888371bfa37b46a0859d0fb20f8c3f3488184de3b6c6ec4837867237b4613889f00e201bc0368dbb1a6635341fe833f1a821f6441b859d1101375e1a0889e9b77227c1a08ded08f20ce46138dbb0fc612b43ec4dbb80de01c46dd80c904de3b6c6eb4c2780e201b40358c81184e11e463f4ded913e0d04036833900e2126c458c86b06a6204244fc3391162227a6a0c0bd0869227e0368071093601bc6f68de91a8236b423c864d0c5a18c441ec89f107a093c3f04def888e127a458c0c70c9a40b4441c62b0a5d0ce6263864b0672031c037852f1b5a0ce444180c70a5e192c03888731bd215e46f748838c960ce406384cb098e14bc05e8027003210d42ce859f1106224c45883d70782378282cc72d08c11f5e20c86508f9f1f5c1a987ce9def032405e8ef69b2f13dc3284d9580de01ac6248d9d04e2360a6c6c26f04da3632440c24f11050ce631584a50996131c325833920b11f961a98804867302f421a905d0c5616742cf87e520b6009c00c83d700d6365c19c8883112622c41e08c6504da365219cc02700320f5c12783391101365e038806b18ce09b46cb43398af201c4037806d00d6339c1f18663067220f23f2c02700320f5c03887e10fb21f743f387e507c60f046ee505f80e201ac633826f1b912206037806d10f621dc43e88831102189421c824f0aa220dc19b82f90efe3fba82ec0bd00e201bc03580270032369c62484350bde167c6ce83d71b4a416c1fd8d8304e21f6282dc019004a090a3a8c5370e6a1d4282cc66510e702f44395057854a3f6282ac2a5048d19c63388256a0a713dc0d6505187460fe41f2504f840a4136159825688db0084013802d0066110c236504b8ab216f2824c58f2041411e31b8666a08b0aa406a8ebca087138c73750419cd2098281fc4070b8e1d34393503d89aa05f281dc1b901ee04c281cc2ab04b540de1ea805b0ae540d61a989c0a06706a47de80fb1cdd40c6036806b03fe05a240fd0310fca08bc40f5031846a08c43e7402b80de098c01580cca05f1754815c6330cc9409e21f85f58c7a1832184c5f5061139b631b83750cd1378e0e4897c9bb70f042b34dc58822107a6e1c55504f616da26bc50909ad3576051829a9ab30b342f24ce79bc631bc1fd8dea900331246d283fb1b4d1fde08683088fe31fc440087f699bf18cc73648738bd210d2261c4c320591fc61a787f090df07fc1cf48638122023c7b8808b005a006c431486999ce337c0c78c92905713c4415486387ae107a3f8c34d0fe1215e045801b011e00ac121829c90ab022c047829a908b022c04782e9053520fe045808d0a02047c0d548198116023440c480186b2200241dc4251067172c3a686a690570244046851909d5) (ReplayFast.packedGroup 6 0x12e4451833f0c5d0ea603583a9181e304e5868650981f0ea460783fb19fe1942607c0c900e201b40358d0102d230361ca8eda8983308461b84770a6a22621d4c06b07521304605cb1b0ca1130605e807100da01ac2f7843518162f042604c0b80da01ac1fd83fd114e130670e816e8753084428280bd02aa15343cc42f797b60ffc5e7421185ee13ec1d484c1042222ca5f9c20d048d22ce1fd83fd11531944453c02717a51dae1558eb889830ea4108807109820bdc3b58bdb1c3520ee1368f988a7b009c32844c187520ffc17b82110ed614f42608071104f2f3c32844c185ee08441d484c10ed5206e25884a911291dae0388dfd17ba0ffc3eb8df88dab1e6c1c143a985ee08441d4876b1036386a1f0c2a5040a0a2c36a809907c21a6436c8256903701c40358b2516420fe458f47e384d641523b5c2f704220ea4260ce1b004f009c00c86130c220f5a1d4c07100d6320463f83f918f210640358b270ca1084617b821100d60ea42a0815d18d90ea617b821107520fec038854109810ea617b82110a820ea2260c15d1bd10ea62a384c90751118e6fa8f9d1ba50ea61d4815d1bc10ea601380191fd60f5a188c5411bc10bde17b825311561dac18884a5075222a41f18619113219043c4872d0fc60fec25284c108c51f8e188821102ba0bdc1d488a90ed601bc0358c490af221cc637446388c222321d4c2f704221dac18883a9017a01bc0358463189210d42f7859918b61f8c135905b187d118e108815d06210ea605e802700320ea423383d70b3210d21d4c3fb017a10d403787e302ba36942f78d3286230ea417b8253115602f4037806b111a12dc2318c51062231dc1e0881b114d0c4617b82531156223425b83bd0622191a40dc43510e6166464188a888c70bdc12988ab111a12dc3b587c7017a32b421a806f08c51f1e1fd80bd00de36cc21a85ef075637423b5c2f704a622ac10880bd00e201bc03583a9111a12dc3b58c7d1b7210d42f783ab1ba91dae129807100d60574267815717e6319a231cd990fc50ea617b8211023e1f1c1ad881a862341643c4421180d601c41088d1700da0c4417b821100d601c4608806f19ea02f421a85ef075633ea108c21107f60ea467943ab84de1f8a1d4c21107f60ff41d48cff00de01b40308d1d19ee3374687854b0a8e33b406b84130756346c6728421074e21b426884e70816118c3928cad0d1a3c0467743ab81ee06cc06b84130836346c64f8421031e227a1d4c06b00da0c462a0854502d1084617b806b182e1dac1888211181d0c46036806b0a8a13140b4421188e601ac0378c0b00e201b44398883183230242bc8163115218e42cb8607093d083e108820f0cf50c362bc82b31d7a1c5c1f6801307560ea47618311061a190433d87868ed701ac60b806d180a303c17b876b1812058c60a84790a8a22623b5c06b182e01b40ec81690a8201ac60b82f7018e094c3d788990a5e14ac26783e3088213cc454846f0ca601b40358c05036601bc60580bd00c210d42f085d50826106c60c8c1317da0acc069883a85ef031c05e807100de01b403580610a661dac129882705ee30446078c05182e305421a8163181206cc45984cf0a5613fc268844108de104c20d8c1317da022421083a70816034c2f788730e52303467c86a8916714cc239888380da01ac60281b3017a10d40378c0b00e2304403085ef10e6303460c8cf901b610a42bc886707da003c009885e90cf1c6438b8e351d7a002c09542f7904e14cc3b5807100d60bdc633815d18f9209e29982530ed6031c038806f00da01ac25284b9096612b46c28895114622cc24d8867110614b431e8ffb10820bdc626824f0fd10bde129882704a61dac17b80bd00de01ac61d8c49187e10d44398c6f0af235342cc905a9877057417b876b00d6311405e843500de31441298019004a21cc1218c830b32353217bc76b04a60bdc413806b187631ac0ab8c32987705740aa8c3a8f57008c00c84ff0a06049217bc0bd0ed610d443985ef05ee0574037806d00d6312460e8c6f18b608140d984290af209ac06d87ab20a90bde05e876b086a17bc1298fa705ee12e4259889485ef01bc0358c5118c609ac17b4d0b8b5616a42a985728ed71dac6a0815d1a153446042879c9a1734441fe8d0b1b2936f639186d69b770ac47894d95817a10d468883fd07f63504129806f004a36f44598d951b7e36ec6ebc5711f9936fe4398dfa9b7b01bc01285991f9a36ee3f48d999b3209b413885ef1b4136666c3826f0bde364a6cac3fd07f601bc2bc8ba90fae36ca688cd4104a63444413c4b90966225408f882706b61f32688c253017a01c40378db9086a17bc6888dd49b0b12e425984ad1146225431c88829a9b342c4594d4184a602f46a084351a9a129425c84b3095a22544518d5b89fe3fda6aac41719313536037807119ea17bc67d8d1184de34426a0c3fb19e733fc6794d118fd2342e720864699ff009c00c86130c220f5c5a84cf390e61f5c6888cf319a2342a679c06f19e615e41598429017a10d42f083a7207d334620a86508fbb00e474e476b80e21dac6808b4f07f61f5c67f476b8ed6055c03887dd178a379c1fd87d71bbd1f760388253018e12e41fe84b3095a0ffc6f4889511463774209841910ce3eb479c476b80da01ac0b787dd04a6133c23380bd086a)) (q (ReplayFast.packedGroup 6 0x140c27a8419030a224c3d487c1104e0efc41a8699182617bc666826f0f6120d606b803b00e201b4030868d00ee3a0441a85ef1a6d20d675380f30efa092c33a48278192031c038806d19aa350c6af8c1301e63c8434c8df11d4e3ec23e2c10d00e201b4308864f004e2d945e78b3d035a03cc0c9883507821f223d7c0bd086a01c403680610836105c20e86510c26183c5b28bcf17b20ffc0448bdb099e17bc2f4847317662f7c2128c3a8e6b0c34038821100de2e9439a8f3319891cd6036807100de34c40798ba501ae00ec0c98c13106a1a6434d84531d4e3b2436887711b72078c23984cf04a6141c3288e4f0a061f1223fc30d04222254367847f0f5e1a3406b803b00e201bc03687351a622e940798ec91e8236e239ac0d700d604340368f010e6a3d040b4473580e200640128fc5172911fe186821100761b3434b810d00e201bc036806b00c23ef441387a902d2129426484c5099a1f043e187cd0872186c320878f0f0e1c7c39a840108fe0efc0798c130ce6083c66248958a660c3406b81e3104f031c0c5802300e2084418687af11260614278819300e22cf432847af831a062c03880c7004613ec20d87af030a209c20b84fb00e20ffc70285fd17b6150427347af80e22ddc328430d80e201ac1088c67061a225463e8bfd0a8e1eba5fec06b00e201b4610821118ce0c346088c37036603cc09586bd0de21adc0358071186e02f421a85e1181e309c020804917fa106c6394c278d2e01ac038806d184203cc0378c4d00c2304c5fe841b18e6105c6138c7b18ae0e9460b4c27817a0064052828100de01c40358c4d184e0a446208c5f04d60a9406d82da9827064c6094c27817a006414980a4982f021c1068672982b0104609c0d3012d3046038806b112a058c63e4895818e02f444a84b3096e303c60887af09f608041a088aa982301ac03684a51cc5303e28187af80e201ac3d7489580d601c40868895181e2ff45908f32981f01ac038806d184203cc6088c2d03723d7c6074c11818e008c7374895894a01c40368ffb110e126c282851704a6223644684b91129303e02081910225302e35786c49813064c7bc4c058082034c41a47af96421942186c21100d601c41868b21021a3d043d7888380d61f8603681688f5f01ac038806d184215142a58c7f08ee31f2186c47300d601c40368c2118ce2c841868c7d0c963d4426743a98c0e11ba186c477095a12c412988aa842301c4035821107520c343d787e111060574608488380da01ac0b1815d180a302423d88828fc31ebc05e8435061a1304108807100de01b403580611636319c6248c1d18ca109c0e0847b074621cc2f78ce718b615e41f6871d0fc23ccc5fc47e181060a9406a86a88f5f0c341d4806b0f5e2c6c7a047af8752151c1d4830d0ca201ac0ae8b0c8f5b17a42ef430d875201c4037830d0f5a369c0ae8cf48f5b0c341d480710f5a151c3d78bc10ca11ebe2a3807102ba2d4c32847ad861a0ea43d687af00e2058c0ae8cea8f5f0c341d480711a02055c6ba47ad817a10d42f087ad007e0c341d4821100e201840ec80d7036e1f8460388730bde01dc6f58c3d0d1210ac15987af0d3d1f860db80d7017a10d4038806102ba1f8443985ef1a3233ec215826f00ee1a2480a869f1a26020c6aa48a9861e1dba450c6390945206e14580988f5b0c3426083a900e237740ae8d088f3b0a943ce430d87f6084421384c1075202f4038806f00d6018440d81c108f622a46d2830d086a21cc2f78ce71b8e15e406c826f184e30ea186c06f1b4a11ec0e08427094a0184216854b1ae6131426680d711421eb460b88a3061a391432348a987520fec0ae8cff1c0a33ca40dc06d1a76057466b47e180de01c467a82a505620acc67d8d071a320e4477b44c1883214f21d5c60b0c0a128a1d4c3a90756130420c807100d61eac63383ff1bb91eae1fe83f918c913061d583a900e201ac6358de708320fec6ef43ab875213ec1d543e18c3619121d5c3a904221414717806d00d6106427f850307c213041d58169068238aa260c07100d6305468a83fb1a190f863d583a88757208c40d888687530ea4108806d00c200942608c0f075622a41fd83fd114e302c3f08cdb1a72351c06c826f1bae38746958d27007a106c0db83e119491f8610888a9075213041fd83fd181611ec2828e2f0a7a1f846e84c0b80de14f46d948a9898201c403788a91b720ffc29e8db0915308441d484c1181e0eac038806d00c200944548b651a96336469b83ff01b209bc1528d431bae38746948d25082600f40db8d4900ee405434448a9875201c44548bb30ca122a6260826f04220ea460783ab0a0a38bc6058071182634521d5c5051c5e01c41d588a917b61942454c5051c5e0eac1fd88a89877036413782a50d3e217c344800300ed18be344807687570ff431783fd00e201bc0368477095a34dc1d58d308c5f01c403788990c5e14d467a81551ad5303e2608071075208442828e2f00de01b46078de71a7e36ac6e58c1788f61f8613787e0981f01c410885051c5e01bc03683fd1a7a369c82f8c0b88ee1f82260c06b1816303c10885051c5e01bc0358c17187605542608475113218bc29a8c2e898301c4036806b098130ee0358c19964a194260bc211181e1414609c1550a99303e0358c128c5f02f421a88990bc2) (ReplayFast.packedGroup 6 0x6cc264846b01b62c6439a44c980de01ac3288b17054a2c62238c06b16261cd2235c42110be11cc23d8253099e184c39a446388c601bc03585411e822c9c5898b1716322c440e0847b01b60a9480c446380de01ac20e86510c26183c5898b1716322c4426781b301b60a94239901887bb0f74044806b083a105c591865087bb0224041806b161633445ff43b38d6e0ecc35043db861617c2126c0f310be1a7c23986ab04990ece1ef812a84970ce4059830c8417034c7ba42099c6e0fb2059c0bd0c9617bc21a85ab0a8e3faa00cc339061a058c17b83fb003202cc20d8b831e6502ce00c82f707f60ce4186816300de02cc2608d688167006417b83fb06720c340b180bd016613045c185c68167006419c830d02c60bdc10882090166034406c8cb08167104c0b1820b007603cc0308cb101662fc46b0420b807603cc7408689041632e45f88089074e4074657420b81e63a0434486b51f621a2c34b803b00c2008c0598097031606445f88d632002353a104c01905ee0fec1088339061a058c07980bd1ade192c740826f054a1a2435a87590fd20c447d886d51afa35dc3f585410cc610d46bf85e1085221da00cc2f707f6084401d833901e602f403080d7036600642a384350832107420a83db049617bc6658dcf0326108444f401985ee0fec1088339061a02f403082090496082c21a80190bde106c1d94019817a10d4030824b01ae0fec01d80f30a7a17bc665801901663642105c1b301ae00ec07980c90a66150426483dd041610b4604846306223ec46698f9d199d118e06b80c9017a3a9c71a86cf0d1e0794780838b05ea32b465e420b836603cc1058ea70d9e078c0f2819307163b6c66543dd8a6606cc06b80c9017a106c1058ea70d9e07941c5842d05ea0ece5d8865084170c447d884628413035c17b83fb042200ec19c846b0992131426683b30672150429981b3042203cc17b806f0412330c6da81931d1e0c42104c3390a8214cc0d984a5042203cc17b806f00c2104c1ee8cad1812331c6648cbb08420e9c23d831111461adc35f86470e4619cc38e87890816082c104878309a618643bf446b8366035c01d83b30a7a0f6a1eec0830112331a1edc0bd086a01bc0308cc310e617bc0418c131b6e367c34a842905521a7a1d9c06f08362e8c328424d87ba044a125c1b301ae03cc740826f054a1a2434686b51d2e1dc41f183df1fad00660c9808301ae00ec0308019004a0ecc03b824b0d6e1a5c7a18094849706cc06b803b01e61df43b8824d04960f6c1ef8e9087bb114c26743b3832606cc06b803b0d161a3c34b86d1012a0d540f040b3810608140598f0107b62302059c20504da020c0688f010d121ad474b901d02560f74059825686730844086806d00d605a41d9854905ee22cc19c43b385ee0c3423583b30a0a11ec71788a3068222c21d9c2f708d60ce4108830d021a01b4035816904a60ff41fd88a70ca201bc1d9841907260cec6d98df3061e2102235c2f706720ff41fd88a708d61f5c3e3446b85ee0ce41fe86470f221d5c108810d00da01ac7f28168867308443d582f708f20c3408687af0672151481881f31c5e21ac1ab87c2867302f4037806b0032009421a87b11046226444384b909fe11ac45184710c060cfc2ce83cf1022090c40f883d067222723d8c07100da126c6ad850504a6223425984b711551ebe08688828f570844086806d00d605a40358b2500de314418682110f560e4c6388651061e0cec0f884ff10721ee408787f88f5701ac1d98c18861b01ac1868b1b1e662fe466882f700d60c346348421011208442608c6507461eac635806d183a01bc6248b1b017a018412887a91866152c21a880b0bde1cd462d8c2b01aa06e435047a98e46101a128c041010603cc0d98c1301a61a6434a8ea70cea1a7c1288128861b084418682f707f60ff405e806f0982377c5df8da51d02371c2e3c5ef077f3d0421a430d89820c32188c1c108f604aa186c6890d6a0bdc1fd83fd042201b46ef8d3b01e60c342a583111ae611ec3b8430d85ee0fec0378da50d121d6405e807100d610d443985e10bde339c6e384290af20aa42e342f7842202f4038806f061a0efc17b8bc11b4e1ebc2a5843510e6178460385ef1bd6372415480d91d021a4437882df07161ea23d7c21100da0bdc035810d02d90bde26082f688ff0a2c04a42f7877e0c3423f82f7072601c4037806d02c6373406c87b107fe350c6d887af1be11ec606c807100de01b46a58db91bee1ebe13782a51e510bde038816305ee1ea61d9865088ff0e540648eda8767031c05e850307650efe186821100e211fc6ba83bf1ae21ea40388b851e651ea6038803b196e03443d487af0d32025a3d7c07100da3494079806f1ad63a9c7d88f9d1af11ea603880c70046062c3d743bf842201c423f830d018e008c1df818b0f521ebe0c188928f530844186847f00e20efc0c5806f1ad63a0434886f1054a09bc06c80bd00320294140835705b10efe038806d1a4a03cc0378d6b1d021a243458e830d2e036401d806102261ea46bd83bf012e305c65b8d6d1de6359480e8089082e36023d4c0710836025c65b473b8c3611f439d8fec88ff11fc0d9806d00e206c4690806d00e22d9439ac8910ca111fe186821101ae00ec06380bd00e2008c23f84350e6a1ebc3e2865109fe)))) (q (q (ReplayFast.packedGroup 6 0x233a626c2331241312e00f8e3e988f180c3344c438ec61e1a620c5510c32382a61ec4b5142130de3ab8c36987312dc25a88fe986f142c29b4c358c561992619c6190c85230e1ac88c28f43180c274478b8f161e82618c43b08722baa617cc2b185b0d6c1a687ba98571ed41a887fe985318e42cb4c2790d60d6c77a4c2586a22332611c50b15d521b6611886c87a313fc1e88fe898470d4c1a68a4a94b30d3452c4c218e863fba60fc34b137d30764dd89cf8696273a60dc34d14e930661a9834d14a5296e1a68a5a94a30d4c1a68a50939b26e41a589cc982f07c41ce4aad86a62ab260ac4490069234e25a88d30c8d304e0f380cc91a7140c3c487910e5a1d5c7f3476186a2234a399c7330ec13046319859691cb23943d0478b8f163962607c5c10d0d30260e681010309301e076843498071e2432146578c3e170432b4c01868207b41cd4ab5895e12e455a4bff8876135a460c8c1095227f25fec44b0c192fee1e08bf98ace1e225fbc1cf03d206a25fac2e7053d2fc602d829e96ef2ddc5f7c34d06a629325bbc9b516230d2c4e44b0b86962712569c2eb053d1e6e3cd864495870f0471e4a9187a6271e11d8572938333f468286551a0523963c583828cb3170432c48d786b623ba3b9c0650ee5201600c8804919712cc25a8900918b12cc25a8ad290e7225443948c18966129c4ed48bd869a29fa45bc9c106a2236a45ac62b0cd122ce07d8124916312cc25a84a7158522ae0e282009147228c453c35b069a23ba451c9bb113f0d4446a489d91320d341ad88e89133233c1a889b4912b0d4c1ad834d11c922464de835111ad21ce4438872911b12d42538a04910f0d5c1a588c891070d0c5e24877896612d44f3487391960d444d8486d938e0d2c4d9486b919a0d444d94863884a40fa420c4fd20651da631187688dc706ec37143dd81b60f72126c0d3049920f604190449073035c0f140dd8116037240dc043103520de0de903c906b13d46e248278c26409a0d0c1cb034103ae15d80ea8f2713143c948238396407a40fc0ef1df520460208fc684eb0ab413a479581b61e523c6c4210f191e1615787848f0300e43c047ab843a1eaa186c1d1061900960e880249017010460947f989f6218a3f5c1cb1f111db6068876c8a7b074429e47e9868240a23f3c2bf1c191f8e2bc86708f9b0b0c06647cb89063f3a3e4c353069a210a3e3c78b0c851f1610982608f8708cc2b446218c42195a3e0c375208d1ee6412859b10411ec615c82668f5f00bc00e82428f570c64132479d842609923c1c0d90ce11dfe74380768efb0e8c1f447599efa05c239ac2831e7d19c63f386708b8f075c331852c8a93083481c454780b604921efc03907bd14f6084904281bb01ac06e8f4489a73a3409744c9840a0ac412a44c1842a0902251c55d006911fe1a68a9088e3161c1f943df81a23c1a186c4e50a590bde2af840f0b69084610882f7117e08cc46242f7845e08c446b4211916a22f411a88b6816700ec06c807680c30ae413140278af2413200cc06d05ee0064013806107fa0fec2608d4680c301b40358c2507f2130460f402780da01ac00c830d05ee009c0308163183501861fd847100da058c20c8d22804f006418682f704220f7c01d83fb004e11fc328802700da01bc03084f510da106420a8d2f1946347c6a280b3010610843ce8d3488ff1074238c3fb004e19421efc211003201b403583df17de010417b8c130d2a1c842388419082a307c61183a30842101a238c06b00da2c3c328446b8a0606b21efc01900d601b45878f3287bb064c23f402780da009c5b143b389fe11ba19cc5fd0bf2128a129c199030909463088e04849b0104604424b840a1f8a00cc4c10031083e04b818b200103262a084d10a55009627281848033006419c830d02c6084407982f700de01ac030824b07ba009406481b3041e105c1268c4b18ba2fec15280db0326305434b83b2849b105c0d980f300d601841d1804907be1414129824d016e02b421483b30d2e304c4398c02849b105c035824d16163342126c1b300de01ac030819301a609441268c47055221cc62a43df80920e8c037806b00c211ac23d83df18020944629446b836603cc037806b02561adc34b8c1317ea2fdc60082a5084e115a231c4a3099d083e0b183dd019203cc2998541041e0e8c02481b300d6105c23180ad084e3024600446380de01ac0308463188e09445fb4463836603cc037806b01b630245fa84711801083e0d9806f00d6312c62e8c79054a036c23d842710bd03260358b1319a1009617b833900320f74125830d02c6084407980c900de01ac0308025041e30e46278c7518c206cc1d1804901b60a941d986970ce6305c1028c59188609fc14082931f8e2ffa22bc1b301b6217a107c2f7074e1084186833900320f741258163042202f40358463099210d420f846b0c9e140c27a84ff009221b441b87c108ae0f043e484d3041e131c129847b0f85083e0d980190672129410880f300de01ac03084cf0f9a11cc2cc864702561f2c3c386b70c321a5c3398c13041e2fd2269c06b106e01bc0308c2f186230a480982a50c9606e412644c98a8e107a235c06f00d601846258c3504a22fea231c42101e601bc035846308d615047a08b2716262c5c58c8471838211ec06d82a510bd11ae035841d08e2) (q (ReplayFast.packedGroup 6 0x1b4c3768f169b8f173c7e14d53811e0b0c7584cb58c9e069a653c19319512dbe0c9818d194d0cce30183328fc710a43f14b2f9a0e19a20c8c19116de064c5974191832206345984cab995606440c68cb4995732ac0c98d5299c7338c64c4dc59c6200847104d19892604f40188e3099c733ac0c78ce2996710a41d183f91a3132a6659818d195132fe16e82df050609ac65f4d518322354248fc959125a08d448f4dbf845e08c450e4d7f807a35fa6dcc26f1a2936de01c80949b6b03dc0954db39dea23326d8c4f91f4905ee07b817a9b3f088413f4187839e061a6ccc21b1e4d36561108e469b233bfc16c4d8d8c7e16aa6c2c5830c193606187812e9aff09c403b4d7d88f212ea6bdc3a708420f9a6bcc03900f135de082813c9aeb07440c146e19922322c3708c8e9ae707542964d7184360afc1304d6f81ce0ae417a4d6d876a0fda6b5cfd907ce35a60078015048d359621585369ac710447e844e989e214642744d61858e099a6afc2cd0bcd356e09c816e9ab3141c29c424580be09123c5c4af0f151816305860509393556288817b0d861d226a7c4311d9535360f68373072d352e19d81f1072d319e3c7868118cd1e0e26a8d5688bf0a943c143078eba1cb42b6830708bd19fe311867f1ca935261d2804b0ced351e0318f089a8b00ec07a818d01ae05ec67e80788f571eac1fb8c7700660c8c1324d43838211dc66d4d41884e414269fc0e900d63b2a69ec08f057e033269dc421074e0f9269cc0f5036205ea111c27f044616d269bc535036e20e269ac101004914fe01d853e9a6707047ae4d3187460fe422c83c29a5f15542db4d2b8ba216da694c0d900f5349e19d83369a4b10a41028d189a4710142da4d218a023f82402c43908f91d6e40280190eb5347e3408d588eef1ddc2f243a9875215ca65dc59519750f7602083dc910f028c65740dd83ae037240dc353110d068606a881a81bf037c0d0481181a6204268ec2b51d1521ee033887a8cf3019433c4d1b85563d4a433c06510cd34662bc8ea1004d345e0d98cda9a2b1b6c3478077000a095a438c08510e1344e17382e10199343e2df85e29a1b199c334839b0732342615e8ffc9a0f0de41bb80cc97eb142472a409b81362fd2682c08b0122107a65ec993197933fe3018605021533f6361868a98c307e47de4a4183ae0e1251bca3714812bee1818e6e95db31845768afa99f70d344ee444988920eea67cccf510ed33de2aa857298e718f46394bff93de3b945044af195e22ffa67ac34d198d33ce1a5895c99df173c2db4bfd8c722ff21d7c091075d17d622385f499db3ce42754ce7856e0af42db4ce5839e39ba1d7c3af0069331e6638a63096e29c2663c4b5198d330e1ac8cc299bb09b47634cdb81e604aa66cc2e9053d335e06b81e099ab0cec1c44b0b869e25a24ebc9d706a62c2a55ac5011fd528de55a84b9146d31ae6358dcb04de36aa669c0bf0a61333e0cc819b02e133363088e0e999711ec4384a3d83ae14b251dc17f09d128de51b8a3b096a28f2664c63b1326183261fc03b00f1296e07981b310bd293652d8c3f1b1a360a4e4c9c9069a2932663c4b914b933164f7834d14e132f631e8bfc9333261425a898093270c0465e4987930e2664259899299870d344bc4cb9888e32b252dccb914b532f618180348fb300643ec4cbb858e098a61dc06718752bb62858aec997309c41358c4883cf05fc0f381a698b718f422583030c192ba61a98a9695af29ac56ac34d13cd2aee0d681ab03ce39ba558c50511c92a8656a8c5b15ad2a6e54b835310ed2a6631e8e64866304e419843338c160cca520cabb14812a5e54b8a9b154212cc5584a97952e12dc25a8a9895ab2b5457484b31611316e25b84b515a1296e6ce8d8d18b5275e52d89d6996f03f407f860c9963072c2974c1383de304a657c503083d32b627b84e685fb0bf417d8a308dc708343714ca583d6033404d8840944b190c1c18a2492730d3449c48e591ca2202651c35315390e1e06080bf070d320e1d683f6931710bc066455b85da0e7a251c55b09451e6e30b879a8f171e2c76a492f895e12d44c54921925e0d644904c818e421a523a5c0b90e96144262fc173034d3136626835918bd3136626896e98ff140c7b04c7d8b7e1be263dc1430292069a63cc03308a131de7d083f68e671ccc2b64c7585a61792639c4490c1931c6741871495e31d143978ee490bb058c42e4ae38b7e199256bcae309722af2567c35913192aee52284b314792a5e54b8a9e944b1864512487790ee279c50a84b313ed21de55d88770972276255dc9df096e27ba54bc4b9152d2ad651f84b7147522c656788b1156a2aea567cad715e22b3a56bcad715c212c455b4af1895612dc5604acf959e12a45784abb95b612b455d4a498c2e187430c8a48984312bc4ed4a0d9dd2141c61049fb93f628342838a0693f7142c28489fa98df07240d34c6d82263a140f147c783ea0e72310c50f0c411dde3e3877698d3143c4404c678b82178a11ec217047913760b984dc98471424611491d846a08cc48e4c658c7615743064c63846a08cc48f4c618a1e14245784aef8a1e2bba62fc231125d2556117895498bb13cc220805f00b611ba4a7c235129d31667208e5898af12cc1e0845a98ab017c1eb4c53993211ec64f494f845e253a627c96306ba) (ReplayFast.packedGroup 6 0x7bc6fd8315022e03643cc8bac822f062c04d8149028e2c6c01d84a50a7e01e407a868b16e63a0c667811716720d643c043158c22183c309887715720c544a045eb96361844307861307fa0ffc2d385ab17822efc3bf85ef1de23b6402f8a4c8a9f026c0a48dfb0c22183c30984590a9e17ac25b887716060c544ab45eb8c1e184c43b8945062a2b322a7c1490c22183c30984b3096a21dc4628947062b08cc6f941918136071c6fd8e5e81c324a4507823112d1026e04d80e1021a12940c88169062a183c09c8a0508ab12dc4ed4315894a04340c8816902e2193c06283150a9a075468c864f15b2153218ac60f0136184c43b409b81c21164252810d032205a40b8864f0bd60c540d68cb508aa026c32d8611047e106c5c9409b894a05a465a81cd018a183c0b8834300da026c1ce8d130a9d026e11381cd0c1e0d0c03683910136153e308850d096a08d204dc09b12fa0a62286c91d12aa265a22ac79f0202193c2a6850d0a2e339218ac5eb08aa064407087930c1e043c18a84b5069a23da18ac10f094a04340b48171062a0bec062860f068601b4093864f122215342a7850d0a0a19fc4894315894a04340b482fb02e2049c30e8685062a0d7c28647938bd61154070810f08b222ec486890b0c3a08cc70445eb821a12940c88171067605a409c80e10c1e17ac25a8353155117ae08684a5032205c419d8169027218443078df915b51156070810f094a04340c8816902e2193c22a879f18f6238a286c60f06860e7409b80c500da184417685aa88ab183c22a84b5069a28ca22ac10d094a05c4307834302d21434062864f08aa15342498ad888ab115422c86110c1e290c5228c03148d1436327860f0c261e4c51b40e1894a04340c8816902e2038428685eb0c260d3451745eb8c2604e4596450d8c2627ac09c89a481c31294086819102e205a4286806d024e17e430786130bfa0c2c1a180c501c227ac4fb81370932187428286430f0e380c37a85eb0fbe27e4730836b13691f7e1ce85f9062e199a2f5c6130c1e27dc30e835f062a0bfc4da40e181c2183c3098c1a862f0af478a40e185f61294086819102d21434093861d0c861e3c3c386810dea0c5c18a835f01c1092612486110c26263c48d42498c22184c4a740e1861605c40b4864f0bf2184c2fe835b06b2038424c879f18f6240a070c60f02e20c2c1a1839d049205a4062806d03aa03842f586131fbe246c12789908bd7184430785a281c30b342fd85f90c26165c2df82bd0bd6179407089088a1b2adc252810d032205a4036812702e2183c3098949166204dc09c8343018a143457089ef147e187417d8685062a0d7c1ce8d13159d1436308860f0c262dc45898b8900c616ac2d385e905da40bc2c78b8b16fe2a845be842b05660364740850d04de1a243ef869e96e3184430786130a6a28dc43b85ab0b4e0bec176902f073a2a8433fc35f0cfd2cc6307861311612526252810d032205a40b8864f0c22184c0ea849312922cc43cf813d18f61ebc4818b7b031a2dc2598c61313d62cb619d8ca2956f2adc30989eb069a29ba56cc1d500da18442fd85f90c1e16ac2d38fdd0bde17a42cb8321058a0e741a14ab7894a04340c881690c9e15340ea806d02e218442fd860f0272124c1a180c50b56169c2f785e9073a30a41628fdc83bb035c03c41918322116456c8459021a193c308860f0d7638342d581ad1ce217bc5c981dd167508460c982109197183c3098877021e232c48884b7156d2b667388b828323129430885f90c1e17f4705894903222e040a6849f0d7616ac2d3858f16fa17bc59882270c262dfc14f828b04d6246a4a4c6110c26252456c823313d506466fd8e0b044e043432786110c1e1aec2d581ad0322053465f8b3883bb064c0ee4191821a193c35d81ad0c22183c2d385ab0c2622c411384a50bf217f424f849d0b1e161c0c88b2d197f064c2f781dd853e08420c8c5e10d762b7c023806b0c1e184c0798d170d6e1af474186f1022606440ee81df032602340e88a97166a0bb41ce80e917762cdc4be8cbe9c17382c7a38b91029a2d6c0798d170d6e3a0c35d8b330082064c0894e0d8c2201441218215047e1aec7a4829a9c173d1c5bd4dfd8bde16aa6fdc6110c1e37e621685aa931f08cc4c74df78462258a56fc6110c262b7c4a6823313dd37d60ba89b49be718443098bbf1722017c121803307ad300e30b8307180537c67918d3a9bdf07e42a6454f9f26153c1bb83791d612eee15982a5177537b615282569bd71a5c4054ab7956e043c47f477f8aea37742c3858f00b2017c5e48ba116722e4482780d10efd379e32781ab09ca2aea6ebc1bf19b52b6e1a98aa2921b183c486490b8c22242c4ff490d940a183c3098adb021e2432572cdd91bae033211ac60f0c2621dc3088987046a2b944628b02959b18443078613159a231455c4de58bf6377e04780910b75377630886131de137662fc85fd0396071c24e4dd78bf217f40368071093d242e087890a81c3193c0704d31809234c26eac5590b6d374e3098fa29ba3120c7a54dcf8bb21f026e6c4ff079e11a265eccbd0069372e31a85270cd135466bf82711b2107de6a68375208e0e5c0fd81f68c7b18f409c849e910314244404cef8c36141c7214c6d81e606cc6364ca98ab233ba653cca71aa232a26e4c6d70db2))) (q (q (ReplayFast.packedGroup 6 0x324270ec1d302792cc65988c8e9c170a9c78d8c909a7f0e942034209858a03a45748c890366338c7388e211a7e325c00f8c9f0746098c23d8575041204ba704cf6d025d37e62ba82bf191e021c15c8c91058e328403282a120461a7c3a686cb0b9a032c3298655193e14bc2998545191237de1c681e4802306fc032830f1be63af476186d90022096a6f9c00b001a3d9a6f3c087041a092c82a8c8b04de3acc5f64dd985420ae415d8c8d192a08341878d9984b63a3481d4d91852e0a0c13889189b1f0e3434f86cb0d4e1c0c185832106da3214643867919ae03c4667432b836606d4642832b19291c6e15182831e1a3542369cf8f192508de23982b301d21c6c64c82371b1e15d451d8e12846f01ac36b86db1d821b4c71a812f02560c3c00186ad192a023475981cf12fa322c0668c8f057608dc6484d8fa09e362e7598c8a8e3711cc15985790e36362680d8a35159e326a38dc7190e3638d473f812b1b03004412b4d7588e632140d98d199ce2325c0748e211d6601446458c9904d628d46498c910e323e7471a8d81192901460288c8b04d6324451b8c851926057c64481b3040a00842388ca105663e741f98e31192a15d4239830f09a6096a676c58f07e5338e00d80bb1c41333e0c58182997f06d4153869e867f021c1568ebc826b04d4653833f0292324a653c151192504d60a78134927f0a941558c911e3e323a49ec6630a8214ba09ac1391656051c09a8c95064e0cbc65a8c9908521bac1648ca0867f05c418f8c95026b322409c8c9d026a03bc0748c9117da05c41c6832106760cfc646826f127e24f4258893a826b04e409a806d061632745958a3717da05c41908325063632346538c99196b3e847184ca7815a02dc1fe84210852326c6508091019a0b0c15e8c8f1922083413782551d0e01f2651c26d18f7324c1908c8c8fe70ec43f94c4b80de2cac6bf8077191600dc109803f006a0ec464b4c29837e324c601c32119092fce15082a3054a0aa46478c8d1b3232825d7c14b19392b4e1418c8e8dd7109c5698c9e8b9341447388c9686d30c8464942dd8546021c13b82830dce3b0438286eb0d4217241b482dc96fb312c7104b738f8a322a5b8cc7719312cc66b88b2d863a324a58ece99190d290e0438bf28cc3017c59581af036e06d40d981b1193e32546428c870a821214036808d020214bc295879f0cc2138c193821714852c0e12c8e9f1d2e00043174ae982be324a570c26b04de322c7a38bec95bf15e421487170db20f9c00a802695b7327456cc16519252b4e2108c9b012234fa567c413192d2b367898c8495732cac3284ab784e2322a554cc93148b05340a88bed07fa3272521c3b1006928fe06b8149191128ee0108e16946f05346494a358af20e8c21483ec846f081c14182368aff16142bf49b192e20d3c1aa89b090d3329c4344a2f8916124473449c7946a0dac52949a5892e18324cbc13702d9263e27b8a3a92e30d4c1ac834d12e1255e1a3827892ab25546c482a71b15255615182ad1b1d25463088f02929f32ec2ca803307ed25262cb85a6928f06cc23c812e928300841f942379dc60d3411b4893810e224a48ec1b3025d244e215869e86ff03441bf491180aa0492486c05d0249220e3078882921701646ee45c9855e1722484c85f10ce240e00983e491c71ec46b88ca886cf0d8c1b38a309137041c0c1447d887a11f20bcc0f70d321a5434d8ea70d821b4474c8f0502f1223e26684c70a5109161eb80330489222e44584ab096a226a445c88b095e223a465c43909561172462c4ff079e341245dc0c3012202346764893855a19e2422c08b0052006c046812502aa06a23efc091011e412a3c9c89319c51dfe0c781e288cf119c1eb4305806600c4182468589fe0f3c1d4467f806211342f5cfd11aea139a2a7c08f01223dc2259c3d5138d0c562ab82391fe90a46308861317623bc45d942498b1e169a026c291009907ee777876c83df184430785aa822f21143f840e581e6070409540c581b201e204dc4e51c59014e0298dfb0136184c3078877018a232c1ad88fa818b184c307887703e22ba2029c09b018a00643078dfb0c2621dc25288b11bb217e42fe849f00a618442d385ab0b1e039408b8ba30bde3bc420d805f053e2e3428684b30491045e062809b0032183c6fd861310ee12944588dd900a6039408b86110b5607ec19d81f107260e5451b88cb03de09bc4a884b9129907be5d7830f03dd07ee3078dfb0c262a6a0f7c5ef16bd06462f78b8e822f12942fe85f90c2637ec30788b1093e18442d385870b1e15d404d815f161e2c5c5948b1f01e60acc08b8ef10686017c1858b15025a08147b240e5894a17f42fc86130c1e22c424f86110b4e163c2d5815f093a04341de845907fe2c3c58b85ef1632039458a823f0f5e045c3f588870146379a08bc15f0c1e184c19d8393146e0c3c58e40e58c1e184c56f826b09722542029c4a5021a1844307816d01ca1aec7068e210b562e4400d8053177e11645698248818b026c0a48147163600ec2f5809b022e07c46fd88cb0136045c0fd81f10292051c58d803b094a184430981910272031457281ef047e2e4412489251bee27c20f7c2a107160a041708399175a0b1406c8ba100f209bc6c841918c2627ac1ad8902822f064404d8149028e2c6c01d85eb0a9e) (ReplayFast.packedGroup 6 0x325400f8c8d00ea2fb47a38c8b040a032c264825b04d615d464885ef1db630042d440c780ea2fb400f8c8d00ce06bc05c8e35146e32140638c9f03ae074464a8eed190d031e03a8bed15d2322400f8c8d02761ab40e78c95018e21ea09dc07517da06bc09580c788ee2b6a03ac01f191a019c0d78075192a07240e981cf03ae32246428c870d5a327c06b8085018e32640ef813b1c6a1dc464984731f3a3f3c6488c97054a09bc0f6c03f1d3904ee03a8c9503ae327c0e781c91912035c0638c9903be321c042801f191a019c0d7868f1e02322c09d80b883bf10ac2118ca103da326a09dc01f191a032c15582a503bd031e03a8c95039e321c04281c91912035c0eb8c9f03a63214356801f191a06bc065842708f60c4461d8ccb1c6a3244155868f191e3c047528c8a80eb007c64681af017e032c1588075190a07340ea81c7190e327c644808501ae031c64885ef0276080c36581e50a6610d2101c01f191a019c0d790150d3e326c2158427194232640f6c3b508e104ee1c58eda818f01d464281c71912035c0e68c87010a075464f801f191a06bc05f826f071a031c0f28533086a007c64682b100ce06bc2f085e90f2a328448986e8818f01d464281c71912035c0e68c87010a075464f801f191a0ac403381af0d9a1b2c760869f0276031c6504075803e323418781af017e2cac0f68eed00ea04bc6438c8903a222a464f8c9108ee17bc1df8c9c83db007c646830f056206bc06586bd1c6a1c0c73f81ed04da09bc6458c911926207c2f78edb1c3e0a3c1c58c89191e0dbc06b8087041a152432985c50aea128465041ed803e323418781af019636ec2648e7d01b2322c0efcc8f1d4a32420b4c5ed086904ee05680b7003e32340d7842b193e07540eb8acd1929031e05680b7003e32340d7842319362b340e68c870b62323c10689568187036c06c8c8915d22fb203fc0d91afd01d60e381c5163a321200fc07f003e2fb41b48074803f030c03f81c71912035c03181d5193e073464381d3192a007c0d780bf019601dc34486910d1a3b3c37880c704c235c41018213191e322c39a833f04ea3244215828105e217b465040c786d201fa061c07f0196031c0618b2b007a00fc6458c970426098c130863b065204ec3f9407f803e32140b48ca100fe2fb40ef821f03d908265968c9483bf321400f81af01962fb40f680d7041232740ef812f1c6a1a3c03e807707fa00f464c9049191505a6742816900ff2b6403f4169853a32140ec820902d10a76109821b191e007c64481c50392321c64a8347053a323c6458c91052e0a0c48b41ed9912072464a81cb193e071464380cb03da098c1308e850aea0c2c6508e9908560ad435e86a30e061d3406c8d1c83db32240e48c95038a321c00f80cb018e030c10d8c8f068e304c0f688b906ae24c2104cbed003e035c1048ca11d0a084c10d8c8b191e00f403b86890d221ad437882f5192a1cd472242f5835e073c71e86ad025508265f68e07041200f47318c8a8413007c10f80d7035e082403b800b1d110826031801f035e035c10f8eb71d3a321c15a81cf1929077e5f68473003e032c64e847708f2327c64c81d10396253c6438c891942035c824821f1d6e00f4645407f80ea2ba4595816b06320c8c03f8fa119d901fe574816b193a321403a830b1912326423c89470d6e1af435f86c30e061c7403f8c9f084e172203fcc9900ea0c741858ae91912007c0e886ad00fe086c7428209194101fe0e88c87192a323c1a3836d1f0e24d40ef851f126d01d60658261017e01fa00fc01f190a28dc03a401f803e0bd403a401f8196098400f80bf1c4201d217ac2f50b12163c6508c99041310a41858ae91912032c1048c951d02036c6498c9106763b6a17ac0bf01961e8a10ec429194101d60658bed00ea40841338c8b04e2328c6488c8507223b6a03acbed00c606bc05f80cb0aea16242c7858d194232642148075190a074c0e681d5038e32546438c9f19120ad432a808501ae10dc35086a7192e3b043a685cb0bc208741308d710406323c13a828105a60bc4648421d818e030c595825f19460ca409d87f3191501d62c48ca10b1e32642148bed05ea01d464f81d70396087217acbed017e032c1308213191609c46488c9307220bd42ce834287232fb4649827119220e541c8821d843a322203acc9908f632842ba81af061604bc35f871d0f560fb403a800f002619e415a82af16623252742c0cb1e4d391614e8c909c0f10a421584251932327c6e88c9a9a3b347464847ab88f60faa10fc30b1ae2323c1578087019609841098c8b003e099c05f8e2117da1e5c2148e44843b2fb405f80cb16561eac18587c504c2099c645821f043a1634138860d192217bc70384348f572fb406b8c9501962cac7318c8b04e23244649829d19420ad47408c990b1e098c81287ab191e11cc5178087193e10ac3b9429d817e1624797902505393a060d782b508523a0423d8c9f03a2321c35680850cf13a064338773010e39960078c8f07da15d48124e6397da035c06582132092408464c85750b123284214843710b6325a730cd7f1915397e6b88087191d1a8e07b8085035e032c3514e5d8616098272ac2470c5f1a7c002862e9c8b163c64c4e4195b22fb271ec58908e600cc1fb8c9908f611e464f8c9d1c5f075c49e4e2b81de)) (q (ReplayFast.packedGroup 6 0x1f43448ecf04f101d61378074853b092c650810502061712125c0eb018e04046438085020a040c1048b2b0496324415c834506c628dc5f6829d0b16326214ecc8d00ce10a435080d7053a32221b1c345018e092c64882b9191a019c0808c8701d6021410483630d4228dc6498a3f17d90d160808c87018e092c64882bb192a0adc64783470572323410682091d8209e2125c24b191a00bc08181051656324c19082650b1a3612125cae1018603ac0638101190e02140188345193e10ac1b48bed05ea326425080c30182092c6c542f5818615e412582f486d303ac0338101190e021410486a71cfe0da464c862f004d0da601881331c610d16018834508523ea464c4345818603ac0338101190e02141048ebd00623ea464c8aa915bd03ae06380c10202321c0828103041200c40118029015206f40d881bb193e322464a8f8315d203ac1628ca117da3244646826f068a32643f183fd175d0d1659584930b160fda063c0290046007c06686a30cbe32641a28ca10062031c2158fa9193d031e0808c87036215fc1a28ca10052008c00f80cd019e0da46468067010a0824353874d018e17322bfc65f193200c425040c78202321c0d8865f193200c432980c7094315d41f940c786d232340808c87010a08240148023003e033406784a1018e15fc64a465f868a328425080290046007c06680cf06d232340808c87041215e4214865f03621a8e0768c888cbf2aa46b5457f9e1e3a7a250c0c7192a0da43718c8c868b031c64a810502062cac2bf8345191e1eb4081810509410d160188101020604140148023003e03345958369191a15fc35180cf018e32540338c87010a0824078865f0c1a1ba43318c9f037a02e436383450b5a326a374c01f07120c7c649465f8cbe0cbc1c446e395c2324c7c68c90868b0d1441b459199223e7464940c7818e04140818b2b0afe00a4011801f019a031c0fe8101190e0da46468105020600c435185910dd2326a2c8c031018e16442e48c9903fa04046438085041206ec1b48c8d00ce040c08280290046007c06686a30d521ca41d38067003e2cac20584d10dde18342d786e28ddf197424a85308b23031c0fe8101190e021410481bb06d232340338031020604140148023003e033435186a90e52164436380f11656327c3778c9b09aa20dc1a38c8f0b5e183420583a71932125c1fb46ef990e1ba603385b10dc71b8c64746a396561a8c64f84270846326464d86db87ee16b44d246a3803e2cac2e48c990d46108464d46a38d4610cc2d685d10c1a125429745c989260fda2c8c031020604140638101190e06ec042820906d2323403381fd017200a4011801f019a164464f86ef0db62cac0768f1501d232246488bed071a09bc16f85e10b9232642108c9b0d4615d43b585b1191d1a8e2ef85ad0cba18322e4cb2b099116465958427193213262c883f283fb008c014801f1e21031e0118029003e3c4465081fd02660d8c01883f71932324c1b48c8d0af2019c0808c87010a08240dd8ebd0d1a1c5c0a68a45018e2fb21b1c103020210ac2148425193e326464d8e3b1ad907f66508369191a019c0808031099218e431981fd085238c464c41fd8aea328464381bb010a082435380b90e9a1b1c36885cd0caa327c0dd80f1004600a400f80cd0a6214bc268853303fa05f4644836303c91326082810316561564306436986d200bc130420989920a8401782610992172465082b50411172626482a1005e3c9a2e2cb2b0afd13260118c8d003e24fa250c65f0b5e18321dfc6650c0216d2159c2b308f615e46cc43918852109464c8c9b01221dea1b7c653191206cc18580cf01763244163801f19260c7464a8e0b071a0dbc38085890d1a40847304357836603c400186ad199e3b1a035c26f1a5101465748c8901de0a0c64f81b7003e01ac6718329194210ac71080211f6a325c7a38c8b0bde15d41ab8c8d040a0acc1c88c990ef63d347188051057614cc2398257192a1b6c32a8f9e87232ba46448283193e06dc1c88a37190a11ec68c43919966009c64e86df029e1c74642847b14690d5e07785ef1ade2df419d8c9286530af406642f59e8e322a062c3a308520fe42ba83e70e3a1a4c01f81dd19120314646829d15c23242062c03f074610a41fc857507ce1c7434982f5018a324217ac3f9007e077464482b918190a762df85ef1926387c15b8dd4852f4094646428395b603a412d8c9915d23224035801f1e8e322c1418c911f6a338c64b80cd1e323e141d183f9057a323464a8ca1036a349451b8c8508f23462141ce711e8e03a412d8c9900d6007c64b83a307f20a7464d8091019a324c5f98ae91912036c1668c8b029a32140d98479055610a465082c705863234647829704d60a0a155c86707c90a7612d8c99192e0fe45f98ae91912036c04484211926053464281b308f22422141c2831231096e51d83f304b60a3e2c78c8c84b738c4249821f08e2328211bce7f0a91087e5748c89190a06cc6ba8236818f01e400383e680eb28dc5f6401f80ea2fb45748c89003e3234595821f19220a9406d80c6843f02fc101c5ef0277381421a40c7803e323410f8c9f03be031c042800b190e07340e78c85192a04ec1878202843f087c0ea8c84843f074464381d7192a007c646830f1dda080e746820283bf109c0ef8c988407) (ReplayFast.packedGroup 6 0xf8c03e8e40818f019c6428473041203c4063410580ce3214239809b191a0824078830f018f031c650812d0cf1031e0638067190a0824078867901d704ac64c809b191a15e42df80a7193e009c64380230052007c0438089104a323c64d84e5019a334c2d98c10818f026c64680a7193e009c643812b1932007c06380870112323c64d82c309ca328429885b30af2304441240c780ce092c642409b8136019c64280c70572324406182c5192a06fc0138c870212041c5958df90c72361204dc0a7193e031c15f8c8f010e082415c8c910186019c6428065058a32540df86a90e52032434f86cb01e200bc00f809b19120e3407581bf08e61a9429540c9804e321c0958c9909a213943c68c9a8137031c15f8c8f010e082415c8c910186019c6428065058a32540df86a90e52029c64f8027190e04ac64c80c908e611e464e8543013638b464d84d10f19032606382b91922030c0338c85058a32540df82bf191e021c10480f1005e03aa063c027190e0424018801d004600a40178b2b04c2098c2c18cc8814f00bc0538c8d018e0b1472e80a7191a031c1628067190a07040958c9908f6009c6438109020e0824078802f165634cc35f871d03fa3b0c0438089001e323c64d83ed0aea09a42d9832d0c19031e64a812b193203c40338c85018e34cc35f871d1d4e029c64681c108f6019410480c91d860cfc73240c98186324415c81fc818f029c64681051922030c1858067190a07040958505004e321c084802f04ca09844508df8814f096c648812b19320a3c650857904ea019c64281c108f6082400f80c9014e37cc008830b018d032612d8c91025632641478ca10af2032413ac12b1932019c64280f1056e0aec6478c95061e09d469940c983fa0322147c25b1922019c64281c10256326423d820901e20af40fe828e84b7019c64281c10256326423d820901e2030c12d8ca1051f04b442f425b8186019c64281c10256326423d820902fb15e45708060825b021c0448c8f021716c464d40c980ce321410481c10256326423d80f110bd01867ec8d6907d9009e013806080eb05945f64027804e32840118029003e0c5a030cc910186019c64281b904120214032810b0d521d3c0308c8d01920c3c64a830b00ea009c650801f1eaa327c1c4812b1932019c642847b03722cac329851509aa334464d410b80ce32140308c8d01920c3c64a830b192201d40138ca10256326400f84271eaa327a064cc9100ea0184646812b1932019c64280230052007c0648c9502161bac06680ed17da1dbc644410b9922032464a80c3004e32840338c85037202140958c99041203c400f8ec308e611ec23c8c9f127a3272064c07500c232340338c85004600a400f80cd01d203b45f688a9191101d6061802719420184646806702e633fc64281b90256326410480f1003e0b241618c95191e0c3c1a3807504b605f421384d1193e1774298852d08963b32013c061191a019c64281b9010a04ac64c82090af210a401380c91922030c17a810b17da0c3c1b18c948193009c0958c9900c232342bc8067190a06e4078801f056e0aec6478c95041a37641a3830f056611cc23c8785193e327436b86c3019205f2013c1fd004d031e3698c94804f04ac64c842900c232340338c850372021403282090d4e39fc0638c9115c20bd4013862f17d9031e0338c8500c232340858c93061e3254063801f1f1d042e095828f1931031e0958c990852019c64281b9010a0824078830b03fa19e2030c02f025a031c06180611921031e0b9812d021600bc063825a86071504295410b825632640338c85004600a4017801f0852109c6508c9f058e3ac478a8269019a0c0c074810b17da113c225836f19a504b6017812d058a2cb4130412d80ce05cc67f802f025a030c6488e3f0572014476d8303066a2fb41ca80d7191104b62c18589025a04ac64c8ca1051f10a412dc067190a02140dc824b81e2082433c412d861635c42db412b80ce32140188b2b025606e4125412b80ce3214096828f191a324c1878c9504b62fb409583290aea0c2c104801f06c60d141b4cf8f19210d160338c8504b62fb41948575041203c401880c304de345471a834486c70aec1608c91191e030c1378a42851f163c194425b80ce00c412d8e3107e2112c56c849c82570a3c0958c94851f0ca4096830b00ce32141878c8d0b2a35c46ea412b82562fb419480230052007c07480cd12fa0b246ea412b82560ca40968067190a163c646830f04de164464a412b815a02d4194857500ce321410480f1006238c4239812b1c6a34541474345825611cc718429d80ce32140118029003e0a72194c03107e50a767c280ef192a3c641878c8c825b00740968e1717d904b614e8c91018600c41f985751c6208240968e351b720a3a14ec03107e6008c014801f01de0ca478e8dd4825b019c64280f108e604b213ace8d0a91092e6438107021238ca082c2b9005e3972075cec3018f0c2c13240758d921c0c37286c50db20834187827504aa0b441b64067841203c40188b2b0202040c0828c87010a031c075824b19420af416482c3058e324464a8c8f191a030c1a38067053a01d464c85c9193e1b6c64d883708463a4a03ac0c70496328415e8c91058e323403a8101190e0b2464a82c3191e0d1c10680c30412324c0a68bed148a))))) (q (q (q (ReplayFast.packedGroup 6 0x32440618023003e2cb464a838d0216324c19083230632321462583571d11042e64a8c8f011a321c1a387d4820f03048108c8b0d221bc40838c95025a3214190810a825b1a240838c950182408464586910de21ad459581bf02160c2c1918319025e11cc23c8b708217380464780ed0e6a3222083c0c12042322c067801f063a380438d8c8e81d709bc0618efc818f32140df8acc80f710a464e82a901860ff403d8c8f010e031c6468ae10fc5031e64e83fd1d361e7464a8321190a11e40df890880f70aa406180eb204a042a028c3fd07fe326470c8c96805732746508c8b005615d43ef805117da00f40638c9908520ff40828c91018609c422f807b191a1a24767871304ee0fac6478479180635c2082cb2b01de080a063cc9d00a22fb42ac8575003e163c646826d209e3a5c34480c71922339c3bd40c7818635fa028cae91c2e03a40288fb319120084648814d192e0aa40618c85050606cc64f842b08ee219c8288c990b1e38c410f8c8c8057322c64e8ca1005617bc64882a90186031c5f68ae91c2e03a47d98c890042053464b8e13190a32640d9847908520fe41d182aa818f17bc64880c319420aa42f08c9d04e23ab4082402b993a322c083802b17da3ecc67b85a4805732740638c99025a32241fe8107005632840848c911c3e0bbc6e185a4821300f415480c30fc601ec646868900de3b3c084412d993a041c0158ca1018e32641fe812c8057007c138826d1922323415c802a825b10a401e81dd0d123b3c34680d703b2018c039801f0fc204246488f9d1e3a325464781b5067d042600f82a904ee1f8c6478d3d1919041e65080cf01de03a46488bed055209c46bf86891d9e09dc082cc8f018e3264075c3fd0fc60a5a063c2f707e5018603080e917da031c64885e9192603ac0828c8d04de0a9406181070aea161c64c8109193a192c2d5812d0ce20fec64b85711916081412b8e970d1235fa096c1df193e009c09841098b0e32642ba806101d22fb40638c910bd2324c0758105191a09bc1528c890186042403e8d1508be1a2434886d1016a077c74b86f10276327c12c838b071a0c2c1c08c94820f01840748bed018e32442f48c9301d60414646826f1912041c2d48341071e24ea083c1090b52192c64e41058182162413385df06420dbc6424061803e041c0638c91054a041464980eb1912030c2f4812d193a192c21a85a90a8215d42c38c9f1932077c0db806108f604c60a88c84825b324c0638c91020a04b45f680eb1912030c2f4810900fa1a3c368813082770b641ae81e08263030c00f84350fb61f6429980cd059232540da8df6825b385c0b28fb3004232740a68c9708e232141418c9909360fe423c8942820b007c082810b95c23232075c01f15d203b45f680eb04de041e6468105858e162401540eb8256327407680c3020a042c64786891d9e041c64682c701d504ae07685e91e75042e5748bed00fa04261ff83fd192e032464c4107803e3a5c73e8149190a0c3c64a82c90726346a082cae917da03b400f808f0586354c79680710032321464c8163193a11e403e8f231a76042a075c01f00de162469e9021191e09dc64540c9875a11c2063c5e9165603bc09d40b789f610d2053c1631925026e7378c8680eb06dc80a4027804e01c464c80678842326c5958cd0804f00a400f8317004d00a60168091193610842388c98804f32245f68c91004e007c0668029191a019c64a809b06de01d47ee85890bbd01d61858c89071a2fb401380b5003e2cac297852d00ea11cc643812f0d7a1c0c1b68c8f0b5e17d418c8c92813732541c68bed004e02b405b87c5191616246a88e0115a501d600f8b2b00ea14ba033cc8917da00a40338c8c80eb0c3464d842119321654517826280cf007c3318027165a0e22014c027003e1dbc454830b1eaa3252013c2c7059232344548c948047007c59580290046019c642812b1932009c6438107021201d421484270842328464f8c9b09ca16b4306865d1c2a0c34644898b058e0af41648c8d1922325414188a917d901d60138c8700ce321410480f1004600a400f80a7193e01d4063809b194204b406680ed1e62322422b8c908137029c64f80c7004e321c011809b1e62324204dc12b1932026c6468579014e327c06381fd00ea019c6428209004600a4570806103663f2464440c780ea026c646812b1932019c64282090192031c65085790022325415d82c11922323c570876b0dbe1c746c440c980ea026c64680a7193e04ac64c8067190a03c405480c319220a7415e82b70262328464786bd0af208da063c075013632340338c85041203c416482c3192a323c0df830f1e4901d604d8c8d014e327c0958c9900ce321400f847308f2327403a80c303fa32442a0829d057a0adc2958ca1191e15e42a48dbd019101d60958c9900ce321423c8c9d08e6029c64f8027190e008c0148075036606fc6448c951f92150c06088231c5a0ddc0c088aa80eb026c646812b1932041464a807505760b041648c91191e3284043820d0af22b8482a407588e601d409680eb194101d60338c85013632340638c930616041464a812b193211e464e80650412007c75e868d0496091c1b4826f00e9091e04d8c8d004e321c0338c8500ca08240178a43048e323c1028e470be2322c7548281071639ec648424b849e) (q (ReplayFast.packedGroup 6 0x1c077801900562fb46488029191a09bc0078c990912123c24b8c9d002a1a2400380cf017a02ec0158bed00462cac03e8d7f00ee0144645803707de395a00ac019001e32642448c9d192200a464682a500562fb41378007019e018400a80510da215d468a406180562fb46488029191a03ac36780158e8e00640078c990926327c2448c9d192200a464682a500562fb42398007019e018c0768c89036e14d403a81e51936324c1c5838d192a0c7c1c386530a2610ac65085d92005003e6488029191a0a940158bed04de006423980610d121c4c74b800f018a095c00a83e8801f01843448c9100523234152801908e600ac5f683fd193a0314242800f193d01860158bed192200a4646826f000e033c554807c8053006400380c1165604e40148c99091e125c8204029803204e46488007019e03040158bed00521a246bf8b728053006409c8c9108e6001c06780c100562fb43898c93148a05443e28c9d191609c46bf81070aea0fac21485891941003e2138713000e033c0158bed00c60fb400780ed02621a7a00cc023003e04f463d8019193203140828c91054a00ac5f6826f00323264011801f027a04d400380cf155219c200ccca70046007c09e81350616001c067802b17da2cac07680ef191205c46488321063e0c9418d8c8d192a31dc13782a5036a15d45814011895e12d454e400780c2001c64c802b17da02dc03d8c8d04de030c01485751c32325c01f80111d461c92008c007193200a42ba83f30742004464d8019080d00a60088c9b000e326400f807100d600a44be8c8f00f632341068019016e0a940158bed04de008c3b586d71d821c8c13c840909a205dc04d406b8022326c044806b016e01ec64682a50186004464d808900562fb40318019000e326413785751c3207b464b406b803202dc03d8c8d054a00ac5f6826f0186018c72a4029992a007c0df81c3036a321464f8c891ee6124c713854519be14ba008c0071932400c2ba807b003e001c64c80711d5602dc1668ca100520b2c64a83b50122006464682a50186008c5958f4b07e211cc0088c85091e124c110866d006a00dc0148c95000e32647a58019016e030c03d8c8d054a11cc0088c850926327c32a81c300562fb413780630fda3a72014c00719320ed400c807100562fb405b807b191a09bc061801f12fa323c71890030aea104c3b58de7192e3a5c01f868900d60ffc64e84891ba232140e08c9e8033001c64c80290032328421290031935006600f8007193201c401480b700f6323415280c300562fb41378019018e32544be8dd48053029c64f80b700f6323415280c300562fb41378019018e32540038c9900e200a47c140a7816e01ec64682a5018600ac5f6826f0032031c64a8007193201c400f842b0846328464d82c91d5500660038c990046007c09a813d0926077c64f40078046007c00380b50032042423981350279001e03d8c8d018a02dc152802b17da09bc0618023003e19c41fe8c9d0216001c18580a7190a04f4242814b0262327a053c10b00562fb405b807b191a09bc15280c5018619c41fe8c9d0366029c644400780f63234062802b17da02dc13782a504b23a5c34486df0e0a1c7408580c300c2328433883fb192e0ff464e883b00ee322c003866107da3224239814b190a070464f8e271046178432985ca821701ec64680c5016e0a940158bed04de030c011801f00320424239813d06162c0a062c5790189042608584210212326a085c0b700f6323415280c302fa0312084c02b17da04241fd8ace821302dc03d8c8d054a00ac5f6826f01861f8c0624019803203160308ca0803303142ba802b17da02dc03d8c8d190a0a9413780c3003e1f8c214817d07fa0064521847308f632746478c9f0a8210d4297897d19bd031605b807b191a0a940158bed04de030c0318061194215e421488251ca901ee10f82bf058e01ec64c858f07e6400c1dc85bc80f7087c15f8c8f058e328403d8429058a325405b80c3059a00ac5f680630216031464586e105ba04241c685e104123222085c02b17da09c464580c58426216a03dc02b17da325c1fd80c5043e0afc64780b7059a01ec3ce8d91191501ee0158bed192e0fec01f80c5043e0b1c6508429057e323c04382c5192a0a8405b810b191208dc1388c8b1926058c03d4237818600ac5f68c291a8d031610f82c7194210a415f8c8f010e0b1464a82a1016e030c0158bed0aea160c12e82371936104c64b803f07460fec0628fca846f10142de40c58aea10a4061802b17da018c1388c8b1926216c64b83fb018a0f9c64e871702a23af40df8c84843f01bc00f8eab193601bc00f84051a7a01842dc40b7992217bc05b8ab8841300ac5f683fd086a152c64e42039cd2098a0fec9411c4104ee1548ebc805728dc5748f4700c22b64015816a826306dc644410b9926042c64882b9055a021c19580d7061601bc00f8321190a04c43b988930d5a0234798877b18a504c607782b9003e0e4478c80291941042e1568273010e0cac06b830b00de018c011801f059a042c1388c931916363c1098131040601e409d8c9700be07f2101c06f004600dc01f8c9703fb0ebc76c8c9b08423262098c38d026104ee1fd83ff03be326464e8c9f0b1e1de2098c023003e1a2434786ff0da20db4096ccd7199e321a085c32b0616) (ReplayFast.packedGroup 6 0x32dc2328264875f24bc4ca84ab13190e5625a896281c314340704393869a276a1c8c44308dd0e366398cbc84170e3410543878c1a0e16227844d00690e062a3890d0ae50dbe2a8873106db1d7c38f87670ad6100c136857c86d3015c121430f86a20d3446e4263851e33f419641fd8ac209f42db41bf99da163c01981fd0182098a030c1bf061e134c0304363811e1f321abc47703710d1e5778b04868b14242838ac4867f12dc25a8984866f0d6c1ac8ed0866b1464815432b86560692196c03b01ae01da195d0530311021e04382a31d790ca62088fc2844b09f42b08224864b0684757867c864717647e14321932600d42b08826863b00c401081248637176c7e14305860a1b3a18cc9c511f2043c53b430980be15c477843059d4e06e217ac0d11ed10ac621f900a826b182409a42ad85620ab46cd42f3916e0d341ad88f48207040c70e42ef86d63b52165c2cb05bb26dc1a888d085970d6c1a688ea82432bb4580411b8236048401a426183620982003c0ed000d0b1e2548c36857306c46a2406185620182159c40d0cfd05a6077816885570a044d8400381de000a14ec0d11af10a5e23a8d40851f063469c4283867635320c4c1cd031109fe0798ec883cf13dc0f342798602319213ac3ad076e11ba134cabf1596142c563426580b6395a130c0d30efd06e60dc8db484bf0a146db41c383861954419425d858a099a085c10b053d096e5fc864684b318a41f18551049e15f212bc36b181d09562ea87c0849713d47b0424784be0892122c43b1ca213640868c5e846f13f46f742219abe0e7a10fc62d200908762f7839e842b131424d420d80be0912104c08300c603443ee404384d6081414580d500863722101c525077d07b60668525165d077e2dd85b50586177a0bec05d08cd05de1828fa0827725841a68972826b0cd419b82c5040504c61a68974825b12bc1f0410b847e3be4121406d8592198c09681d7035204c4036810b011a33542ad410b80da042c16481d70cc604b40d48131011a262c1868f811da603bc74a406f94d20d344f2406d80da17a47b5406d8592075c331813100de01b42c281350bfe349c1c44135825a1942098c2c90cc62902097c1b303c504b627b84fd0b8d042e33181d705923e0c04683850352206427b852c821306cc763400b8aaa003467b883500ae0a4c0054107884a34fa082c33b109d03ae2e887c0815b1c5434583e5015a01e2063c4230a6a1442062c0f50a7d030e2118a2a817b03fc60a40b781f6061205acaed161102be28d898e814f00cc13f82c305ed02962088f8a813700bc00e824080fb14a40eb8cde80f71d7437983090ad101c627f8f6080d7174433340678ba60332028c58f200500ae0488f568053074473740278c06182c19a402385d20e6200fc0ef086900662528d20802b0d64007c34f1375003620885ba8017038c052400785923ffa002c0db0275000e15e85ed05e50006000810517e63242000c007000603b40004003820a32440158bed04de00146464001800200ac0058c9b1912019c64c800f190a2fb40068c8d00061a2435a8e971e96400c23985751b021dc2005c00f190a00ac21284230015000e644800d191a003c642802b17da04140038c910002019c64c80cf00ee00640018c971c323f3c2ba84731b7238d43b8400d801a001c0608b7300562fb40828c91001a001c06780c1003e35fc34886f1002a323c39a871b19290056006800100ce32642c78e00800b0414648800100562fb40028ab6801b0004185800d191a003c642800700562fb407680ef19121dbc648400d8616019c64c80b5001e321400380cf00562fb40028c8b01de32446bf86890d6a04bc2398edc801732840138c9e800b084c00380c104c641242c4821d193100060058001191a0014596800700562fb473b8c8b04e238aa002c06b00023234002800f190a001c067802b17da018c74e8003007a19e4645830b00510016011801f165602240428c9b190e39bc270865080030034005800f190a001c067802b17da0414648801507160004347869100a21b443788c8905b206cc1ae8cd68003003400380cf00562fb403b806b00020012028c39319250056006800b001e3214003801500a20012035c007001e3214028c1b30d4500160828c91001a003c6428007019e00ac5f680630d3e3af474e8c3b0d121b64002847300fa095c1f1857507ea326200ac00f190a001c067802b17da021c04280af191e321c1ed86dc801b001c015801517d9002e0038e2b001600ac5f6800d04e209bc0288c8b04263232006c007019e00ac5f6800f190a32540df800d1b763232006c00b00562fb4006803d191600a6109800701820982006c00f190a32540df802b17da018c00380cf001a3a7200cc02b17da00fc014400d801632540078c85000e03040438001001a323c00c8c8b042a014401486891d2e01843e28c8c80c30c3c12a4051800e03040158bed04de09846464029800e033c015807717d90066005800f190a32540158bed04e20064646830f0fa5006672f800b992a001c7158019010a321c005830b001e3214003802b17da008c00f80ed19120e346678ede80330c2c0078c85037e001c067802b17da018c34f8ebd0d963a9c0078c85037e001c0158bed0046007c07680ef1912324474c838d025900561378e2a801f))) (q (q (ReplayFast.packedGroup 6 0x1b0e3bc83ba8d7b310c32146ad85661632251c4a30b590ea613881ba847708ec1d44685899e36aa226c4f10899112e0ae8143088e18d422543cf896a14ea1c8c685079e0c5411dc23b07211aa621d887703573944772810d03551a9e35d8c4888ab1a9c25584548b8f171c25c84b113f91a9e4f584b113b1195632a89eb095e27ba352c5070a6d1a8e1f785a68a4f357c1ed43278a4e033212fc0d104bd0ace27a82b282070c9c0814043854a010a0ddc0631d3905e60dd8178837b06f46aa427f807609fa063c1b7018d1a1e06d8cbe8d0703b4572467f8112352219fc98713320cfc25c898c8cf719ec56284ab157919ee25884b715b904c60988963069e26d2098c359026119e64ff8353154906ae1de81aa8ce319c452c89d48ce30d2c81a4661955e0d4c5074241848229541a689d08be317c433088be8cdb24a425a89248cc30d3c464465f86b6230a32ac4b5095627f21a3cc23068d192e60f89d28c5f0d341a98a568c532a0c2838a7a8c472b9c25a8b068bff30f44f945f783ae074c24d45d58baa26f41a7896a8beb030405f81f5071216ca2f9c971055633cc4af41c38856070a2f8c35d06a22572217cf93085e16522eac34d06b225ea2e6c15702ba0e6a10ac13904290f561bd85d7208d0f361e683d48acb32b47dc43d58aa60f541c945498c22155462d451b93960d2c4db451594de12bc538401180222a8c2558a9e8a2310c4066424186960d4c4de4021806600841204347868e2be225fc16b02de013c70b4467817e14ba22fc50b08cd0e4e30984430b590dae29781d109d90d2614c83690535095e30b825685ff075c06642ef8676117a158c3750b9905ce0b98ad684e712fc158417382e636cc1a8851102e7374c0b942578a12390a0b9c5f119f2095c43685f10baa145472c87871c06146c1b5854917ea33ec27b8e590f0e380c1b5854917ea33ec3b4850505fe1e2437e82ef201205cc1a7834d0692258413982e91ab90bbe2a482ef0725146e12b886d0be2175428a8e590f0e380c1258a6303e215941af879b0f162fd42828a5f14c213dc804817f1da61ecc6ae851a8be310b412b45659fbe146a28ac24b1dd5100e13485090a1e2b02183c0a30a0606a212bcc271ba62b5c125886d0a620c1c28a834d13d227644f289a306d6100c12b86870aca278c2df832913b9100e252840310ed159621d86170f361a0c284810d014631844ef43078a6221b41258a6514ba28b44d98a6d0c460d6c17d838311ce1e243c3830714c2159425284ab198e297c28b82368acb159c1de80a310690c1e3a1843b0cf60c1c2b283bd00f604340d5440388061b520d5c5030355176e2ed80cc89c313847e145259f4238ca0fbce6d0676149417681f68bab268c1a68a2c8497092c61345cd8c6e0cec2dc45c983ae14aa125cdd30495162e3f885948a4314841bb858a8b8f30844ef453f8a7e24ca0f5c1eb019a038c7de45c5839e31ba2dec8fb06b627622b0c2370a4215821dcc75b07710e463ad839086c71d6c1b143878eb60e1a1c2c75b07090e363ad838c86431d6c19042658eb6099208dc75b0235001e3ad800683db1d6c0f645b98eb63432015c75b005502f63ad80bc89471d6c25145b38eb63932033c75b00cd16be3ad87f2862f1d6c18b45ad8eb633220fbc75b03ed165e3ad8d128b2b1d6c68345938eb634222c8c75b131516363ad89928b171d6c65245858eb6378a2c1c75b12f90bae3ad82ea83d71d6c0f5457f8eb6392a2bec75b1fc515e63ad8fc88ad71d6c7c145698eb63e122b0c75b1e290bb63ad82ec819b1d6c06640358eb600d2221c75b0885148e480835b13cd0b5e16b85e6840714647f840a58eb617443db8411014a148c101827b1e15148e2e88411014a21f41118601058201aa125c24b0a2a148a270cf4b0b2d092e436824b09c21d6c27b85d10f6e19442fc85fb00d619942da8d0709ca07d420b81a88943174428c848f09423cdc30186371a5617c4274424b849616aa2a4c34d13bd148e291824b84961382291c52313660d644b984dd06b6239a291ca6b14ca138453485490ac228b41ba8e6d0f82141428c85230b7e298c6638a5f0c3638e432081d90f1e347c1ce456189ea2974425861d1366190c1ac878912e61d741ad865111ce028c2b08a6311a617cc3e189328ac31d6c2fc8519085e2cba2adc2330bed13763ad8e0f0bde21546ae85f90ba201ac13d8d4f0cc906ae05188870356101426e45499dc2292a298c5310a3514fe1a689228a630d3c1a689608a3725cc1ac89b289c31384289c60f1c1e144c28ac34d1849144e3078e0f0a23239c1ad89b289c31384436851315aa21b4289834d13ba0d441a6834f087620244b088cd0146383c2fc851111a6277a288c75b0a21144e535875b14c210ec42589b306b20d6c4b988e70146383c46985f914c614460fc8841017e1484597450d805e31e2270ca5d069a276226cc34d13c1134e1ea903708dd061e27a8411030e13aa250c4f10a32181c30084e70b5a123a24bc75b0b25123e28c866488cf12bc721445f86ea213a226c5190a99112e291849c881b17648154109807a0422204c3a30785100e282823687d714dc2f1850515c50fa62578cee87cf09ac58b42458a1209121edc0a3053d02a60548078877f09c462842c38b6a16ec1618d9e86db15441b643b98c26) (ReplayFast.packedGroup 6 0x7f43ef83db05ba1ebc121811d157504662078034821318bc32540a7814e12d460c89cf085d029e5f78b11085d02760b1815d0cb5019e2f9802b8056374c04f402b813e00ac03384dd0e6901ae28187fd1c923844051865b035203ec0358109073901ae672887d0cc63fc2033c09f03e200ac04f81a7073e01ac1bc83770afe019c2c5809d08d604642258e6e80cf027c3a3802b00d60ddc1bc8563047e069c28186510afe062c101879f00ce11ac04e858a80cf0e7c0ae839f02b20e2c0538066834f00ac03580ef0b1501ae015809f073a069c04e85031c923d64673806b05e1069e04f802b07360e74281846b03522114084cf590cd2199c0e883168057027c0f8809f005618fc17080a30a0606a41748fdf1da63572053c39f02ba19b2033cb69164a2e640848b868057091404f8e490fe2029c0158747013e158c0f3806703be08c429081a683cf1d1c28e41df83be1fc40538563047e00ac3a3809f0a06019c208887d001a0c6c2df8d7104620bc42ed81a703a2079c28288e512420e5c42e8159077d08c604e9053068a20d20efc7470ac6292432187890eba08c43a3802b00ce10440ef424583e2027a0d3c41110fa073c2ed81de80cf027c28186470f121cb43a185cd0c8e1e243a1872d013e140c033834f034d019e4dd80671389073e281841102fe13aa0d3c96912de258c122896680cf26d412289b88057027c7248ddf0bea019c2908c1705ca069c01585930b69069e04f87471c92019c2908c1711c6158c11f85030ca20e2c0c5839b0b6606bc0e881a710ba056428e856c80cf027c7248ddf0bea0bb42e98067071207a40e785bb073d073e2e9809f1c92377c2fa80670712073c28185c503d206bc7cb87470ca217e4708838b031618fc2b1815910ba1274101823f0ada17a43f384028ba7027c72482ed0b76305a2e6c359069a25dc4bc897f048a25d22ddc5ed082e16d22d9ce491bbe16ca176c09f1c92377c2fa850305da019c5fb838885db027c7088ff11c92377c2818651182e238c2dd81e905d916ee2b1823f0bf21d1c04f85030716062c23581a9073603ec0ac81891cde17340d7849d040615b65cc8ba9170e2c9401e8cdc8ac31c6c5ed452183ae0e2416082c90b6d0b862b185aa846f08dc1708560846f07e440c82371dae1134290442f937612d44da409f813e21ca13dc6d90bfd027e7d3833704f6027c30e86ea813f10bc2b186430f121cb404f835b069a1bbc125409f8f121d7404f83bd0ada08cc2f8442f8d721b6216ec4f50822393c2fe85fb09ce3f4443e81d10ba6144213dc42f05ba158c4518899096a096c1e0824a813f13d42088e4f106a1ff42fc85fb013e16ec13d81ec885f1ae42ff42dd8ff21ae42ff842f05b91cce2df8fc28d731ccc3a38fa707061e24396875b06b60d3435c874f198e095a3adc3830f121cb431f88770eb6095c5ff89df078227ba3adc9dd1bb627b23a7c9070b5a23fa35cc90f11fa241425c8dda89af220435c84d68e8f10b439ac5631b191bbe47685ad11d11bae37786ea8e67393c2fe85fb0c811b8e220864190fa3fc42df8ab08b5b0f04371455f8ab216b222ac5750b4d019e06582c100cd0b7616e861b10d6115432087891bb62262258c4b110dd1576661800e848f157412341218abe048200cc0191161070e15a81c28ac320642b0471b87f62f4a38ac7a10cc91c1631188908be30d6c2f846d986b60d3447c44ef903213ba336cb25176e09c45cc4623869a0d6c47845ff91be0d444e244af85d212ba1cac359069e2712118c39501c208c425a866d06b2246a1cac56d201e17fc31183830f120d6403d8459132108c6070823104660e5228ec63f0a390e6631f85a684cf099c16283988a3b21dc1ac833e842b147475a858704291ae62df8d22895f0cec35c41358c0e04d21d7c3af095e12e456243af875e2b42091c501003a048c55d44c5996e0e02258c1ff027212c426286d902dd091e18082468e070cec43744b183fe131409c816a875f12c4579420384060d3c1d745b986ea18dc2dc47019ca6171a37fc34d12ed003e00789688dfb0d3447946ef86b60d3447046eb918e0d444cf45f1869a22e219bc3370be11ba6308900c8cbf197c62741fb83f60bd2372c1d1019904f60b8816d038e04f2231c15108c51b8e25b8ee48dc3153c20e45dd817e14aa191c3230b5111162228c09093913862ac84e08bb32a3453a84a714fd10762ee80cc85c70b8c160841d0535137e31985d909be0c8a36fc6330bb2103433383790a5508860ec822089bf137c328460986f2060a2e4cc350b921be228acce51cde0744335406780ce16da26fc4df0cc90d9e2a8857a8407145425584b514f1061e28c8203030e311a1b0c36106ce271a277c0af0199029e2af80a702410d865478ab306c2291a1fbc6090c163d2c27783f68b1316242db46dd9dce2bfa36dc88b112e22bc25388a48243103c2dd40b595da02d4090850715ed1b660278e228daf2534284894a8dab1e4c42383fb1956000436a818f19c11b5667483fb19d51b4e01883d68b9f173c2704403995234bc2d343bf877e1f44622826f1b250efe6d083bf1b0d0d1602e83d6854b0a941a242879b0633041438d9a868b036413782df85be3bfc03b4269880609a41a28ad08d87035c0f244ef8d8613ba364c7630e551b161e087331585)) (q (ReplayFast.packedGroup 6 0x359c0718cc101de367406786890d161a34390869700da020c0808cf1013236b405f858708e2400c1d08da90846101a05fcc4900c600e4400823b00ba0e1c6cd817d0ae20e142604099989200e405f880100ba068404c8d8305020a142b884c11b3502fe05d827d1b5502ee1ff83fd1b4a03246d34083836e06cc05d8dad1a5a36ac1ff83fd017e3692036c0211b5e038c0768d67010606dc0da81b1036636b46d18d571a5a01b47dc40bf9f56369a041c68b0d2e03a462480ed1ace038c66080ef1b3a03040418cf103260f74408825f041e360a041c0ef1b3a038c66080e9189200846d780bf0105076e0128d56817f0dfc14285b11b35020e6d480831b4e00846d78ba1042e00c407e80ff0991020e0ed8dab0d121c4c0108daf01d2312403180e31982020c0768d6701de367405f84211a7635ec343847308ea15d46d18dad1ed6198c219852e842f076c34786d10d161a5c0108daf01d231240768d6701c633040778d9d017e085c14685330866098441c86c300de355c0c582d5030a3f047d78fcf1b49085e06485e91b4a085c037428d804236bc07480ed071a36ac6b3816f128a124c29a8dac84fb120c1c641db81da359c0108daf0176033c0778d9d01c633040808cf10d1e1b4405f81db03c2062c0c78219a00e355a0edc0ef1b3a03b41c78d6682031a2c34b828d102102ee0db81b5036636b46d18d2d090a38ba010c0e91892038c6608039019e00840ed880100f2076c6d38429017636b40778d9d055203a4624806301c6330404180ed1ace033c34481010d3e06c46ab41db83b636ac05d8dad0a8200846d280ef1b3a0aa40748c4900c6038c660803901da359c05f84830ef238c41818f4b08ce15d41d084d11b52194c2128d110816355c393872902021d3434e82f50b96085e1698fc0817703bc6ce82a901d2312403180e3198200e404180ed1ace033c21581b70d421a7c34b86cb037602ec678819310220b440f040bb81da359c0db80e31982020c0748c490856033c0778d9d0552076c6d580211b4a018c41e868d0432200419580bb1742016c0a28d2d05b211cc240848708ae085c078827d00690b66718827d9f7e0a047394219853a31220edc0211b4a03bc6ce82a901d2312403180e3198200e404180ed1ace033c1ff81dd0d12076c6d6842b036e1a7a0edc0cf01de03a40718cc101da359c0108da5189200e41ff81dd03b61a2c34b8d9d018204046ab818f04be0254107cd9b0502399a080c68b0d2e1a240778d9d055203a4624806301c6330401c808301da359c06782190d0e1a7c6d181b31a5a0404107421981de038c66080ed1ace076c3458697017e030405d8ba1085210946d38da9076a13942c8880b0bba400c1f88cf10916160465b826483b71a2c34b8d9d02fb06846c1402181de367415480e91892018c0718cc10072020c0768d67019e2e8413e8da7085200846d583fd03ba1a2434586910e261a1c34f86970de2368c0db81b1036636b46ab8d2d02fa360c79a828b03b6293416c417d81d203b40b88101017605f42398495091a0f941d0826482fb040407480ed017e02ec3ac8103065e16bc1d88219042e0ee4271850c804309f46d3842901de367415480e91892018c0718cc1010603b46b380cf05ca1a8434b832b007215c40be8021070b0a0404c432b8106312401c8a4d03750b960768d6701c606c40d98d571a5a05141958fb882fb05f44058cf084fb03bc6ce82a901d231240718cc10072020c0768d67019e02ec5d083ad1f9e0fc4239827d0f9612242408dad1a5a10ac0db81bb08ae2934078821705c909f67e783ad07e203bc6ce82a901d231240718cc10072020c0768d67174209f47d58d2d070a10942098da8870b06cc23983ad019e02ec0dd8457149a03c41df82e484fb03a462480ed1ace36ac23980ef1b3a0aa403180e31982020c06780bf1b5a14d421581b71eb61d2c0c5818f09a211146ab41818302113c6b1400d80161554006827d1ff20f4c1c244eb89521f9226bc6e10bbd12f6549834d1445124606b8f5a88970d6c47e444782921272221c47507f20a5c38c873f097910be34d83591021103e64080968807134429443db89aa06f21e5c91f079636fc631896c879725646df899a872318fc3808876867b0cf42dc434793b60d3452f431b80d202242108ebc80870814021826b1bd9048618d834715e9046e11c84ff0242046c1c843c994660d344d643bf8922122c10b43bb8f121e1c3a18e0309ad0e362c383f4870f0354043437d89261e7a1b7c6b50e2611ec213890306210c6e1a386dc803b0074369430f84ba358437c423b9b4e109c6d6411f8a02047c11d43018c220f2c1e9856f0b1a0e320d3c239034d0bc62ab82390ae50bb630384b30885080e22386110aaa080a11ec4410c26317411e42e580be00d2161c50905850b8628582c38a6e29cc32b42938ab21f9c2c4424784661b12110c775044214ea122c3e306de2b0a121c6d712a508c63568386844b15641f7840f07920eea10dc30f13860d6c47b420388220b0a0f3ca15111a27da0efc18d1dd1009e09c87c106ea39ac1988027197618f20d4c1391ab625940b5412386fa1442050c0a10245069e12383010436089200dc01b005a0f5c682412189fe04841e4840f0526107a033c09f00ce1cd431f85630146140c2f485ef0b4e) (ReplayFast.packedGroup 6 0x24c1438d830516367415b828100423bea07ec065002633c40208021012e34440bc82a105fe368a07dc1471a5901f63bc807d0a5503960098cf108e612240728d2c81f311ac60440b7802633c40c98041004234b407981b3013e11cc05b86af0226202c1268695094e1c84506878d01ef37146d340b7802633c434c880a813f004c67880f30326010468b86b71c6a3a0c21781108133202c660406d81b63caa022c29718e22682012c47508f601b46d54013804a03dc04c8d2d002602dc6d38e31092613ec04f4025816e369c01280f7008a004c1db900b0639027e09f854c813302dc6d38ba1013200c407e80ff1c6502660128da501ee36ac010809907fe0b5204cc127016e369c01280f7008a004c5d0809f01323124027812509f209cc23486030c1632d204cc0f70131027e009809f0a8a36b204fc0f91aae03dc6d580130a6611dc1ab86bf1c6a1d0434784bb08a6027c022829d1222330207ccfad01ee049c01089ae817f00fc0ee40b7804a369407b8dab008a004c29983f9016e114c27c846901fe02fc69684791afa1cf438986b506de34ec0dc8dad03b636a205fc0b7004a03dc2298da51b560fe409f8d670282312401f80d700f21a2c3848408816f011405b8cc101f202fc69640f981ee36ac0128da507f211e41a380f7024e0f640098ba11c36126a05bc0f71b5600946d283f907b20114009853301f234b423c83470936145c28f8545016e359c07d8d5681f3004c012809309f603e420f40fb860a098207cc0f71b5600946d283f9008a0504624829d0d121c4c14b8dad1a6a0472012c0f71b560114009853302a6369c20d8cc1004a36a407c823b18920a74067868f08ea11e43688dad1a5a15140ea8d6704c2086207cc1531b4e03dc6d583fd020500960a98da701ee36ac7388c4907fa03dc7388c49008a106c66081531b4e01746d5829d0d121a3c35a86d10e7e0094229812501f203ec6968d5708f206e2012c0f71b56011400985331afa12ec696847501f204fc6d680251aae09846b3415382a603dc02280131f9e130c4868465085a37342d54153875a03fc07e8ba11c6503de0098ba11e8101160be8da5008a33040cf8d670336355c0d88013031614cc5d080f7189200fc06b81e30d9e1a3403c83ff02a503de0228cc10336355c0c5801302b636ac0a08d2d01ee14cc5d084171b52386c6d684d508ee108c0de417d808a04be20d8cc0820739c462440458206359c0228c4900262e8409781539e8236aa097c18b007203445d080971c361a6c6d686d11a6d040e0f98012808b011411d8da4819336bc1548d9c808b011406880d301923122022c013020636ac0a98d2d008a062c299854b1ace3ddc097415382a6040e0c78d2d0206068408ecd57002614cc1ff829d0d1e1b44130817c8207063c696818b0206369c1fc804502e60682081c1971ace02340c78d2d01f201140c580130a662e8404b869b0da2078c0db81b51b5a368c249837d02060cbc08e8c771f4214f4251418f802601140c58533012e1a6c368812f02f707cc6b34173853a03447c8416f8caa079a0abc5e10bde17a46ce8daf055219f20a9c1451b5502fe07c8910817b0a84066409f82a6312204cc07302dd004e05e8285013202f40ad8c4901ae0a346d2803f00263e9c18e84c7028a34b40d98e311b4e20041d18079068e1a24345847b0d821c843848dad078a158c125852f111e07442688d5702f61e340c78da9082e330204cc0bd02b6312406b8099034602fa04cc28d1b4a02f40ad8c49007e062c0098cc1012e1a64346829d100205cc2ce9003195d004e05e828d1b4a3e9c5d084cf02ae11cc0ad81451ace312469680d7007e026403c80130d121ad448e81b90616355c04f819d0ca1027e04f8522813305cc05e8fa702ae359c0a28d2d0366056c267828d1742200424185e90bde02646d68daf1b3a03f421582a91c1e312406b854712220cac6604013807e035c23980790d121a2c35a87090ee2004c1e24173804210d205ecfa71b560b4c1468da5041e31241ff80bd10f2221425a887e817b36ac7d382d315360a346d28dab041e31241ff80bd1f4e0b4c458802102e606a409c8a9906620dc42bc8604817b0a346d28dab041e31241ff8fa705a621dc1a9835906b602f454b833f0f9e07c42de8c39120102f67d3828d05a6083c6d28dab18920ffc01f88b108e62e841ac835b067e1e041788cc11a16022c02a8295017a367406c80790d121c4c2d485750c72085c3be826507de369a169c2d3205a0ae2169cdad205a0b4a16ac96518910b4e714863f1b560a346d282d51ace14d416984430b3a0fd46d342d582a604fc6248d2d07fe11dc1a342d3851a369429a84431b4e3d2c6d483a508463d34624803f07fe035c03c826905a31a24268872108150ae6714852f1962075425f428d883202fa142c1571acd09f63908406847701740108e20842f03f47d38ba10aa62ff465b862d11621a12107c02112c906860a08c4882fb04fc6b34101949a03b614581fa819f0ff46f8829c8193054c6b340c18572355a05fcba10ca1026624384810a49020e0d9806d829e34b2010c0cf1742038c0748cc1189200e4036807900421f5c4004021804236bc07780e91892038c660806d05ea17a401c80cf00f202ec635838d0b0e131c2d4406d804236bc0748c4901da)))) (q (q (q (ReplayFast.packedGroup 6 0x336a001c009004a000c0db81131b52004c6788045009a3304069880b049a1a6434a85071d4e01d468b815a808b044c6d4806d1b4a004c678800308460114660804d97423cca022c3a5101632042054009822636a40368da5000607640098cf1174236ac0228d57009a13440048f3301f101366d5801319e2044c6d4800300da36940228d5708460e94004804d018e02fc3a4404d839a14140898ba108e611d43cf8da71c620fd41db87a50aca2bea022c0f5031a13544d08c0b051d0096010804508e6013462480f7004a000a026c073008a11cc0368113009a20041fa85871f8501360368073008a11cc15080131b4a000c0ec802100f2369c718802d019a01340b34079802633c402480ab00f21a2415081131b52108c010843706de15d469680991b3a013404185ed0bbe135c12540839b5e170c04a806e809b044c6d481cd0f060302022c0ab002633c40368da50092044c6d480831a5a0114624804d011a369c4008110811b0a8401084891c620fd40168f971b46161c15a8dae809b07640098170808b020c69680991b3a0a840368da500061414089801319e2011407a8d57011a07343bd81891f72369c65c834707f202ea022c0831a5a02646ce8f491b0602c4055806d1b4a000c0db81131b52004c6788021008a366c15682af040e368c6d7867f1ef605a4368808d011614cc5b781e2808b020c69680991b3a0a840368da50006004c678808f013e36bc15a8da303a61dec6d3804d008a02ee0a78daa809b004c678818b03260134660409f822636a40018423002633c418b8169039a14cc6ab818d07b5026601082a705460aa46d18d9b1b5e023c7bd4083802633c468b80831892027c05b40839c6a1a3c75386cf01560a840098cf1000606dc010832d012a10d4299808303c902562f785e9019101b60ec801300da39c40b3406d80da39c462480951aae02340e680bb1b56026426881888177018c0898da90006108c0db8089004214d405e8490813302646d38e71012a355c05d81131b520e9c7388c4901ae018c0018423036e022435080bf8e46102a05dc1cd011a008405e409989123f3a04acc4901ae004c678806300da044c6d48003084606dc04484d504c60a3c36386c101721b2c15081e101070e2c1678edb1b3901b60098cf1032604ba001cdad0106044c6d480030842369c2128daf0012124c1c64009802607640b54003801236bc0418dab000602ec624806d1ce23692036c0091b5e020c6d58003017631246d683f91b4e1aec1c68cc108e6124c04f8d2c800700246d780951b4606d40418dab1b5a044c6d48089002633c4010806d189200ec06b81dd01ba1a2c34782ad0d2e1b441b1800303a233046ab818d018a0262036c0091b5e02546d180831b5a0764009802101fa03fc03682ad017e0d8a07fc0831b5a01a46d380651a5a124c6d5801319e23eac7188da508da116443a40fd9b5a020c0ec801301a6036c6608d9d01160c5c05fc1d502d501b60048daf012a368c0da81131b52022435086970d3e1b2c05b8003836a004c6788193102201b40f082811b3a0e2c0014009812a368c0da81131b5202240098cf1056a00246d280bf1982010406980fd0206037603180dc81fb004c67880bf1982064c06980091b4a02546d182b5036a020c6d58dad022636a404480fd1892018c1fe8ebd1b4e09fc7d58d2c81fb02fc660801319e2034c0048da5012a368c15a81b5010636b40ec81131b5202240b58fab1b4e01a435086971e8e03fc40840dd9cf2077205fc0090133106c6d24009812a368c15a81b5010636ac0898da90112004c67884590132312405f8009180a02da05fc1131b5202240418dab012a368c0da82b5013231240098cf10d7633040698deb0d41026603183ff01ae39e405f4095810607640098171002633c40418dab012a369422c8dad004202646d780dd0ad633040468c0501ea355a04cc01319e202546d280491b5a075c01085831b36076415780990ad202340458d57034a21a466087a71a2102660898da91b3636946ce8f471b0609dc3738729020d02560818dad03ae00842c18d9b010636ac0898da90112004c67880d7012a0ff405d8da71b5e3f3c7d582af08e6296c696409581ae004c678803b1b5a075c01085831b3607743458697083633040c9809504be0a046ce82bb103d020e04c8dad022636a40c78da7084201a4044801319e200842a08435051a200404185ef0bd236746d780db05521a8434b880b016f1aec66040999b5a004c67880b701fa312401d80d700f21a2c34b841b013103f608e80b7816e034c06b86a7198102de0898da9031e369c21083a702a636942a081970d9a1adc345801319e201240348089004201e462480830d420a840a78d2d01e604a405b808b019a0bfc0e88da31aae0d9476240b782a6004c6788da50092044c6d4818f1b4e10841d38541032e1a2c03c8c49029e34b4660841f032602dc28187bf01f9065e3848723002633c402481131b52102c1e284d10ac6092c2944153831e369c0898da9002633c423984851a76054c696418f8042004c03e417d86d614a203ec4830a8210d4718877900fa13d413a81798b3a133a0adc0631a5a053c62441539c6e345a09fc31108f61afc38e8f7e823b00847d940c1802633c40e381cd0182359a089cba119a104466f8807881ff) (ReplayFast.packedGroup 6 0x20744ef807305ba2822039c72d06a216b446a8dd3198901b6323853117f604c2026cccd114500ee03a8ccd151226ec01d8a8d0106228c026810d00da07c432d8a94809b0d4c52982ef151e0e0c3c4807d00f500ee039804d0c1e00ec1a08e24809b2a24026863100f1022e63f88a2810726ec015806c809b26ec49b8067151a01342ce8a8a80fb08cc49b40798076401203ac8d7137501ce4dd806d86a6294a026ca310c4e093c17e823318822a3403686f70eca0c4c1b3835f18fa0132036c233135501361af83610aba0d04011403b8fd229e430784a50996298c6628649009a01b454587310c4a0f8c49b803b00e62a242aa8cb718fe0e02039c3c106d901b62528cc508721174086803a809b26ec5318cc500da24da01dc93706821fa401d804d14f2132c5318cc5137601b454580731462097400c40738fd201341ba83730a5e01341ba8a8f06e618c43f48a790076298c49b8341099633144dd806d15160f8c307807307ea37a42878d97150101ce53c8a6315160f8c477810f1a02340c6418c770a1e226c1fb8a80809b1fa453c803b14c624dc1a084cb198a26ec0368a8b07c6013408288ef021e0fd4680406d8b36091c544404d926e00ec4dd8a31099633143f483411516093c001830f1ac21ec45478397104607c44e0810f11dd00ee1a089371cb6087c5188a8b0013093c00187b104cd001e00385190819001e0048007099a1132004c5190012073c0c34009801220ac2be85a88013001c24785f91e821132003c009094200ec28c8007116a168a003c82b000e146461a85a1007718448084009801200ec0fc83368077002428c84f1089a00ec02683350e2a19ac1bc858b030610cc0178e471a5e01b2026c519081a13c47f5804d08661134036c4cd0b41013602680090b160e72026c0090bda0af473a403b8a32013476b86690cd60af4077803a809b1134004882b06f2162c1bb81eb01de01d2004c4f10a3201b4026807309ce20ac32885f90012123c0f685b105ce038c14d404d80da20ac11b817f009a0ddc0f5859700eb057475f40738c06113c304866880db13c427485fd0ca101362cb8ed6809331344ad899d045e287a01dc60309dd00c60188ccd05e500c650d803b140600c44fa84ab07c21e243968ac313c900ee50d803b142619c40158047867612c201dc03113ea286c01d83c100dd011621d83ba807700c44fa84b504b6286a018cdd305e500b622081810dc60f4424b402587aa048c82340218862165200cc24f0005005e21d81aa8027186435e857a8013146424782c90cd1000e00b8c490012000c6b381131b5202240098cf100420a346d2801908e600946d68423005a0ffc6d584890a9634b421a80f3038202542f7885f01b23672016c0251b5a00640098cf1002e312400480031ace008401680e51c6a1a3c61f80d90a961e646ce402d8032004c1468cf11b4a36ac22c801702da04cc4cb81131b5200946d68423074a312401d80031ace0f0c38387110e421a4c20580c3053a13446ab82531981009600c80170012004c249848302d9006600b80090006359c00980211c6200b401883b7008a00946d681cb0a8a389c03e8f3d0a5e006410081f7027901160048e31076e0fd41468da5002e31240018d67002600841ff8dab0a9610d41d98178804b005c6248ba1004a0a747998cc0804b044c6d48423001238c4018828d1b4a0e940098cf1002e312401d80031ace1a2434587210e120f1420580c30ac613446ab824b038a06140f98268802f000c6b381611ce2000c6b380fb1b5636940108eb31b0602dc0098cf101e6019422c81131b520e9402480031ace022402283c7008e005c33986770de21adc3588d43022a36b41198024808f044c6d483a5002633c422c8049008a0f1c07980031ace08b411581150d561acc35a86f11a86055c7138dac808b004c67880f300ca11640898da9074a01240018d6701121c3c383870d0de21ad433786b11a8604546d68229004b055c7134009804a000c6b38009022636a46d383a7002633c40a38c49029600ec6d580cf07fa3304056841b0e1234c46d240258006359c00481c71b4e004c0108473004a01146d584751b5a011c1008f3d0a5e3fec71486db0562000c6b381c7022635dc3cf8fd0808f369c0228dab08ea36b400185451acd01160018d6702960022012c0031ace00240a58024803336ac15c8018804b000c6b381f108e6369c0018d670012071c08980251aee1e7c02284f709d901166d584751b5a11cc0018f3d1acd00960018d670012071c23980251b4e36ac23a8dad008a31241fe804706660134660808b0a5e0dec2bc404d8006359c0898da91b4e0e9c210829d05a23cf2023cda71b56009462483fd002633c401d818b008e05cc66040478006359c6d38dab08ea36b423981130332037c2768f3c808b000c0bd40258006359c0a380099b4e000c6b38d2d0012009423c81611b5500960898da91b4e0e9c2108025022636a46d38d2d074e1084004801319e203cc03480031ace02240108dd71b463acc6c18047080e1c9433a82070b0a366a004c28d001100963d486b68013004c6788c49007634b407981131b52369c1d384210006359c6d28801027e00246d6847308f2072c6d585431e7a14bc268878d0e4a1c2c1e28563049500260248f7f0e321c7471a86930152)) (q (ReplayFast.packedGroup 6 0x89c01780470f121bcc17685530c2218ec1e6860d0c160be43fb846e80630cec2f9402f80621ba401740318b8e003c0188553005e011c3c88757118a023c2598315199a0e4c1598032811f00bc2e3800f0062154c7fa863b008e1e443ab823d006727ec29b4031808e1e3c34080330f8209542df85e3006100ce0478553005e3fd4023878f0d020aac056803310e502b64af82d7122900ce11c883f079a047a017c02f04a2003c31f88b1008e1e443ab803303b214e42828e6d015900ce0178033067602b2019c0ad06ea0e6a017c2510c7e22c42a980470f221d5c0178599006603740ec80bb016e0e7a05dc0470f221d5c128863f116203740ec80ba81bb14ec00740bb8c76154c128863f099e00cc0b88ccd01b900ce19d802f8c2202ec017803304f2393c22840bb808e1e44128800f01762054407882f058e202205dc2510c7e22c42a9863b0be6003c30880470f221d5c5488ccd017608c44fd40bb8a6e003a047c5990061011e04786430c36011c05386191402373c28d408f814e011c321861b0176373c04740bb808e190c30c861b013d029e3238383008e19ec02383830c8e36c41d740479f4e191c05d8047014d02ee07182150175038e02386430c32042206fc4b9198902ee06f8047808e191c25283830c7e02ec55040df8706275a06ec611098901c60cc87ea800f001c03840d3800e070a002c0070009033e00381ba819b001c22b40c9800e30ea063c0070ee50316003885e8173001c05c40c3800e1a7a060c0071d7902fe0038796808301045e240bd8ab2173a050c79d014102de2d580e71f663d242b940af84b21b24561408989960252042c51105d6183c2eb86f905823ccc14d40819b9602dc2fb406d8102021412589dd0b322b2430c806d05d214fc61987870dea03ac51c82fb049e0c4c1af8c1708950216505834d150d020652889cc80db27741ac86fe8083014c5a7402d836e064c1ef804106aa3b1a013c34d0bb10036315821a800f001c1a980bf000f009c003806d0c3a1fec1a68830800f009c0038383001a0204416400d804e001c006802c8103009c0038383018100366e7800c80db001c3218026801b30cc4124007805a009c003802b017a33346174007800e0d641a787fe800f00b40368c2f0f1200340408dd3069a009c3a18085011221347ed885309ee001c061803a800f0d3404480850e863f6c4298027202e001c2fe85fb0c822192040c789001a1d0c04080850112374c4068fdb102e031480b85fd015e165c38140c5811202143a1880d1fb6205c27b8027001e030e25a8567014610441de841e80db1fd41a687ee801b02f406187ff001a0d3c3f7400d81020034158882c801b1e243c38e030e86009c0408085011201b400784db001a205a036c7ff0c22405c03640c3817a0d34666835b0f7503061a68864804f009c3e48803017f0d2c3ff40bd90b20d34410402d90860d344014027804e00b4045c4cd0129009e013808b005a02f440b834d10a502f604a84cb0fd202f41a680be817b02f43a287390e5e204c403880d087a141c62b84eb0f7102fe05e87450e721cbc4268851109210ec2838c5709d621642cd8824817b02140448fdb1bfe2222045c08b115901b61a887b4804f009c016c829069a2182013c60f004e365c61540278c1e365c6164015804e00541408336802b0d64140855d002a0d3c4dc85090c2e1bec4d9401580da13fc00a88bb005901b6140855d026212d40364027872a0056155801506ba00ac1ac80bd025a191c25282ef0676009c46840bd8c7e00ac1ac80bd00e61f042df878f0d0231d46e780bf188224aa05fc02b0f8216fc1ac863f017a01cc3c786810512179205ec0eb005502ee19d8026816f05dc1f940b19df20a7a048c091023102b6666887281572d3c32840a984260da2050cd710f620a6204ac341012901661eb8059053d027e1a68a7c81330d6c37e40958aee1932008c3530021023e1a68353149d02362c7879c80f7077c6ac400d999a003203cc43f04490136300804c80e700c45134071807a0ea2026c5fb0269004e26c8a64801f013450a8c1d001e284c00980710056023a038c55d183a003c50982e9103a0a0c19d802306e21442009c013009a285403d8c1c809b30740078a13125201c450b89df00e6284430f87e90b3e01345074073801e16745094071983a1fa40078a13183a20742ce8a111252277c19e89a90b3e283c313804d80e20232007c08b142a003c60e802b00270134507400f942a178460e803b002628446e78a1700f2283c1a8800f11a9004e60e85750c32004c0398a0e811f1664507408d998a0f044fe88c10489020e30885d100fb33447f9407b802600aa03cc03b199a227a039c03b0c861e1c7018a13142201cc50b86590b820d7c3bb82cd06a2352c46a40738f8216fc73683750c2200ec30c8b0b01d6284c3bb82cd11460e743e38ebb03960d8c14d4013942201cc3e085bf0aa21864075892914261ddc009826b188101ce5088a250f1e1a0401d889f1882089c03980a30a4e336450940738ac60382007c00f07061e1c70187890e861cb431f8563103a01cc2ac8079141201ec050807d13fa31a42df82f703fa0e4a03ec613087e08942af407b8c7e1aa46624079942a0e0c3c78681142601d6687832880e728546e78a1707061e245078a150076) (ReplayFast.packedGroup 6 0x184c20d8e19075a3f3c00d834518aa0164003805100b62d045aa8325005a0a843418b8680a32e640378b4880830014008806503de00ac3088613176e0ff402e8bb3075a0c240c8842d00b2016a002c613000a00ec2fe85f90c1e07bc21684630826371c70c40078b1e01aa002c1ef085a01940f7803b002e058c3078613099e0544239815d000a018c0158b7f16b22d1c06c85e90382336c5c58ea7055210ac06040058076183c309815d099e11cc2fe85f908c6054403281ef002e00ac06b81b7000a2d145a685e916ae0aa42158007018e03245a4830b011a2d2a002c017036e183c30984cf08e600ec0a8806503de018c0158041065a1a2434686b519b62d7c2f4800516d9010601d85fd0bf2183c309846302a20194015861100822d7c13785a70b1e2d72020c60f0c26133c239803b0bfa17e423180650056193c0798d170d6e3a9c34b880b00822cdc20f826f00a22cd2020c06501ae005c0f7802b0c22183c20b8041176a17a42d384230b1e02b45dd8b9e8083005c0db806501ae018c308860f04de0104124806a8083184477980a9173a2e9c2118086802f00ec03281ef002e2dac020815117cd01060158bb90022019430983ff07fa2f545ee841b06123b645a18b9b00d603b200bc5f90c1e184c2fe8127002e2f9c24e842d1161005e093802b17721844307801704de169c5d5858f067201ca00bc163171206cc0158bb90bd22fac15480d900221784307801717aa00fc1fd80cf00da2f74212838b17c6400c7a580510aea11cc5d58f631c11005e0158bb90552104c20d8be3002e2d0a01dc0a717022f1c01d806503de02bc2168011036e00ac5d680d900c6193c3078613099e051424481371bca02ac5e083fb177e104c02085111786202c15090150d2902be00880a700ca18443098bc507fe0ff45df8bc1002605c2053c065007600ac5d6861302962f1400883ff07fa2efc5e0830900823b640808b9080df183c309806e811f12a4029406d81b20b7a01dc06d00ca07bc5e3847300562d845d681c10bd22f24154842b00c600ac5d680d901861a2405c8e350c9e01fc66d80c9172202ac01d800280e7183c309808e80db07bc3078613085a22c40f7842d0c1e184c2678bc480cb193c2fc860f0c2617f45938073161e0194592849d08ee014c58688b100da1532032c0650c2607bc307808f885a133a032c073164e11cc5878b1b038201940158b1903de058c0ae8b13161a336c75385e916520016215800480eb1c5c22a83ec80e72c6c327860f0c2605440a48143164a1534586806f80a611cc458406d82aa2c6a035c06b00da2c541378b8c80db09c41f3406b80562c645c7826d173d011e01586110426011a02fc143163501760158b1907fe2ec2000cb4b0086000202dc0110c26020c11a404b805603640688b36807b00f458f804b1629011e1a4823e808b017c0158611047e3f1420d80b080832efc20d8b38807b00fc01e8b928077016c4a8402b8c22183c6fe402788e605042448040802f1094104401380ba3bc2004c57500110046289886d184e004427e853105022b5c7f580130056009c2d5401190da309c0088ccd00250046298803b00d600440378c2715ae00ac0478047002e33d41c840178f1e1a043c487430e5a00ec2988c27008a0d3452e8a67002e01d453040458f1e1a0456b803b00d6003c4ec89e30ab2011403a89dc80230a040358653184e2b5c03e8013002200aa01dc03b00da003a01dc34d007601b66138e53068e2b5c035861708bd01ae4368ad700d63baa013c33b03fe1f3c09d401195ae011c7248e11095e26244c089850c8201144c1400d804e3334006806700d60902006c00d09ba01b2006c01100d601cc05384b5001a011c3c887570f1e1a0403583eb0ce1020e25b80de80e7009c216863f09fa3fac2d5406d80d617ca013c06b10e500460358b76801b00342fc8e04801b0034035802713920d4c008800d00d618ac01386150c8a18dc4e4806713e2020c039878f0d020b5c49240278c6e0034033806b002218d430a802700da02bc32287910eae039433040af8022003431b8067004e01b403586350c56020c03980e306a60fa4553406d80d602bc315806d01062ab4039406d80d602bc03686330c6a30c457c8afd15d62aac1f1873b069618a2072c6a50cf1038e006806b014d02be300860310fa19747f8400d8c5600344fb802700e602bc03e8a1c815f18ac49686370c6612f431a8a05135a02bc4f340278c5618cc2f085a8801b009c666800c804f009c315847e804f038c013862b0c6612f42ad80e50872306a072c62b0c6a22f2071c62b0c6e0f22013c62b1271004631a862b004e18d4315816f00d60042013c02702dd01ae035807d0c2218fc6688322818b17a401040b781e60332035c0e3018a00ac035837903d217541838e0f03a217e4334406b818a00ac2ea80e30a0601ac0fa80b680b3315402c40e3817603161cc863f04aa16aa010c0210ccd02ee0158704816f1ff47ac841d0b2a199a056c1c10189029e60c800e804b17a4012407d8bd2184403e409f813e2802047c65318ce029a019c6d1017100be6668033005e011c3c4872d0f220d341ad8895113a309c16587bd04a2232c01d82c705620c62019cab5066e00bc1a68ab50a9e00cc27c84f300760d6c16583e911d900ce2a98ff50472))) (q (q (ReplayFast.packedGroup 6 0x3431d801b04060a4c54c83310272182c51e802b0756161c697401b8062002a003c079000d002e12880110036003404180210ae2333400580031146095c13d40398e0a18fc2b185ab0ac618fc2d380338066371a00ec01d000500de42b808480030004040403380023342016c00109bd00ae0008d94803700846e9801b118a046c19b4029803e0e7a013c0010ca1008600d8ccd0036004401085551fea33dc1de889d1036094425b864711461e243c787910e5a1c7c3408757079e178c2f3840108c2009c29b81b701b607846b282a900d200ca010c02105e5009e1ad819501b9009627a8002804301f400dc0670036090200ec0011c9d006e05d80178002383a001c0011c1e000a00ac0011c09004e1e08010800f153c2a48555087e13fc2698320800b07f4048400380060d343b0400391da0d6c4dc400183de000c00081590026004400384a50056385c0a686bb006e057c0028b8f166601445ad8b4916f60354299808f032631b2002c00100561aec009829f000e10b402d40038022001c000800317820fe47388bbe800700040748f47000628ec718400380562eb45c88001000e06fc001826b040a129400285fb0bf217f4239802716c212740308bbd03ae160c2db400780023d1c07480010056193c30886bb1c420a7c027801702ca057c0038b99168200545c3401780560a7c000864f0c222f145c880ab167205845c08015835a0842003c00102ca001a009ce0d0001001e0ac8b54800b17a40f740019bf6001c00880130bf21294309860f116217f400283fd003a127c03783ff005600545a88b4d083638641848ed90aea00040284015800e0044009800507fa00741ff81ef0bd217e425286130c1e22c42fe849f08e621dc0158359067e00541488ddd16c62f5c5df82a902aa005c5c184170146006c5e8401d80de184c30788b109262d4c0a18bc08027001c0f78013161e10b4037805f1619004e003801103de17e40938013163e0fe459085e9003a0fd476e84e0803b07bc239842d000e014c586802b163207bc2f48b2905522c6c307861310ee05545898359067e005400b841701462c8c00dc125084a03c40664017805618440854015805601545f84013800e12940f786110bf2183c30985fd085a22c4037849f00262c32003c0071636001c59280050c26183c00b8b210a82133c2428b0f03de17a4594842900562c64154847302c6057458980b71619001e01586110c26005400d8017176e2f4c48583ad1c322d0462a800701da2e6200bc0050a82005a00dc015000a00ac307861300362edc2418541099d006e00a800503de184421680170036400c20b85750b1e2d045d4826f00862e6411f828103f5006e002801503de10b400b85e917d20aa4308860f17c20e942d381ef0bc215d443140178c1e184c24184ce802b004400281ef0bc200ac32786110c1e184c00d80150076005c1fd8bb30a8217a42678bdf090a0aa45b2801d172a09c41928b3d082e2f645e0842502c602fc5c2401d80560fec5d981ef0bd22f7c1548431007e00ec00285e10c22184c010826f003a08fc3d78bc1174a15e428886e505fe0a0404e854701521b545c281af1796082c59e402180560fec5d980d9007e184403b86910de23e6c16d401d80562ecc137801d1749005e008803b0c261844327801b000a07bc015860f17622f3c2a0843101b217a42678bd708e61214154842916c621c45ba86e5002e09c41378b931746007615f8046802f2d8c0158bb103de17a45eb82a9000a178400b803d172601b405f832507162e0c0388b3a802f00ac5d881ef0bd22f5c15480d9000a178430980171676015c7ca828101460b6c45986ed16a21a3405940178c9e184404981fb083e0a0418684e50136145200ac02b0c22184c00a8bb308362cf400b81fb05020a2c1068b94802f00ac5d98271008a2e5200ac1ef085a07bc21880050c1e184c308864f0036007400a84cf0bf617e42f480171f6e0c9c1628948802f07bc2f4841b0096104c002860f0c26133c24284730c22007428280170a5a28f401480cb035e0084012802b0c22183c022829f044625541e580e118b20122012c3a7084218443078075063500860158bb517ca2d9c5bc82a9085221c200bc41b0096104c3078613099e11cc308801d0c9e00ac2fe84d10bd6062c00b8bb5167e00e404b86990d1a01fc0228b96802f18443078421074e1e3403a8724802b00140f7802b0c9e17e42fe8bb7085a104c20d80d917c22d0401c801502fa127c6b984d10bd61e340c5840e802b07bc2f485f900420094441400583de193c30885f90c1e184c2fe80650022005c002802d093200ec209841b085a139c4588bdb17c22d0421383a70bd2199409080b5002a1db413e8694807715841ff83fd179d00b6002803b03de17e401680411dba02f41fa40418c9e15342fc85fd088d00b60208005002e004401d806503de193c30885f90c2617f401685e900b219941da84e700ba2f4c0318edd02422ea41e0826f0485018e02081ef00ca001401685e90076005c02c86110c1e1a8a02ec0110bf2183c30985fd07fe22c4037805d0939016600885e10bf217f471883f3093a15d42c7805907fe01bc02ec14316a1016606c80630c1e2f4c5d48be9007e034c5e6831f06860e2c152402d8082001400b806503de1784015864f0c22) (ReplayFast.packedGroup 4 0x4c0168095094a167c1288a0311b628845148f61001e1894285802500221cdc39c872d0e861d5403d8dc0803300b400a800f066e0074009801911b2027c4df817500150066002802d012a00541a0800f003a12940068815067a02844d38019124d00362838625001a1d444024013800a000c016802b119e27ac4f882511ec2003c0128df50015000e0028f61000a022c00783410062004c0018001005a0094201841900363782018c005000600c4019c08b001d00c6002802b000227e401689eb0682197c017c005012a12943e7802303b20d7c5424003800a0d04045800f0006001c015889c800f001404a84a50026159c3a9822080070014045800f005600b404a84a5140627d421c801308b61cac701802f1ec2001c0128a290c42000c399402f8ac61692016c7e9000900ae04480048043166c002401b8a0e14245034011801a11f2001c40515e2000a005c00b141900361f18010801712b400840038822000a003c02d0dbd000600b800101d621ca000c0050002005405285e90b910006002862b0066131c00080070b3e00dc2f94007800a18ac08b80c4800b005c10d8007000a18fc03e85a8800b0014003c01700710016128800b005e15242ac8007152200142c381a70a92153c01a830101221122002c0051fe5001e005802f000e)) (q (ReplayFast.packedGroup 3 0x9c0e482e3082a0e240a5804d0b69002600280950006152c6034003843a000a003c00b066d000e002808b00510006001835b0002002c17980050016000c1a687bd067a2384003859b013200242f84007801a00ac00580030c46001c44e400d802a000c453800b83e200141cf800b0116007a005c1f10439000e0028c7f0016000c0108890801700140168095094a004c00c8011003609447b0800f004a002c50382c3013d002e0028095094a003400588d902ea26fa00dc00500220064001802d012a12944ff8a19143e0b840194011800a006419b8003005a00444ff8a1b143e022c002800f068200ba008c0050032) (ReplayFast.packedGroup 0 0x2e21cc0028341000a02540018001000e04ac004859d0046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27439 : (runProg 6 (evenMask 217) (s27439,get4 s27439 0) p27439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h102 h103 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4260 u90 90) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,(R Z5385 u90 90),Z808,Z808⟩,⟨(R (R Z1839 u40 40) u52 52),Z6728,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u121 Z2955 121)⟩,⟨⟨Z194,(R Z4490 u100 100),Z194,Z194⟩,⟨Z1076,(R Z5559 u93 93),Z1076,Z1076⟩,⟨Z2217,Z6878,Z2217,Z2217⟩,Z3335⟩,⟨⟨(R u65 Z424 65),(R Z5000 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5837,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),(R Z7130 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3609⟩,⟨⟨Z632,(R Z5248 u100 100),Z632,Z632⟩,⟨(R Z1601 u93 93),(R Z6310 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 Z2642 116),Z7468,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4291 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5409 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z6757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3030 57)⟩,⟨⟨Z290,Z4610,Z290,Z290⟩,⟨Z1129,Z5615,Z1129,Z1129⟩,⟨Z2240,Z6900,Z2240,Z2240⟩,Z3384⟩,⟨⟨(R u76 Z481 76),(R Z5072 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1375,Z6002,Z1375,Z1375⟩,⟨Z2437,Z7181,Z2437,Z2437⟩,Z3661⟩,⟨⟨Z693,(R Z5314 u90 90),Z693,Z693⟩,⟨Z1659,(R Z6410 u28 28),Z1659,Z1659⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7584,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4362,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),Z5471,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2115 121),Z6799,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z4923 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5673 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2272 76),(R Z6961 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3441⟩,⟨⟨(R u76 Z574 76),(R (R Z5128 u84 84) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1439 76),Z6086,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u104 Z2485 104),(R Z7254 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3732⟩,⟨⟨(R u7 Z723 7),(R (R Z5337 u90 90) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R Z6542 u28 28),Z1726,Z1726⟩,⟨Z2830,Z7631,Z2830,Z2830⟩,Z4082⟩⟩,⟨⟨⟨Z88,(R Z4415 u93 93),Z88,Z88⟩,⟨(R Z964 u84 84),(R (R Z5524 u93 93) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6833,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3256⟩,⟨⟨(R u71 Z363 71),(R Z4952 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,Z5772,Z1210,Z1210⟩,⟨Z2330,Z7060,Z2330,Z2330⟩,Z3517⟩,⟨⟨(R u76 Z590 76),(R (R Z5196 u90 90) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1554,(R Z6194 u28 28),Z1554,Z1554⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7400,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3782⟩,⟨⟨(R Z779 u12 12),(R (R Z5357 u90 90) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1771,Z6658,Z1771,Z1771⟩,⟨Z2878,(R Z7745 u28 28),Z2878,Z2878⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4268 u90 90) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z819 1),(R Z5390 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6733,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4555,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5566 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2224,Z6886,Z2224,Z2224⟩,Z3351⟩,⟨⟨(R u65 Z431 65),Z5018,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5852,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2404,Z7145,Z2404,Z2404⟩,Z3633⟩,⟨⟨(R Z651 u93 93),(R Z5257 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1605 u93 93),Z6338,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2646 116),Z7501,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4307 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z866,(R Z5416 u90 90),Z866,Z866⟩,⟨(R u7 Z1996 7),Z6764,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z304 7),Z4654,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5623,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2244,(R Z6922 u28 28),Z2244,Z2244⟩,Z3390⟩,⟨⟨(R Z514 u12 12),(R (R Z5081 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1381,Z6026,Z1381,Z1381⟩,⟨(R Z2448 u103 103),Z7208,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3670⟩,⟨⟨(R Z702 u94 94),(R Z5320 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1674 1),Z6434,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z7591 u28 28),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3899⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4375 u93 93) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,Z5502,Z917,Z917⟩,⟨(R u121 Z2123 121),(R Z6808 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z328 71),(R (R Z4938 u90 90) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z5682 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2281 76),Z6968,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3447⟩,⟨⟨(R u76 Z578 76),(R Z5148 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1473 u61 61),Z6114,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u104 Z2495 104),Z7272,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3752⟩,⟨⟨(R u71 Z739 71),(R Z5342 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1743 102),(R Z6566 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2849 u53 53),(R Z7690 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z4098⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4432,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R (R Z5529 u93 93) u100 100),Z969,Z969⟩,⟨Z2183,(R Z6842 u28 28),Z2183,Z2183⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4969 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1223,Z5788,Z1223,Z1223⟩,⟨(R Z2344 u125 125),Z7074,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3545⟩,⟨⟨(R u76 Z594 76),(R Z5201 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1563,Z6218,Z1563,Z1563⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7415,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3818⟩,⟨⟨Z787,(R (R Z5362 u90 90) u100 100),Z787,Z787⟩,⟨Z1789,Z6698,Z1789,Z1789⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z7751 u28 28),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4278 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R Z5398 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6741,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4566,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5575 u93 93),Z1105,Z1105⟩,⟨Z2232,Z6890,Z2232,Z2232⟩,Z3357⟩,⟨⟨(R Z461 u12 12),Z5040,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1361,Z5966,Z1361,Z1361⟩,⟨Z2423,Z7151,Z2423,Z2423⟩,Z3641⟩,⟨⟨Z657,Z5272,Z657,Z657⟩,⟨Z1637,(R Z6362 u28 28),Z1637,Z1637⟩,⟨Z2651,Z7514,Z2651,Z2651⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4315 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,(R Z5424 u93 93),Z877,Z877⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6782,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z312 7),Z4674,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),Z5636,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2250,Z6935,Z2250,Z2250⟩,Z3417⟩,⟨⟨Z519,(R (R Z5102 u84 84) u93 93),Z519,Z519⟩,⟨Z1388,Z6042,Z1388,Z1388⟩,⟨(R Z2453 u103 103),Z7220,(R Z2453 u103 103),(R Z2453 u103 103)⟩,Z3712⟩,⟨⟨(R u7 Z707 7),(R (R Z5327 u90 90) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z6502,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2761 117),Z7605,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4387 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,(R Z5513 u93 93),Z928,Z928⟩,⟨Z2131,Z6814,Z2131,Z2131⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z335 7),(R Z4943 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,(R Z5692 u100 100),Z1193,Z1193⟩,⟨Z2295,(R Z6994 u28 28),Z2295,Z2295⟩,Z3472⟩,⟨⟨(R u76 Z582 76),(R Z5155 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6138,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2509 57),(R Z7297 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3758⟩,⟨⟨(R u71 Z746 71),(R Z5346 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1756 102),Z6606,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u117 Z2853 117),Z7708,(R u117 Z2853 117),(R u117 Z2853 117)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4450,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R Z5544 u93 93),Z982,Z982⟩,⟨Z2188,Z6852,Z2188,Z2188⟩,Z3318⟩,⟨⟨Z387,(R Z4973 u93 93),Z387,Z387⟩,⟨(R Z1231 u84 84),Z5800,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u126 Z2377 126),(R Z7097 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3550⟩,⟨⟨(R u76 Z598 76),(R Z5222 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1584,Z6238,Z1584,Z1584⟩,⟨(R u116 Z2602 116),Z7437,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3825⟩,⟨⟨(R u76 Z796 76),(R Z5376 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6715,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u57 Z2940 57),Z7769,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4284 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5403 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6747,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z270 u38 38),Z4594,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5591 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2236,Z6894,Z2236,Z2236⟩,Z3375⟩,⟨⟨(R u76 Z467 76),(R (R Z5061 u84 84) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1369,Z5986,Z1369,Z1369⟩,⟨Z2430,Z7157,Z2430,Z2430⟩,Z3647⟩,⟨⟨Z680,Z5296,Z680,Z680⟩,⟨(R (R Z1654 u94 94) u128 128),Z6386,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2693 116),Z7548,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4330,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R Z5446 u100 100),Z897,Z897⟩,⟨(R u57 Z2086 57),Z6787,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4907 u84 84) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5666 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2259,Z6940,Z2259,Z2259⟩,Z3425⟩,⟨⟨(R u76 Z529 76),(R (R Z5113 u84 84) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1392,(R Z6062 u28 28),Z1392,Z1392⟩,⟨(R (R Z2477 u46 46) u64 64),Z7244,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3719⟩,⟨⟨(R u7 Z716 7),(R (R Z5332 u90 90) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z6522,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7614,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4399 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,(R Z5518 u93 93),Z942,Z942⟩,⟨Z2151,Z6823,Z2151,Z2151⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z4947 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,Z5755,Z1203,Z1203⟩,⟨(R (R Z2318 u46 46) u61 61),Z7046,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R u76 Z586 76),(R Z5181 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6174,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7353 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3763⟩,⟨⟨Z758,(R (R Z5353 u90 90) u100 100),Z758,Z758⟩,⟨Z1765,Z6630,Z1765,Z1765⟩,⟨(R u117 Z2862 117),Z7727,(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4476 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1049 u53 53),(R Z5552 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2198,Z6860,Z2198,Z2198⟩,Z3324⟩,⟨⟨(R u65 Z415 65),(R Z4978 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5817,Z1235,Z1235⟩,⟨(R u126 Z2386 126),Z7106,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3575⟩,⟨⟨Z620,(R Z5228 u93 93),Z620,Z620⟩,⟨Z1589,Z6270,Z1589,Z1589⟩,⟨Z2632,Z7454,Z2632,Z2632⟩,Z3829⟩,⟨⟨Z800,(R Z5381 u90 90),Z800,Z800⟩,⟨Z1820,(R Z6721 u28 28),Z1820,Z1820⟩,⟨(R u121 Z2949 121),Z7800,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4263 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5387 u90 90),Z811,Z811⟩,⟨(R Z1842 u52 52),Z6730,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5560 u93 93),Z1077,Z1077⟩,⟨Z2220,Z6880,Z2220,Z2220⟩,Z3337⟩,⟨⟨(R u65 Z427 65),Z5012,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5841,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7134 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3611⟩,⟨⟨(R Z646 u93 93),(R Z5250 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1602 u93 93),Z6318,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 Z2643 116),(R Z7491 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4294 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z5410 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z6758,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u102 Z293 102),Z4614,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1132 7),Z5618,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2241,Z6909,Z2241,Z2241⟩,Z3385⟩,⟨⟨Z484,(R (R (R Z5076 u84 84) u90 90) u100 100),Z484,Z484⟩,⟨Z1376,Z6006,Z1376,Z1376⟩,⟨Z2439,Z7194,Z2439,Z2439⟩,Z3663⟩,⟨⟨Z696,(R (R Z5315 u90 90) u100 100),Z696,Z696⟩,⟨(R u1 Z1663 1),Z6418,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7588 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4371 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5488,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z6800,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z324 71),Z4927,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z5678 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2274,Z6963,Z2274,Z2274⟩,Z3443⟩,⟨⟨(R u76 Z575 76),(R (R Z5129 u84 84) u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6090,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2487,Z7265,Z2487,Z2487⟩,Z3735⟩,⟨⟨(R u7 Z725 7),(R (R Z5338 u90 90) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u38 38),(R Z6546 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2832,(R Z7643 u28 28),Z2832,Z2832⟩,Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5525 u93 93) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2164,Z6835,Z2164,Z2164⟩,Z3257⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4957,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1212,Z5773,Z1212,Z1212⟩,⟨Z2334,Z7061,Z2334,Z2334⟩,Z3519⟩,⟨⟨(R u76 Z591 76),(R Z5198 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1557,Z6202,Z1557,Z1557⟩,⟨Z2560,Z7402,Z2560,Z2560⟩,Z3784⟩,⟨⟨(R Z780 u12 12),(R (R Z5358 u90 90) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1773,Z6662,Z1773,Z1773⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z7747 u28 28),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4274 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z821 1),(R Z5394 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1897 u53 53),Z6735,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4556,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5567 u93 93),Z1088,Z1088⟩,⟨Z2226,Z6887,Z2226,Z2226⟩,Z3352⟩,⟨⟨Z436,Z5023,Z436,Z436⟩,⟨Z1341,Z5954,Z1341,Z1341⟩,⟨Z2407,Z7146,Z2407,Z2407⟩,Z3635⟩,⟨⟨Z652,Z5268,Z652,Z652⟩,⟨Z1606,Z6346,Z1606,Z1606⟩,⟨(R u116 Z2647 116),Z7503,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4308 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z868,(R Z5418 u93 93),Z868,Z868⟩,⟨(R u7 Z1997 7),(R Z6769 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z305 7),Z4666,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5626,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z6924,Z2245,Z2245⟩,Z3412⟩,⟨⟨(R Z515 u12 12),(R (R Z5083 u84 84) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1384,Z6030,Z1384,Z1384⟩,⟨(R Z2449 u103 103),Z7211,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3707⟩,⟨⟨(R Z703 u94 94),(R Z5322 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1675 1),Z6438,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z7593 u28 28),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4376 u93 93) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z919,(R (R Z5509 u93 93) u100 100),Z919,Z919⟩,⟨(R u121 Z2125 121),Z6810,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z330 71),(R Z4939 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R Z5686 u100 100),Z1177,Z1177⟩,⟨(R u76 Z2284 76),Z6984,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3469⟩,⟨⟨(R u76 Z579 76),(R Z5149 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6118,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u104 Z2498 104),Z7274,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3754⟩,⟨⟨(R u71 Z740 71),(R Z5343 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1744 102),Z6574,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2850,(R Z7693 u28 28),Z2850,Z2850⟩,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4434,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R (R Z5530 u93 93) u100 100),Z971,Z971⟩,⟨Z2185,(R Z6844 u28 28),Z2185,Z2185⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z368 71),(R Z4970 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1224,Z5790,Z1224,Z1224⟩,⟨(R Z2345 u125 125),Z7075,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3546⟩,⟨⟨(R u76 Z595 76),(R Z5202 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1566,Z6222,Z1566,Z1566⟩,⟨(R (R Z2584 u52 52) u58 58),Z7416,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3821⟩,⟨⟨Z788,(R Z5373 u90 90),Z788,Z788⟩,⟨Z1790,Z6706,Z1790,Z1790⟩,⟨(R u116 Z2911 116),(R Z7753 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4186 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4279 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5400 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6742,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z247,Z4570,Z247,Z247⟩,⟨Z1108,(R Z5579 u93 93),Z1108,Z1108⟩,⟨Z2233,(R Z6891 u28 28),Z2233,Z2233⟩,Z3359⟩,⟨⟨(R Z462 u12 12),Z5056,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1363 u28 28),Z5970,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2426,Z7152,Z2426,Z2426⟩,Z3642⟩,⟨⟨Z663,Z5275,Z663,Z663⟩,⟨Z1638,Z6370,Z1638,Z1638⟩,⟨Z2656,Z7518,Z2656,Z2656⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4316 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,(R Z5429 u93 93),Z879,Z879⟩,⟨(R u104 Z2076 104),(R Z6783 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z314 7),Z4702,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z5637,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2253,(R Z6936 u28 28),Z2253,Z2253⟩,Z3418⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1389,Z6046,Z1389,Z1389⟩,⟨Z2454,Z7224,Z2454,Z2454⟩,Z3713⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z6506,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2764 117),Z7608,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4391 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R Z5514 u93 93),Z935,Z935⟩,⟨Z2136,Z6815,Z2136,Z2136⟩,Z3211⟩,⟨⟨(R u7 Z336 7),(R Z4944 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1195,(R Z5696 u100 100),Z1195,Z1195⟩,⟨Z2306,Z7006,Z2306,Z2306⟩,Z3489⟩,⟨⟨(R u76 Z583 76),(R Z5156 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6142,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2535 121),Z7299,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3759⟩,⟨⟨(R u71 Z748 71),(R Z5347 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1757 102),Z6614,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u117 Z2855 117),Z7709,(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z141,Z4464,Z141,Z141⟩,⟨Z1023,(R Z5546 u93 93),Z1023,Z1023⟩,⟨Z2189,Z6856,Z2189,Z2189⟩,Z3319⟩,⟨⟨(R u1 Z389 1),(R Z4974 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1232,Z5801,Z1232,Z1232⟩,⟨(R u126 Z2380 126),Z7099,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3564⟩,⟨⟨Z599,(R (R Z5223 u93 93) u100 100),Z599,Z599⟩,⟨Z1585,(R Z6254 u28 28),Z1585,Z1585⟩,⟨(R Z2611 u118 118),(R Z7445 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3826⟩,⟨⟨(R u76 Z797 76),(R Z5377 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6716,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2945 57),Z7772,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4198 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4286 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5405 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6749,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u57 Z3021 57)⟩,⟨⟨Z287,Z4596,Z287,Z287⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5596 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2237,Z6895,Z2237,Z2237⟩,Z3376⟩,⟨⟨(R u76 Z470 76),(R Z5063 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1370,(R Z5990 u28 28),Z1370,Z1370⟩,⟨Z2431,Z7160,Z2431,Z2431⟩,Z3649⟩,⟨⟨Z683,Z5301,Z683,Z683⟩,⟨(R (R Z1655 u94 94) u128 128),Z6390,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2694 116),(R Z7568 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4332,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R Z5447 u100 100),Z909,Z909⟩,⟨(R u57 Z2089 57),Z6789,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z318 71),(R Z4912 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5670 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2264 u12 12),Z6946,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3427⟩,⟨⟨Z531,(R (R Z5115 u84 84) u100 100),Z531,Z531⟩,⟨(R u76 Z1426 76),Z6070,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7249 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3722⟩,⟨⟨(R u7 Z719 7),(R (R Z5333 u90 90) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z6530,Z1706,Z1706⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7615,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4402 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R Z5520 u93 93),Z943,Z943⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6829 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4949 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,Z5759,Z1205,Z1205⟩,⟨(R (R Z2319 u46 46) u61 61),Z7049,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R u76 Z587 76),(R Z5182 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6178,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2547 121),(R Z7355 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3775⟩,⟨⟨Z761,(R (R Z5354 u90 90) u100 100),Z761,Z761⟩,⟨Z1767,Z6638,Z1767,Z1767⟩,⟨(R u117 Z2864 117),(R Z7737 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨Z164,(R Z4478 u100 100),Z164,Z164⟩,⟨(R u117 Z1053 117),(R Z5553 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2207,Z6863,Z2207,Z2207⟩,Z3325⟩,⟨⟨(R u65 Z418 65),(R Z4992 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5821,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z7121,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3579⟩,⟨⟨Z621,(R Z5229 u93 93),Z621,Z621⟩,⟨Z1597,Z6294,Z1597,Z1597⟩,⟨(R Z2635 u52 52),Z7461,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3830⟩,⟨⟨(R u76 Z801 76),(R Z5382 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1822,Z6723,Z1822,Z1822⟩,⟨(R u121 Z2951 121),Z7814,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4255 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4266 u90 90) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5388 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6731,Z1871,Z1871⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4508 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5561 u93 93),Z1079,Z1079⟩,⟨Z2222,Z6884,Z2222,Z2222⟩,Z3339⟩,⟨⟨(R u65 Z428 65),Z5013,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5842,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2401,(R Z7136 u28 28),Z2401,Z2401⟩,Z3613⟩,⟨⟨Z647,(R Z5251 u100 100),Z647,Z647⟩,⟨(R Z1603 u93 93),Z6322,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2644 116),Z7493,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4295 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R Z5411 u90 90),Z859,Z859⟩,⟨(R u7 Z1993 7),Z6760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z294,Z4616,Z294,Z294⟩,⟨(R u7 Z1135 7),Z5619,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,Z6913,Z2242,Z2242⟩,Z3386⟩,⟨⟨(R Z491 u90 90),(R (R Z5078 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1377,Z6014,Z1377,Z1377⟩,⟨Z2443,Z7195,Z2443,Z2443⟩,Z3665⟩,⟨⟨(R Z699 u94 94),(R Z5317 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1666 1),Z6422,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z7589 u28 28),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4372 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z915 u90 90),Z5492,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2119 121),Z6802,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z325 71),Z4931,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z5679 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2275 76),Z6964,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3445⟩,⟨⟨(R u76 Z576 76),(R (R Z5131 u84 84) u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u30 Z1455 30),Z6102,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u104 Z2489 104),Z7266,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3737⟩,⟨⟨(R u71 Z733 71),(R (R Z5339 u90 90) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1735 u38 38),(R Z6554 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2842,(R Z7648 u28 28),Z2842,Z2842⟩,Z4090⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4419 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5526 u93 93) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2171,(R Z6840 u28 28),Z2171,Z2171⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z365 71),(R Z4966 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1217,Z5777,Z1217,Z1217⟩,⟨Z2336,Z7065,Z2336,Z2336⟩,Z3524⟩,⟨⟨(R u76 Z592 76),(R Z5199 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1558,Z6206,Z1558,Z1558⟩,⟨Z2570,Z7404,Z2570,Z2570⟩,Z3786⟩,⟨⟨(R Z783 u12 12),(R (R Z5360 u90 90) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1787,Z6670,Z1787,Z1787⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7748 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4275 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5396 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1902 102),Z6737,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4562,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1090 30),(R Z5570 u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2228,Z6888,Z2228,Z2228⟩,Z3353⟩,⟨⟨Z440,Z5027,Z440,Z440⟩,⟨Z1355,Z5958,Z1355,Z1355⟩,⟨Z2411,Z7148,Z2411,Z2411⟩,Z3637⟩,⟨⟨Z653,Z5270,Z653,Z653⟩,⟨Z1614,Z6350,Z1614,Z1614⟩,⟨(R u116 Z2648 116),(R Z7512 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4311 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,(R (R Z5419 u93 93) u100 100),Z873,Z873⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6772,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z306 7),Z4667,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z5629,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2247,Z6925,Z2247,Z2247⟩,Z3413⟩,⟨⟨(R Z517 u12 12),(R (R Z5086 u84 84) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1385,Z6034,Z1385,Z1385⟩,⟨(R Z2451 u103 103),(R Z7217 u28 28),(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3708⟩,⟨⟨(R Z704 u94 94),(R Z5325 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),(R Z6494 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2757 117),(R Z7594 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4383 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,(R Z5511 u93 93),Z922,Z922⟩,⟨(R u121 Z2126 121),Z6811,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3120 u128 128)⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4940 u90 90) u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1182,(R Z5687 u100 100),Z1182,Z1182⟩,⟨(R u76 Z2287 76),Z6985,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3470⟩,⟨⟨(R u76 Z580 76),(R Z5150 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6126,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2503 u128 128),Z7275,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3756⟩,⟨⟨(R u71 Z742 71),(R Z5344 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z6586,Z1746,Z1746⟩,⟨(R Z2851 u53 53),Z7705,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4442,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R (R Z5531 u93 93) u100 100),Z973,Z973⟩,⟨Z2186,(R Z6845 u28 28),Z2186,Z2186⟩,(R Z3263 u125 125)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4971 u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1228,Z5794,Z1228,Z1228⟩,⟨(R Z2346 u125 125),Z7079,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3547⟩,⟨⟨(R u76 Z596 76),(R Z5206 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1574,Z6230,Z1574,Z1574⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7427,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u76 Z790 76),(R Z5374 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1791,Z6713,Z1791,Z1791⟩,⟨(R u104 Z2914 104),(R Z7763 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4280 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5401 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6744,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3018⟩,⟨⟨Z268,Z4582,Z268,Z268⟩,⟨Z1114,(R Z5580 u93 93),Z1114,Z1114⟩,⟨Z2234,Z6892,Z2234,Z2234⟩,Z3372⟩,⟨⟨(R Z464 u12 12),(R (R Z5057 u84 84) u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1364 u28 28),Z5974,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2427,Z7154,Z2427,Z2427⟩,Z3644⟩,⟨⟨(R u30 Z664 30),Z5278,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1649,Z6374,Z1649,Z1649⟩,⟨Z2658,(R Z7523 u28 28),Z2658,Z2658⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,Z5436,Z882,Z882⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6785,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z315 7),(R Z4904 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5663 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,Z6938,Z2254,Z2254⟩,Z3422⟩,⟨⟨(R u76 Z525 76),(R (R Z5106 u84 84) u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1390,Z6050,Z1390,Z1390⟩,⟨Z2461,Z7240,Z2461,Z2461⟩,Z3716⟩,⟨⟨(R u7 Z713 7),(R (R Z5330 u90 90) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z6510,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7609,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4392 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,(R Z5515 u93 93),Z938,Z938⟩,⟨Z2140,Z6817,Z2140,Z2140⟩,Z3231⟩,⟨⟨(R u7 Z337 7),(R Z4945 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,(R Z5707 u100 100),Z1197,Z1197⟩,⟨Z2310,Z7009,Z2310,Z2310⟩,Z3498⟩,⟨⟨(R u76 Z584 76),(R Z5172 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6154,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7300,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3760⟩,⟨⟨(R u71 Z749 71),(R Z5349 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z6618,Z1758,Z1758⟩,⟨Z2856,Z7714,Z2856,Z2856⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨Z160,(R Z4473 u100 100),Z160,Z160⟩,⟨Z1044,(R Z5549 u93 93),Z1044,Z1044⟩,⟨Z2194,Z6857,Z2194,Z2194⟩,Z3321⟩,⟨⟨(R u1 Z392 1),(R Z4976 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1233 u84 84),Z5806,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7100,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3572⟩,⟨⟨Z609,(R Z5225 u93 93),Z609,Z609⟩,⟨Z1586,Z6262,Z1586,Z1586⟩,⟨Z2613,(R Z7446 u28 28),Z2613,Z2613⟩,Z3827⟩,⟨⟨Z798,(R Z5379 u90 90),Z798,Z798⟩,⟨(R (R Z1816 u100 100) u103 103),Z6718,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u57 Z2946 57),Z7773,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4288 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5406 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6754 u28 28),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u102 Z288 102),Z4598,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5608,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2238,Z6897,Z2238,Z2238⟩,Z3380⟩,⟨⟨(R u76 Z477 76),(R Z5066 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1372,Z5994,Z1372,Z1372⟩,⟨Z2433,Z7167,Z2433,Z2433⟩,Z3651⟩,⟨⟨Z685,Z5302,Z685,Z685⟩,⟨(R (R Z1656 u94 94) u128 128),Z6402,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2697 116),(R Z7578 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5452 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),Z6793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z319 71),(R Z4915 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5671 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2267 u12 12),Z6948,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3428⟩,⟨⟨Z545,(R Z5118 u84 84),Z545,Z545⟩,⟨Z1427,Z6074,Z1427,Z1427⟩,⟨(R u104 Z2482 104),(R Z7250 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3725⟩,⟨⟨(R u7 Z720 7),(R (R Z5334 u90 90) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z6534 u28 28),Z1712,Z1712⟩,⟨(R (R u117 Z2771 117) u125 125),Z7627,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4403 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z956,(R (R Z5522 u93 93) u100 100),Z956,Z956⟩,⟨(R (R Z2159 u46 46) u58 58),Z6831,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3254⟩,⟨⟨(R u71 Z361 71),(R Z4950 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1206,Z5760,Z1206,Z1206⟩,⟨(R (R Z2320 u46 46) u61 61),Z7050,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3505⟩,⟨⟨(R u76 Z588 76),(R (R Z5194 u90 90) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6182,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2548 121),(R Z7358 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨Z773,(R (R Z5355 u90 90) u100 100),Z773,Z773⟩,⟨Z1768,Z6642,Z1768,Z1768⟩,⟨(R u117 Z2866 117),(R Z7741 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4486 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u117 Z1056 117),(R Z5554 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2210,Z6865,Z2210,Z2210⟩,Z3326⟩,⟨⟨(R u65 Z421 65),(R Z4994 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5823,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2390 126),(R Z7128 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3591⟩,⟨⟨Z625,(R Z5230 u93 93),Z625,Z625⟩,⟨Z1598,Z6298,Z1598,Z1598⟩,⟨(R Z2637 u52 52),Z7465,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3833⟩,⟨⟨(R u76 Z802 76),(R Z5383 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1827,Z6724,Z1827,Z1827⟩,⟨(R u121 Z2952 121),Z7827,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4256 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4267 u90 90) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5389 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6732,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4554,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5563 u93 93),Z1082,Z1082⟩,⟨Z2223,Z6885,Z2223,Z2223⟩,Z3341⟩,⟨⟨(R u65 Z430 65),Z5014,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1305 30),Z5846,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2402,Z7138,Z2402,Z2402⟩,Z3632⟩,⟨⟨(R Z649 u93 93),(R Z5256 u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1604,Z6334,Z1604,Z1604⟩,⟨(R u116 Z2645 116),Z7497,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4306 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z5415 u90 90),Z864,Z864⟩,⟨(R u7 Z1995 7),Z6761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z302 7),Z4650,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),Z5622,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2243,Z6919,Z2243,Z2243⟩,Z3388⟩,⟨⟨Z493,(R (R Z5079 u84 84) u90 90),Z493,Z493⟩,⟨Z1379,Z6018,Z1379,Z1379⟩,⟨Z2446,Z7198,Z2446,Z2446⟩,Z3668⟩,⟨⟨(R Z701 u94 94),(R Z5318 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1672 1),Z6426,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7590 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3898⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4374 u93 93) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5493,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2121 121),Z6807,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4937 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5680 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2278 76),Z6965,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3446⟩,⟨⟨(R u76 Z577 76),(R (R Z5136 u84 84) u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1461,Z6110,Z1461,Z1461⟩,⟨(R u104 Z2491 104),Z7268,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3750⟩,⟨⟨(R u71 Z736 71),(R (R Z5340 u90 90) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1737 u38 38),(R Z6558 u28 28),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2848 u53 53),(R Z7689 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4094⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4422 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5527 u93 93) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2177,(R Z6841 u28 28),Z2177,Z2177⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z366 71),(R (R Z4967 u93 93) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,Z5782,Z1222,Z1222⟩,⟨(R Z2342 u125 125),(R Z7072 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3525⟩,⟨⟨(R u76 Z593 76),(R Z5200 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1560,Z6210,Z1560,Z1560⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7413 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u76 Z785 76),(R (R Z5361 u90 90) u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1788,Z6690,Z1788,Z1788⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z7750 u28 28),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4276 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R Z5397 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6738 u28 28),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4564,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5571 u93 93),Z1103,Z1103⟩,⟨Z2230,Z6889,Z2230,Z2230⟩,Z3355⟩,⟨⟨Z459,Z5029,Z459,Z459⟩,⟨Z1358,Z5962,Z1358,Z1358⟩,⟨Z2413,Z7149,Z2413,Z2413⟩,Z3639⟩,⟨⟨Z654,Z5271,Z654,Z654⟩,⟨(R u30 Z1620 30),Z6358,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u116 Z2649 116),Z7513,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4312 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,(R Z5421 u93 93),Z875,Z875⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6780,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z308 7),Z4668,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),Z5632,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,Z6932,Z2248,Z2248⟩,Z3415⟩,⟨⟨(R Z518 u12 12),(R (R Z5087 u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1386,Z6038,Z1386,Z1386⟩,⟨(R Z2452 u103 103),Z7219,(R Z2452 u103 103),(R Z2452 u103 103)⟩,Z3710⟩,⟨⟨Z705,(R Z5326 u90 90),Z705,Z705⟩,⟨(R u65 Z1692 65),Z6498,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2758 117),(R Z7596 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4384 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R Z5512 u93 93),Z926,Z926⟩,⟨(R u121 Z2128 121),Z6812,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z334,(R Z4942 u90 90),Z334,Z334⟩,⟨Z1187,(R Z5691 u100 100),Z1187,Z1187⟩,⟨(R Z2289 u100 100),Z6989,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3471⟩,⟨⟨(R u76 Z581 76),(R Z5151 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6130 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2507,Z7293,Z2507,Z2507⟩,Z3757⟩,⟨⟨(R u71 Z745 71),(R Z5345 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1755 102),Z6602,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u117 Z2852 117),Z7706,(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4444,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z5542 u93 93),Z976,Z976⟩,⟨Z2187,(R Z6847 u28 28),Z2187,Z2187⟩,Z3317⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4972 u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1230 u84 84),Z5796,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2347 u125 125),Z7092,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3548⟩,⟨⟨(R u76 Z597 76),(R Z5207 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1578,Z6234,Z1578,Z1578⟩,⟨(R u116 Z2589 116),Z7436,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3824⟩,⟨⟨(R u76 Z795 76),(R Z5375 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1805,Z6714,Z1805,Z1805⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z7767 u28 28),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4283 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z5402 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6745,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z269 u38 38),Z4584,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1123 u94 94),(R Z5588 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2235,Z6893,Z2235,Z2235⟩,Z3373⟩,⟨⟨(R Z466 u12 12),(R (R Z5059 u84 84) u93 93),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1365 u28 28),Z5978,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2428,Z7155,Z2428,Z2428⟩,Z3645⟩,⟨⟨Z679,Z5292,Z679,Z679⟩,⟨(R Z1653 u94 94),Z6378,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2665,(R Z7524 u28 28),Z2665,Z2665⟩,Z3868⟩⟩,⟨⟨⟨Z35,(R Z4322 u100 100),Z35,Z35⟩,⟨Z885,(R Z5444 u100 100),Z885,Z885⟩,⟨Z2083,Z6786,Z2083,Z2083⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z4905 u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5665 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,Z6939,Z2256,Z2256⟩,Z3424⟩,⟨⟨(R u76 Z526 76),(R (R Z5108 u84 84) u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1391,Z6058,Z1391,Z1391⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7241,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3718⟩,⟨⟨(R u7 Z714 7),(R (R Z5331 u90 90) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z6518,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7611,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4396 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,(R Z5516 u93 93),Z940,Z940⟩,⟨Z2145,Z6822,Z2145,Z2145⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z4946 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1200,Z5754,Z1200,Z1200⟩,⟨(R (R Z2316 u46 46) u61 61),Z7045,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R u76 Z585 76),(R Z5176 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6166,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2542 121),(R Z7322 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩,⟨⟨(R u71 Z751 71),(R Z5351 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u100 100),Z6626,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2860,Z7715,Z2860,Z2860⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4474 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1046 u53 53),(R Z5550 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2196,Z6859,Z2196,Z2196⟩,Z3323⟩,⟨⟨(R u1 Z398 1),(R Z4977 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1234 u84 84),Z5816,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2384 126),Z7104,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3574⟩,⟨⟨Z615,(R Z5227 u93 93),Z615,Z615⟩,⟨Z1588,Z6266,Z1588,Z1588⟩,⟨Z2625,Z7453,Z2625,Z2625⟩,Z3828⟩,⟨⟨Z799,(R Z5380 u90 90),Z799,Z799⟩,⟨(R Z1817 u103 103),Z6720,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7778,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4290 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5407 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6756,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u102 Z289 102),Z4602,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5610,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2239,Z6898,Z2239,Z2239⟩,Z3382⟩,⟨⟨(R u76 Z479 76),(R Z5071 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1373,Z5998,Z1373,Z1373⟩,⟨Z2434,Z7180,Z2434,Z2434⟩,Z3656⟩,⟨⟨Z689,(R (R Z5313 u90 90) u93 93),Z689,Z689⟩,⟨(R (R Z1658 u94 94) u128 128),Z6406,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2703 116),Z7580,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4344,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5466,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2112 121),(R Z6796 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3071⟩,⟨⟨(R u71 Z320 71),(R Z4921 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5672 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2269,Z6959,Z2269,Z2269⟩,Z3430⟩,⟨⟨(R u76 Z573 76),(R Z5125 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1430 76),Z6078,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2484,(R Z7253 u28 28),Z2484,Z2484⟩,Z3729⟩,⟨⟨(R u7 Z722 7),(R (R Z5335 u90 90) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1714,(R Z6538 u28 28),Z1714,Z1714⟩,⟨Z2825,Z7629,Z2825,Z2825⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4404 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z958,(R (R Z5523 u93 93) u100 100),Z958,Z958⟩,⟨(R (R Z2161 u46 46) u58 58),Z6832,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3255⟩,⟨⟨(R u71 Z362 71),(R Z4951 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1207,Z5768,Z1207,Z1207⟩,⟨Z2323,(R Z7058 u28 28),Z2323,Z2323⟩,Z3506⟩,⟨⟨(R u76 Z589 76),(R Z5195 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1553,Z6190,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7370,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3780⟩,⟨⟨Z774,(R (R Z5356 u90 90) u100 100),Z774,Z774⟩,⟨Z1770,Z6650,Z1770,Z1770⟩,⟨(R Z2876 u103 103),(R Z7744 u28 28),(R Z2876 u103 103),(R Z2876 u103 103)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4488 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1070 u93 93),(R Z5557 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2213,Z6866,Z2213,Z2213⟩,Z3333⟩,⟨⟨(R u65 Z422 65),(R Z4995 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5827,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z7129 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3606⟩,⟨⟨Z629,(R Z5234 u93 93),Z629,Z629⟩,⟨(R Z1600 u93 93),Z6306,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2640 116),Z7467,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3835⟩,⟨⟨(R u76 Z803 76),(R Z5384 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1833,Z6725,Z1833,Z1833⟩,(R u121 Z2953 121),(R (R Z4259 u90 90) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27439 ok27439)
