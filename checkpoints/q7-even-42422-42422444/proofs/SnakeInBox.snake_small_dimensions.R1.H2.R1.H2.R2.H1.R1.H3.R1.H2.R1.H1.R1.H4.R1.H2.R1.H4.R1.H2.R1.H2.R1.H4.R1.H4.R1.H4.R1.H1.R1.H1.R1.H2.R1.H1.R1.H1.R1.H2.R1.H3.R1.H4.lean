import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s27366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131950455947304) (lf 57349) (lf 57349)) (node (lf 11068532865974057410602) (lf 864793387331960872) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 53331750363153) (lf 118755510911056) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986667575) (lf 108863999754308) (lf 7986667575) (lf 7986667575))) (node (node (lf 112160656171146) (lf 14228217940) (lf 112160656171146) (lf 112160656171146)) (node (lf 11437512784544503578662) (lf 13422362668) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 855758701360300040) (lf 66526426882133) (lf 66526426882133)) (lf 3195157)) (node (node (lf 1237015) (lf 1053944574500093976) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 8855392020763685584954) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 765693303332274196) (lf 1826911) (lf 1826911)) (lf 3342661)) (node (node (lf 2214846487) (lf 10469343260) (lf 2214846487) (lf 2214846487)) (node (lf 12101460473106039095364) (lf 128656551526476) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 109412288167125515646877738) (lf 792724797103849504) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3449251))) (node (node (node (lf 1204363) (lf 864791193073483830) (lf 1204363) (lf 1204363)) (node (lf 11879702699) (lf 963886874261880872) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 6124994647185017716744) (lf 1728707) (lf 1728707)) (node (lf 17249018041) (lf 7969885257028256448574) (lf 17249018041) (lf 17249018041))) (node (node (lf 1695883) (lf 15704580202) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 1080987063388209196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 5534689831825006821388) (lf 66526963769369) (lf 66526963769369)) (lf 3440925)) (node (node (lf 13745439023113) (lf 1117002666804314136) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 9150485886046581620800) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 972878684514615316) (lf 53332690018385) (lf 53332690018385)) (lf 3490125)) (node (node (lf 35736342749209) (lf 8265006121918684200988) (lf 35736342749209) (lf 35736342749209)) (node (lf 13893198019) (lf 128657088397396) (lf 13893198019) (lf 13893198019)) (node (lf 62129856929839) (lf 122058139484192) (lf 62129856929839) (lf 62129856929839)) (lf 100064618266635))) (node (node (node (lf 1237127) (lf 12483387450) (lf 1237127) (lf 1237127)) (node (lf 62126769446957) (lf 1117024657037197352) (lf 62126769446957) (lf 62126769446957)) (node (lf 120960776315028) (lf 74771354353672) (lf 120960776315028) (lf 120960776315028)) (lf 17249018049)) (node (node (lf 3288604689) (lf 954848888546885656) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276715) (lf 7527172402059630149686) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117012018962530504) (lf 6125012663782550487052) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3457321)) (node (node (lf 10404224882845061103626) (lf 1035951066443415576) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 56630687899719) (lf 7822338331533634011208) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365639) (lf 891795194289324054) (lf 61029808365639) (lf 61029808365639)) (lf 3244383)) (node (node (lf 30239321546787) (lf 112160655638556) (lf 30239321546787) (lf 30239321546787)) (node (lf 100344827939109294114897932) (lf 136354475212896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080995317645164718) (lf 909828290939273254) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 123154362794008))) (node (node (node (lf 106507) (lf 13422362631) (lf 106507) (lf 106507)) (node (lf 1499315) (lf 900825483422728236) (lf 1499315) (lf 1499315)) (node (lf 135804250415255) (lf 7969759126551875895304) (lf 135804250415255) (lf 135804250415255)) (lf 3227913)) (node (node (lf 10403111059) (lf 109955994976280) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244527) (lf 9150593966940080570422) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321749) (lf 891789697402585100) (lf 6510321749) (lf 6510321749)) (lf 3391803)) (node (node (lf 51129505521685) (lf 900805692213231644) (lf 51129505521685) (lf 51129505521685)) (node (lf 7896134315035445444742) (lf 123158724870216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974503) (lf 891795194289618966) (lf 1974503) (lf 1974503)) (lf 3211631)) (node (node (lf 162730942472230) (lf 136349911810076) (lf 162730942472230) (lf 162730942472230)) (node (lf 7449862223) (lf 1071933685383413772) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 1071957877793341482) (lf 1007699) (lf 1007699)) (lf 963856091224653852)))) (node (node (node (node (lf 548869) (lf 100064886702124) (lf 548869) (lf 548869)) (node (lf 11068532865974057410572) (lf 12482723880) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 101553901350691461298454544) (lf 7969624018563054534664) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781975) (lf 130854232637508) (lf 16577781975) (lf 16577781975))) (node (node (lf 385035) (lf 1117010364392734806) (lf 385035) (lf 385035)) (node (lf 101717107957927) (lf 1117004865827602476) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 74772159954952) (lf 53332287348761) (lf 53332287348761)) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 963875879145439256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441187619047702576) (lf 8855446063959214129210) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12913153249393488019486) (lf 81368424120340) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260743)) (node (node (lf 4228112411) (lf 8264961085922410414108) (lf 4228112411) (lf 4228112411)) (node (lf 13490512009) (lf 8265105231896812109908) (lf 13490512009) (lf 13490512009)) (node (lf 130857655943338) (lf 972868784883023904) (lf 130857655943338) (lf 130857655943338)) (lf 3187075))) (node (node (node (lf 872488965) (lf 954863185889493046) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 14227767336) (lf 11745452199) (lf 11745452199)) (node (lf 51132995510293) (lf 675614715459846152) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007723) (lf 972886377069412422) (lf 1007723) (lf 1007723))) (node (node (lf 1433759) (lf 16107044875) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 1080990361923141676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 6272559594774731063308) (lf 123709622509781) (lf 123709622509781)) (lf 3211553)) (node (node (lf 48929945346057) (lf 1080976068271767576) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570617411) (lf 8855392024062220468288) (lf 5570617411) (lf 5570617411)) (node (lf 53332287299617) (lf 972858889278619668) (lf 53332287299617) (lf 53332287299617)) (lf 3260753)) (node (node (lf 53330676293661) (lf 9150449837458353291292) (lf 53330676293661) (lf 53330676293661)) (node (lf 1679437) (lf 9150593984532266614870) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 5369266208) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85771235328024))) (node (node (node (lf 22541666164741) (lf 1035933476472012864) (lf 22541666164741) (lf 22541666164741)) (node (lf 91882494582086001678942224) (lf 918834384642424876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 972852292208558088) (lf 48934106488855) (lf 48934106488855)) (lf 1157561459784024256)) (node (node (lf 11879456909) (lf 1080949679992307736) (lf 11879456909) (lf 11879456909)) (node (lf 104466155454634) (lf 109963377180726) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967087259) (lf 765688905285763084) (lf 14967087259) (lf 14967087259)) (lf 3309867)) (node (node (lf 10537361555) (lf 15033171992) (lf 10537361555) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 9150503904843137646664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219142) (lf 828753600967917590) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408225)) (node (node (lf 56628540153895) (lf 116558702215196) (lf 56628540153895) (lf 56628540153895)) (node (lf 120960038027404) (lf 131957099724906) (lf 120960038027404) (lf 120960038027404)) (node (lf 1657386792662171728) (lf 1071957877524906022) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 128652189450264))) (node (node (node (lf 1155211) (lf 954875280517398604) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 1008911876090232876) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 7305703361494888349704) (lf 122609976533143) (lf 122609976533143)) (lf 3178765)) (node (node (lf 14161240211) (lf 123151745122328) (lf 14161240211) (lf 14161240211)) (node (lf 11732417495893935505438) (lf 9150666024534118629430) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6241820701) (lf 828744804740546580) (lf 6241820701) (lf 6241820701)) (lf 3309887)) (node (node (lf 85837127663781805736280076) (lf 1080949679992406044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 128656283091016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175128777) (lf 8191246163922941165590) (lf 16175128777) (lf 16175128777)) (lf 3342703)) (node (node (lf 58827831877675) (lf 112155286667304) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 96765278027808) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 101166881472560) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116978478555529244)))) (node (node (node (node (lf 286731) (lf 112155286667275) (lf 286731) (lf 286731)) (node (lf 4228259887) (lf 1035933474257109032) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 6493920521460625080328) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 1071965575314260038) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 1080987063388209163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505339063) (lf 1053958868151468076) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 891787498379329544) (lf 53332287332425) (lf 53332287332425)) (lf 3490073)) (node (node (lf 84023517546408279781031942) (lf 1116998268757737496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389105) (lf 128655343566906) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321431) (lf 6494001592850987663380) (lf 15101321431) (lf 15101321431)) (lf 3457353)) (node (node (lf 6375858207) (lf 7084387479601361141788) (lf 6375858207) (lf 6375858207)) (node (lf 12175202411205714526218) (lf 117661971955796) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315742797) (lf 891809487940616224) (lf 7315742797) (lf 7315742797)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 1035927978913873974) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 1053965465221333032) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 8191029983444245594120) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1007677)) (node (node (lf 1187857) (lf 16644137080) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 15704342572) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930391) (lf 666609715228344332) (lf 136904298930391) (lf 136904298930391)) (lf 3162407)) (node (node (lf 48930482233353) (lf 1035944469373550616) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161633475) (lf 8486511185782886891584) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 8191327227616722354196) (lf 123710025212121) (lf 123710025212121)) (lf 3424597)) (node (node (lf 87045020344130017658339344) (lf 8265042150715703230492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 51132727140421) (lf 131955757547606) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507192090855) (lf 999917870841004064) (lf 132507192090855) (lf 132507192090855)) (lf 102263909990424))) (node (node (node (lf 79790579942186610048679940) (lf 954873081225707592) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 132504104607889) (lf 1080963973643681836) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151126) (lf 828753600028393480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 1543675923) (lf 102258474024984) (lf 1543675923) (lf 1543675923)) (node (lf 4362575931) (lf 8486457137089800208438) (lf 4362575931) (lf 4362575931)) (node (lf 14966939803) (lf 828753600296828940) (lf 14966939803) (lf 14966939803)) (lf 3522861)) (node (node (lf 6862900449933387776138) (lf 15704342552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 113812943986883) (lf 8634031099575349706824) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040911047) (lf 828759098526138390) (lf 16040911047) (lf 16040911047)) (lf 3539297)) (node (node (lf 88859811084653856798556166) (lf 8855446047466539712540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 666609718919331852) (lf 5436465223) (lf 5436465223)) (node (lf 16175194289) (lf 972868784883269670) (lf 16175194289) (lf 16175194289)) (lf 1105944))) (node (node (node (lf 1155085) (lf 13690830859) (lf 1155085) (lf 1155085)) (node (lf 1515669) (lf 1116998268757737516) (lf 1515669) (lf 1515669)) (node (lf 8191327264458147414166) (lf 101164197117960) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293453)) (node (node (lf 46731190542357) (lf 360472) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691372719) (lf 8486367067296275890234) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810637) (lf 7969669061156398088212) (lf 1810637) (lf 1810637)) (lf 3440961)) (node (node (lf 121506572181645) (lf 864776894657429532) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 8265096220299510841420) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040009) (lf 747682203089240090) (lf 2040009) (lf 2040009)) (lf 3482023)) (node (node (lf 102266259726474) (lf 128649974349864) (lf 102266259726474) (lf 102266259726474)) (node (lf 62127843434573) (lf 101166210834470) (lf 62127843434573) (lf 62127843434573)) (node (lf 16510501042) (lf 891809487940780080) (lf 16510501042) (lf 16510501042)) (lf 2953117703)))) (node (node (node (node (lf 548899) (lf 136348502523948) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 13422362664) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 666607517010395144) (lf 14295916691) (lf 14295916691)) (node (lf 206716307144792) (lf 1071978769453793374) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1433745) (lf 1080990363466727526) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 1080981565829988396) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 972852292208951304) (lf 48933972287513) (lf 48933972287513)) (lf 3244315)) (node (node (lf 963870385950048390) (lf 963880277192015896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115624272048) (lf 8265042170506912530496) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967038159) (lf 8191102047635353419796) (lf 14967038159) (lf 14967038159)) (lf 3342667)) (node (node (lf 12819095703) (lf 8855274910680699322396) (lf 12819095703) (lf 12819095703)) (node (lf 13893214411) (lf 123159530176596) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 12348588064) (lf 7315497005) (lf 7315497005)) (lf 3539325))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 35737416622121) (lf 1053968763756265512) (lf 35737416622121) (lf 35737416622121)) (node (lf 120960776315090) (lf 747672307484590088) (lf 120960776315090) (lf 120960776315090)) (lf 2105565)) (node (node (lf 5435957261) (lf 837755296490422296) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 102266795671606) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930377) (lf 7969660049559096819724) (lf 136904298930377) (lf 136904298930377)) (lf 3309863)) (node (node (lf 10330573015638421438472) (lf 1008923970718318616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11953832472922519257092) (lf 126456722931776) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140752589668568) (lf 747680004065984534) (lf 140752589668568) (lf 140752589668568)) (lf 3359063)) (node (node (lf 2886000675) (lf 9150485866255372320796) (lf 2886000675) (lf 2886000675)) (node (lf 59928820162573) (lf 9150639026026098540640) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080995317913796814) (lf 7305703377987562766374) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 112159514787864))) (node (node (node (lf 9664798854) (lf 1008916276754251848) (lf 9664798854) (lf 9664798854)) (node (lf 1080969475564880016) (lf 1035930175722176556) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804653084887) (lf 747672310303211528) (lf 135804653084887) (lf 135804653084887)) (lf 3547567)) (node (node (lf 10134659219) (lf 131948911853592) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 9150548930943806783542) (lf 4362575901) (lf 4362575901)) (node (lf 122060556288154) (lf 972878683977744396) (lf 122060556288154) (lf 122060556288154)) (lf 3309873)) (node (node (lf 51129505521691) (lf 85764860084252) (lf 51129505521691) (lf 51129505521691)) (node (lf 127008023060679) (lf 8634040106774604464200) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941383) (lf 101165136740374) (lf 135805726941383) (lf 135805726941383)) (lf 3391851)) (node (node (lf 126455515504774) (lf 8855491083462813499420) (lf 126455515504774) (lf 126455515504774)) (node (lf 6375989323) (lf 792710508485935116) (lf 6375989323) (lf 6375989323)) (node (lf 1007735) (lf 972868784883367974) (lf 1007735) (lf 1007735)) (lf 837755301926486044))) (node (node (node (lf 112710479126669) (lf 1053958870366240852) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 1035937872303685676) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 999900281473581064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 10537312403) (lf 12214255640) (lf 10537312403) (lf 10537312403)) (node (lf 7084410014100092207262) (lf 109963645616186) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101304989) (lf 6272586620770541846548) (lf 15101304989) (lf 15101304989)) (lf 3547567)) (node (node (lf 990878240020267148) (lf 1008892084880769052) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852101) (lf 123158993305676) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930564976683) (lf 972862187813208090) (lf 59930564976683) (lf 59930564976683)) (lf 3252619)) (node (node (lf 33538393350187) (lf 1008906378532012072) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843418185) (lf 1071953476190060592) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 972874282441506864) (lf 8121147495) (lf 8121147495)) (lf 105562444922920))))) (node (node (node (node (node (lf 90117) (lf 1105960) (lf 90117) (lf 90117)) (node (lf 11068532859376786292748) (lf 1035930175722176552) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843385361) (lf 5460866824533992112136) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130791) (lf 12348686404) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 1008923973335646294) (lf 385041) (lf 385041)) (node (lf 11437512784544503578646) (lf 954875276826345516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603545) (lf 7969849198544423469064) (lf 48934106603545) (lf 48934106603545)) (lf 3227925)) (node (node (lf 30238650343447) (lf 12482723864) (lf 30238650343447) (lf 30238650343447)) (node (lf 860289795624386718) (lf 9150539925943575281722) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690001999) (lf 792714901499150356) (lf 53332690001999) (lf 53332690001999)) (lf 3162439)) (node (node (lf 4228128799) (lf 7084369465202851627036) (lf 4228128799) (lf 4228128799)) (node (lf 12101460473106039078920) (lf 9150666036628746534988) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407411765419) (lf 101166210138144) (lf 131407411765419) (lf 131407411765419)) (lf 3473785))) (node (node (node (lf 1597579) (lf 900819990092513334) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 1008922871206674472) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 6493929528659879837704) (lf 1728659) (lf 1728659)) (node (lf 141303956054201) (lf 108857020432452) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302663) (lf 15704342539) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925142) (lf 1117015860944044076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426767385) (lf 5682263784414951669772) (lf 66526426767385) (lf 66526426767385)) (lf 3490077)) (node (node (lf 48929945346069) (lf 13422362648) (lf 48929945346069) (lf 48929945346069)) (node (lf 4765294659) (lf 109964048269376) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 7969849205141493235732) (lf 53332690018337) (lf 53332690018337)) (lf 3178833)) (node (node (lf 53328528793625) (lf 8486367050803601473564) (lf 53328528793625) (lf 53328528793625)) (node (lf 15772278987) (lf 9150666041026793046100) (lf 15772278987) (lf 15772278987)) (node (lf 62129856897071) (lf 130854232637472) (lf 62129856897071) (lf 62129856897071)) (lf 109960223064075))) (node (node (node (lf 1368199) (lf 900825487650652224) (lf 1368199) (lf 1368199)) (node (lf 62126769446953) (lf 16107044904) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 891787497707929608) (lf 1761367) (lf 1761367)) (lf 17248952545)) (node (node (lf 5436088337) (lf 963856087935844376) (lf 5436088337) (lf 5436088337)) (node (lf 105015911276699) (lf 7896107283534492270646) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570696) (lf 6272586616372495335436) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3522857)) (node (node (lf 102815008792731) (lf 1053965465221333016) (lf 102815008792731) (lf 102815008792731)) (node (lf 56630687883331) (lf 8265060189303468556360) (lf 56630687883331) (lf 56630687883331)) (node (lf 56631493189671) (lf 972859988789952534) (lf 56631493189671) (lf 56631493189671)) (lf 3277151)) (node (node (lf 56627600613411) (lf 8265096193911231774748) (lf 56627600613411) (lf 56627600613411)) (node (lf 14765629642) (lf 8855491124144743727206) (lf 14765629642) (lf 14765629642)) (node (lf 1076488969238724782) (lf 101166210482214) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 123154631229464))) (node (node (node (lf 221195) (lf 13422878792) (lf 221195) (lf 221195)) (node (lf 1532083) (lf 918839882200645676) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 828759097586614280) (lf 122609976631495) (lf 122609976631495)) (lf 3260681)) (node (node (lf 12013723795) (lf 112155286667288) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211759) (lf 123157516910646) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 5682272796012252938260) (lf 6510321741) (lf 6510321741)) (lf 3162431)) (node (node (lf 33537319477261) (lf 918820090991149084) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486430125394151096454) (lf 126457259802696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040039) (lf 82468741349398) (lf 2040039) (lf 2040039)) (lf 3244399)) (node (node (lf 162730472685576) (lf 100059182366760) (lf 162730472685576) (lf 162730472685576)) (node (lf 13893198023) (lf 792714906532446228) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 8781505956480817807402) (lf 811091) (lf 811091)) (lf 1053928084040663068)))) (node (node (node (node (lf 155655) (lf 105562444922924) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 918839882200645672) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461164236816) (lf 5534689829625983565832) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16577781943) (lf 108863999836230) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 14362402902) (lf 385055) (lf 385055)) (node (lf 101717107957911) (lf 13690830892) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 972852292208853000) (lf 66526426882121) (lf 66526426882121)) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 1008911876090232856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1441187619047702560) (lf 9150593969139103825978) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1576312652513787934) (lf 891794094777696276) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3293511)) (node (node (lf 6375596059) (lf 8855256896282189807644) (lf 6375596059) (lf 6375596059)) (node (lf 14564270217) (lf 8634040113371674230868) (lf 14564270217) (lf 14564270217)) (node (lf 15772237994) (lf 999890383049900064) (lf 15772237994) (lf 15772237994)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 963870384875814966) (lf 1409359877) (lf 1409359877)) (node (lf 12819226795) (lf 1080981565829988392) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 7305586267904576503816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007675) (lf 999907975236288582) (lf 1007675) (lf 1007675))) (node (node (lf 1695903) (lf 16107266160) (lf 1695903) (lf 1695903)) (node (lf 12953526455) (lf 15435874348) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 6493920523659648335884) (lf 119311441764553) (lf 119311441764553)) (lf 3244321)) (node (node (lf 18143619751945) (lf 13690830872) (lf 18143619751945) (lf 18143619751945)) (node (lf 6644359235) (lf 116561118134336) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738600517712) (lf 891794095449096212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293521)) (node (node (lf 35736342700049) (lf 105563585773596) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535388921925) (lf 126458199326806) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666798638) (lf 118753161936928) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 9060024344))) (node (node (node (lf 22541666230281) (lf 1035933476740448320) (lf 22541666230281) (lf 22541666230281)) (node (lf 91882494649641645491191824) (lf 954863182198259756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641470535) (lf 999873890375434248) (lf 52232641470535) (lf 52232641470535)) (lf 3187075)) (node (node (lf 11879456905) (lf 1116978477548142616) (lf 11879456905) (lf 11879456905)) (node (lf 104466155454618) (lf 7822338321638029361206) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832722075) (lf 101164465258508) (lf 14832722075) (lf 14832722075)) (lf 3391789)) (node (node (lf 12550643867) (lf 15435874328) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 112163608428616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400242012121219110) (lf 747680006884605974) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440993)) (node (node (lf 56628540137507) (lf 8265105201110486532124) (lf 56628540137507) (lf 56628540137507)) (node (lf 14765629580) (lf 136355146301546) (lf 14765629580) (lf 14765629580)) (node (lf 1657386792662171696) (lf 7969849215037097885734) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 131950455947288))) (node (node (node (lf 1269899) (lf 1008918476045942860) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 1035933474257109036) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 792708306576998408) (lf 135804653068439) (lf 135804653068439)) (lf 3195149)) (node (node (lf 7748434236364146507923) (lf 128649974349848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691405495) (lf 131953610063926) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241755165) (lf 675621312529612820) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 10469310492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 972859988790345750) (lf 16711999689) (lf 16711999689)) (lf 3408241)) (node (node (lf 90067113590792198824411146) (lf 117653515894824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 792724801734443046) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 891813893100847152) (lf 2023635) (lf 2023635)) (lf 10470088732)))) (node (node (node (node (lf 548875) (lf 128649974349835) (lf 548875) (lf 548875)) (node (lf 7449485359) (lf 1080969471201902632) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 828743704423596040) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264583256) (lf 118759604551760) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187979) (lf 1117015861950873696) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 1080980466318344236) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 7969885227341442498568) (lf 66526963769429) (lf 66526963769429)) (lf 3522841)) (node (node (lf 118209782145171) (lf 12885426200) (lf 118209782145171) (lf 118209782145171)) (node (lf 141300197744825) (lf 131953878499386) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321423) (lf 828753600833699860) (lf 15101321423) (lf 15101321423)) (lf 3162443)) (node (node (lf 10671579287) (lf 7379535384781250838556) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 8486511196778003169364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742765) (lf 96762392346656) (lf 7315742765) (lf 7315742765)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 1053942377691824182) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 1080987063388209192) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237843) (lf 693629111553441800) (lf 121510599237843) (lf 121510599237843)) (lf 893021)) (node (node (lf 1140957193) (lf 85764591550488) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 1117024657037197356) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043081) (lf 7305577262904345001996) (lf 136903762043081) (lf 136903762043081)) (lf 3211559)) (node (node (lf 10330573015638421454868) (lf 1053958868151468056) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 115462278529219) (lf 8634085138372831739968) (lf 115462278529219) (lf 115462278529219)) (node (lf 141302345490649) (lf 693636808134836246) (lf 141302345490649) (lf 141302345490649)) (lf 3473749)) (node (node (lf 87046200935750735069642768) (lf 8486403079600620503068) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 59928820162629) (lf 136353804124246) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090831) (lf 1071975465952673824) (lf 132507192090831) (lf 132507192090831)) (lf 105562176487448))) (node (node (node (lf 79791760533807327459983364) (lf 963880277192015879) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105564995960976) (lf 12214255660) (lf 105564995960976) (lf 105564995960976)) (node (lf 119311441748167) (lf 747672309497905160) (lf 119311441748167) (lf 119311441748167)) (lf 3449251)) (node (node (lf 1812111379) (lf 105557411561496) (lf 1812111379) (lf 1812111379)) (node (lf 4094124077) (lf 8855392018564662329398) (lf 4094124077) (lf 4094124077)) (node (lf 14161633435) (lf 7969741114352389636108) (lf 14161633435) (lf 14161633435)) (lf 3178801)) (node (node (lf 1286173) (lf 1117024657037197336) (lf 1286173) (lf 1286173)) (node (lf 118210990497987) (lf 9150539933640156676168) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911015) (lf 855785094336987158) (lf 16040911015) (lf 16040911015)) (lf 3359079)) (node (node (lf 88859811120685952419553286) (lf 9150593952646429409308) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6376005711) (lf 693631316683603980) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363505) (lf 891803991053746214) (lf 141303419363505) (lf 141303419363505)) (lf 196619))) (node (node (node (lf 42334217805837) (lf 963886877550231636) (lf 42334217805837) (lf 42334217805837)) (node (lf 12349489300) (lf 12885426220) (lf 12349489300) (lf 12349489300)) (node (lf 9076798002144061571222) (lf 891813890416492552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326221)) (node (node (lf 10182728842672787832836) (lf 918834384642424856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115691372703) (lf 8855301948771138011194) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810589) (lf 8191029990041315360788) (lf 1810589) (lf 1810589)) (lf 3473729)) (node (node (lf 86321998758028) (lf 900805692213264412) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933703852103) (lf 116561923440716) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712081609) (lf 765696601867157530) (lf 16712081609) (lf 16712081609)) (lf 3506545)) (node (node (lf 128654538793098) (lf 131948911886376) (lf 128654538793098) (lf 128654538793098)) (node (lf 53331750412361) (lf 91267720151078) (lf 53331750412361) (lf 53331750412361)) (node (lf 991349) (lf 96762392510512) (lf 991349) (lf 991349)) (lf 2953117707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243495) (lf 1008918473160097832) (lf 4228243495) (lf 4228243495)) (node (lf 1761491) (lf 7969660047360073564168) (lf 1761491) (lf 1761491)) (node (lf 16712130777) (lf 891817184522174526) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695889) (lf 15436144742) (lf 1695889) (lf 1695889)) (node (lf 135802505322663) (lf 1117010363385823276) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 8191327221019652587528) (lf 66526426865689) (lf 66526426865689)) (lf 3277083)) (node (node (lf 963870386419851398) (lf 1008916274136809496) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 140750441922744) (lf 8486403099391829803072) (lf 140750441922744) (lf 140750441922744)) (node (lf 14967038111) (lf 828755799856988180) (lf 14967038111) (lf 14967038111)) (lf 3375437)) (node (node (lf 14966579351) (lf 102265050841116) (lf 14966579351) (lf 14966579351)) (node (lf 13758980291) (lf 126458065109076) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 108863999754272) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 319495) (lf 12214255627) (lf 319495) (lf 319495)) (node (lf 62126769446959) (lf 15435874344) (lf 62126769446959) (lf 62126769446959)) (node (lf 990910679573217428) (lf 792708304429383688) (lf 990910679573217428) (lf 990910679573217428)) (lf 2097372)) (node (node (lf 2214731785) (lf 864776894657298456) (lf 2214731785) (lf 2214731785)) (node (lf 32439015923739) (lf 7379562420672666271798) (lf 32439015923739) (lf 32439015923739)) (node (lf 9150593986187843240136) (lf 8191020978444014092300) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3326247)) (node (node (lf 1269787) (lf 1053959967663112216) (lf 1269787) (lf 1269787)) (node (lf 11953868501719538221060) (lf 128655746220096) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140752589652184) (lf 792716001010778134) (lf 140752589652184) (lf 140752589652184)) (lf 3277145)) (node (node (lf 3422871587) (lf 109961632350236) (lf 3422871587) (lf 3422871587)) (node (lf 100344827939109294114947140) (lf 128657893703776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080995317913796782) (lf 855785095410728998) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 116557292929048))) (node (node (node (lf 109960827576454) (lf 1035937874518523976) (lf 109960827576454) (lf 109960827576454)) (node (lf 131954281685136) (lf 1053944574500093996) (lf 131954281685136) (lf 131954281685136)) (node (lf 122610110881943) (lf 7969741112153366380552) (lf 122610110881943) (lf 122610110881943)) (lf 3383707)) (node (node (lf 10403094675) (lf 327704) (lf 10403094675) (lf 10403094675)) (node (lf 4094009373) (lf 117659958689846) (lf 4094009373) (lf 4094009373)) (node (lf 120960373571738) (lf 999900281742016524) (lf 120960373571738) (lf 120960373571738)) (lf 3359031)) (node (node (lf 15944730714125) (lf 819740897712603164) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151171) (lf 9150548940839411433544) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 972878684648833046) (lf 131407143297191) (lf 131407143297191)) (lf 3441003)) (node (node (lf 126456052375686) (lf 128653330300956) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449731147) (lf 855760903269236748) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 8191327237512327004198) (lf 974947) (lf 974947)) (lf 864776899690758172))) (node (node (node (lf 85771571798154) (lf 1117009264881107028) (lf 85771571798154) (lf 85771571798154)) (node (lf 34638307581975) (lf 1053952271081603116) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1071957875511640072) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 14295408787) (lf 900822184887795736) (lf 14295408787) (lf 14295408787)) (node (lf 864796144299327662) (lf 112162668904506) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832804045) (lf 7010456383720266088468) (lf 14832804045) (lf 14832804045)) (lf 3178821)) (node (node (lf 120956816359564) (lf 1053928081825562652) (lf 120956816359564) (lf 120956816359564)) (node (lf 44535120437257) (lf 126457528238156) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 828753601236353050) (lf 61030076604459) (lf 61030076604459)) (lf 3375481)) (node (node (lf 26941055131661) (lf 1035927976698888232) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 104465953628222) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 104465953226814) (lf 8121147479) (lf 8121147479)) (lf 109960223064104))))) (node (node (node (node (node (lf 155653) (lf 327691) (lf 155653) (lf 155653)) (node (lf 90673421238059478307651596) (lf 1053944574500093992) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553310987325458780586000) (lf 5682227753418909384712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130775) (lf 118759604551748) (lf 16712130775) (lf 16712130775))) (node (node (lf 647185) (lf 1035945571099918422) (lf 647185) (lf 647185)) (node (lf 11437512780695877238806) (lf 1053954470104891436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348809) (lf 8191210127429340741640) (lf 53332287348809) (lf 53332287348809)) (lf 3277077)) (node (node (lf 47832447000599) (lf 900825483422728216) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581121) (lf 116560715481146) (lf 1581121) (lf 1581121)) (node (lf 53332690001951) (lf 101165002129428) (lf 53332690001951) (lf 53332690001951)) (lf 3211591)) (node (node (lf 6375612447) (lf 7379517370382741323804) (lf 6375612447) (lf 6375612447)) (node (lf 14564270279) (lf 131955086458956) (lf 14564270279) (lf 14564270279)) (node (lf 15973834954) (lf 891803990382395424) (lf 15973834954) (lf 15973834954)) (lf 3506553))) (node (node (node (lf 1597587) (lf 918834388870463542) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 1080980466318344232) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 828744803935240200) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 972886377069330500) (lf 16711884985) (lf 16711884985))) (node (node (lf 1433735) (lf 15704612970) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 15033172012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103971162662587912732344344) (lf 666609712812425228) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3522845)) (node (node (lf 18143619768329) (lf 963882476215304216) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 9150503900445091135552) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 891794094777991188) (lf 53332689952801) (lf 53332689952801)) (lf 3211601)) (node (node (lf 35736342732825) (lf 8633941003393546321948) (lf 35736342732825) (lf 35736342732825)) (node (lf 15772246211) (lf 131955623329876) (lf 15772246211) (lf 15772246211)) (node (lf 61030076833871) (lf 891817184522125344) (lf 61030076833871) (lf 61030076833871)) (lf 1105931))) (node (node (node (lf 1630343) (lf 918839882200645639) (lf 1630343) (lf 1630343)) (node (lf 62126769446929) (lf 16643981352) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775721031) (lf 909801896485847048) (lf 52232775721031) (lf 52232775721031)) (lf 17248952513)) (node (node (lf 5436219409) (lf 1035913683047514136) (lf 5436219409) (lf 5436219409)) (node (lf 105015911211163) (lf 8633977046484216512566) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454554312) (lf 7010456379322219577356) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195179)) (node (node (lf 10671595675) (lf 1080987063388209176) (lf 10671595675) (lf 10671595675)) (node (lf 56630687948871) (lf 8486421118188385828936) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808136231) (lf 999881586956828694) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)) (node (node (lf 30239724216359) (lf 8634031075386093895708) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758972044) (lf 131956831289446) (lf 13758972044) (lf 13758972044)) (node (lf 1974385) (lf 972878685722574886) (lf 1974385) (lf 1974385)) (lf 126452897726488))) (node (node (node (lf 352267) (lf 13422362635) (lf 352267) (lf 352267)) (node (lf 1466515) (lf 954868679756480556) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 7010555456314998652936) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)) (node (node (lf 14161207443) (lf 116553870049304) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211743) (lf 126456051843126) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321693) (lf 675621310113693716) (lf 6510321693) (lf 6510321693)) (lf 3244351)) (node (node (lf 51129505521677) (lf 1008892084880736284) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466154191170060422) (lf 8855491107652069310536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892553) (lf 972859988790247446) (lf 1892553) (lf 1892553)) (lf 3285391)) (node (node (lf 162730942472200) (lf 102258474057768) (lf 162730942472200) (lf 162730942472200)) (node (lf 14966972619) (lf 765696606900404250) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 93463857627178) (lf 811059) (lf 811059)) (lf 1080949681536499740)))) (node (node (node (node (lf 548871) (lf 109960223064108) (lf 548871) (lf 548871)) (node (lf 3288719403) (lf 954868679756480552) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 5682263782215928414216) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 972886383511928902) (lf 16577650871) (lf 16577650871))) (node (node (lf 647199) (lf 1035951068658057312) (lf 647199) (lf 647199)) (node (lf 105015777091751) (lf 963886874261880876) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106505241) (lf 999873890375729160) (lf 48934106505241) (lf 48934106505241)) (lf 3293463)) (node (node (lf 84023517546404981246148614) (lf 1053947873035026456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1441187619047604256) (lf 123157785346106) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12913153249393488019486) (lf 972858889278324756) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342663)) (node (node (lf 4228112407) (lf 9150404801462079504412) (lf 4228112407) (lf 4228112407)) (node (lf 118760746303624) (lf 8855401042256591503444) (lf 118760746303624) (lf 118760746303624)) (node (lf 130857655943338) (lf 972870983906312224) (lf 130857655943338) (lf 130857655943338)) (lf 3375485))) (node (node (node (lf 4630585349) (lf 1008906381149601846) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 1117010363385823272) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 675614716265152520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007725) (lf 8191327255104513048646) (lf 1007725) (lf 1007725))) (node (node (lf 1695919) (lf 16644104312) (lf 1695919) (lf 1695919)) (node (lf 16711622839) (lf 1080992560946429996) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043093) (lf 828743704692031500) (lf 136903762043093) (lf 136903762043093)) (lf 3277089)) (node (node (lf 48930482233365) (lf 963886874261880856) (lf 48930482233365) (lf 48930482233365)) (node (lf 13624729795) (lf 8486466149786613104704) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 909808493958610964) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342673)) (node (node (lf 53328528744465) (lf 7527172387765978988572) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535388921869) (lf 128657222615126) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143398363182) (lf 972886377069330464) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 100064618266648))) (node (node (node (lf 40134926016521) (lf 12886007872) (lf 40134926016521) (lf 40134926016521)) (node (lf 91882494649641645491159056) (lf 1008906378532012076) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641372183) (lf 1071931485487104008) (lf 52232641372183) (lf 52232641372183)) (lf 3195139)) (node (node (lf 96766755176584) (lf 10469212184) (lf 96766755176584) (lf 96766755176584)) (node (lf 104466155389082) (lf 9150503894947532996662) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967005387) (lf 855760899175350284) (lf 14967005387) (lf 14967005387)) (lf 3440941)) (node (node (lf 12550660251) (lf 1080992560946429976) (lf 12550660251) (lf 12550660251)) (node (lf 98531217821735768226848774) (lf 7896161336625625464904) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400238163494748198) (lf 7969741119849947774998) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490145)) (node (node (lf 56628540203047) (lf 9150548916650155622428) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 136355548954736) (lf 1695823) (lf 1695823)) (node (lf 1657386792527724592) (lf 891803990382641190) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 136348502523928))) (node (node (node (lf 1400971) (lf 1053954472319729740) (lf 1400971) (lf 1400971)) (node (lf 1515699) (lf 1053947873035026476) (lf 1515699) (lf 1515699)) (node (lf 135804116066455) (lf 7969786148149640167432) (lf 135804116066455) (lf 135804116066455)) (lf 3244301)) (node (node (lf 1220629) (lf 131948911886360) (lf 1220629) (lf 1220629)) (node (lf 106115691405487) (lf 136351656640566) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843421) (lf 7305586274501646270484) (lf 1843421) (lf 1843421)) (lf 3375425)) (node (node (lf 85837127663781805736230924) (lf 819740897712635932) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535120453701) (lf 131954818023496) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040049) (lf 999881586957221910) (lf 2040049) (lf 2040049)) (lf 3441009)) (node (node (lf 90068884532267569981440010) (lf 123151745122344) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 792724802137096230) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 972878686393663536) (lf 2023603) (lf 2023603)) (lf 10469212171)))) (node (node (node (node (lf 286739) (lf 128652189450284) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 1116998268757737512) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 666607516205088776) (lf 1745107) (lf 1745107)) (node (lf 206716307161204) (lf 122058139484240) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (node (lf 135802102669463) (lf 1117009263874179116) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 8191246156226359771144) (lf 53332287332377) (lf 53332287332377)) (lf 3162395)) (node (node (lf 819742003734659206) (lf 918844280247222296) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197744817) (lf 136351925076026) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025162959) (lf 747678907372978196) (lf 123710025162959) (lf 123710025162959)) (lf 3195211)) (node (node (lf 12819095707) (lf 8264979100320919928860) (lf 12819095707) (lf 12819095707)) (node (lf 12175328513094859710474) (lf 8634085149367948017748) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7584194637) (lf 972874282441244704) (lf 7584194637) (lf 7584194637)) (lf 3473789))) (node (node (node (lf 1105927) (lf 1080963975187660854) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 1117015860944044072) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 693629113969360904) (lf 119311307530389) (lf 119311307530389)) (lf 761917)) (node (node (lf 2214731789) (lf 85764859985944) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 16107044908) (lf 1531963) (lf 1531963)) (node (lf 123709622493385) (lf 7453151215494289850380) (lf 123709622493385) (lf 123709622493385)) (lf 3227943)) (node (node (lf 10330573011789929414664) (lf 1117009263874179096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 46734412161093) (lf 8855446067257749012544) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095064) (lf 6272586621870053474326) (lf 123709958095064) (lf 123709958095064)) (lf 3490133)) (node (node (lf 87046201075363972919820304) (lf 8633977032190565351452) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388872717) (lf 126458870415456) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 828755801064947750) (lf 132507192090799) (lf 132507192090799)) (lf 109960223064088))) (node (node (node (lf 79791760605864921497911300) (lf 963880280480464968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131954281685166) (lf 864793387331960876) (lf 131954281685166) (lf 131954281685166)) (node (lf 119311441748119) (lf 7305658325498614562824) (lf 119311441748119) (lf 119311441748119)) (lf 3482023)) (node (node (lf 1812127763) (lf 109955994943512) (lf 1812127763) (lf 1812127763)) (node (lf 4094124061) (lf 9150539923744552026166) (lf 4094124061) (lf 4094124061)) (node (lf 122060556353738) (lf 828755799320117260) (lf 122060556353738) (lf 122060556353738)) (lf 3211569)) (node (node (lf 18143888236565) (lf 16107044888) (lf 18143888236565) (lf 18143888236565)) (node (lf 127007083520195) (lf 116561655005256) (lf 127007083520195) (lf 127007083520195)) (node (lf 16577781959) (lf 101165136642070) (lf 16577781959) (lf 16577781959)) (lf 3457383)) (node (node (lf 88859811120685952352403462) (lf 123155772080156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 76974068596748) (lf 7449747535) (lf 7449747535)) (node (lf 17248952497) (lf 7969885243834116915238) (lf 17248952497) (lf 17248952497)) (lf 819740903148535836))) (node (node (node (lf 81000833945388945089052676) (lf 1008922873824018516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 918844280247222316) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 101164197216264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162383)) (node (node (lf 83418980732527781374738436) (lf 954863182198259736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911309487) (lf 105565599039546) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305045) (lf 693635708623208468) (lf 15101305045) (lf 15101305045)) (lf 3506497)) (node (node (lf 120956816408724) (lf 918820090991181852) (lf 120956816408724) (lf 120956816408724)) (node (lf 44535120453641) (lf 9150548943038434689100) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355549855944) (lf 101165404782618) (lf 136355549855944) (lf 136355549855944)) (lf 3359091)) (node (node (lf 1053944579064422538) (lf 360488) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 62128917192783) (lf 101166881873968) (lf 62128917192783) (lf 62128917192783)) (node (lf 958549) (lf 972874282441408560) (lf 958549) (lf 958549)) (lf 100064618266664)))) (node (node (node (node (lf 1138823) (lf 360459) (lf 1138823) (lf 1138823)) (node (lf 7449468967) (lf 1117004865827602472) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 8191020976244990836744) (lf 14430134467) (lf 14430134467)) (node (lf 16712130745) (lf 104458973904958) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302667) (lf 15435874315) (lf 1302667) (lf 1302667)) (node (lf 135802505322647) (lf 14362001452) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769417) (lf 8781623031379431981064) (lf 66526963769417) (lf 66526963769417)) (lf 3326235)) (node (node (lf 7896026205551422750854) (lf 1053952271081603096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140750441922736) (lf 8633977051981774651456) (lf 140750441922736) (lf 140750441922736)) (node (lf 1008928926440472734) (lf 828759098391920660) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391821)) (node (node (lf 14966841503) (lf 7379562406379015110684) (lf 14966841503) (lf 14966841503)) (node (lf 129206375243971) (lf 8855491114249139077204) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 12348686368) (lf 62129856929895) (lf 62129856929895)) (lf 9059893259))) (node (node (node (lf 581639) (lf 12214951990) (lf 581639) (lf 581639)) (node (lf 35737416605737) (lf 1080992560946429992) (lf 35737416605737) (lf 35737416605737)) (node (lf 118761551708308) (lf 101164196823048) (lf 118761551708308) (lf 118761551708308)) (lf 17249018097)) (node (node (lf 3288473609) (lf 900805692213133336) (lf 3288473609) (lf 3288473609)) (node (lf 94905178124558541550665770) (lf 7822284278442500816950) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905638600) (lf 8781316788803793485836) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3375401)) (node (node (lf 10404098780955983101962) (lf 1117010363385823256) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11953868503918762827780) (lf 131954281152576) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7181492323) (lf 101165136347158) (lf 7181492323) (lf 7181492323)) (lf 3342681)) (node (node (lf 6644097059) (lf 7822338307344378200092) (lf 6644097059) (lf 6644097059)) (node (lf 100344827939109294114947084) (lf 9150666047623862812768) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855513644349823500462) (lf 101166210383910) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 116557561364504))) (node (node (node (lf 13422895238) (lf 1053952273296474184) (lf 13422895238) (lf 13422895238)) (node (lf 1466419) (lf 1080966172666970156) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 8191102041038283653128) (lf 135804250415303) (lf 135804250415303)) (lf 3178761)) (node (node (lf 12013707411) (lf 102258474057752) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 8486511180285328752694) (lf 1564735) (lf 1564735)) (node (lf 122059885199514) (lf 1071957875780075532) (lf 122059885199514) (lf 122059885199514)) (lf 3522871)) (node (node (lf 18143888187405) (lf 837755296490520604) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023044291) (lf 117661166649416) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 999900282413105174) (lf 135805189808295) (lf 135805189808295)) (lf 3506539)) (node (node (lf 1035927981531652230) (lf 9150666010240467468316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 891789700288266252) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 828759099868315690) (lf 974931) (lf 974931)) (lf 900805696441352220))) (node (node (node (lf 918820095555379338) (lf 14228185172) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65425170161687) (lf 1080973869248479276) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287348821) (lf 855758700554993672) (lf 53332287348821) (lf 53332287348821)) (lf 3293455)) (node (node (lf 14295474325) (lf 954865381221548056) (lf 14295474325) (lf 14295474325)) (node (lf 864796144299327646) (lf 8265096210403906191418) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832803997) (lf 7969687075554907602964) (lf 14832803997) (lf 14832803997)) (lf 3195205)) (node (node (lf 1302559) (lf 1080949679992438812) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 8855491109851092566092) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261609034) (lf 828759098794573850) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408249)) (node (node (lf 33538124898317) (lf 1116992771199516712) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418129) (lf 122058139672670) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147447) (lf 104465953325118) (lf 8121147447) (lf 8121147447)) (lf 117656804573224))))) (node (node (node (node (node (lf 286725) (lf 1138728) (lf 286725) (lf 286725)) (node (lf 11068532865973856059404) (lf 1080966172666970152) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 101553901283135817486237712) (lf 630578716770140168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 122058139484228) (lf 16712130743) (lf 16712130743))) (node (node (lf 253963) (lf 1053959969877868630) (lf 253963) (lf 253963)) (node (lf 11437512784544503480342) (lf 1080976068271767596) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769431) (lf 891787497708224520) (lf 66526963769431) (lf 66526963769431)) (lf 3162391)) (node (node (lf 30238650327059) (lf 954868679756480536) (lf 30238650327059) (lf 30238650327059)) (node (lf 35738356162593) (lf 8634085135074296856634) (lf 35738356162593) (lf 35738356162593)) (node (lf 1576312652513853518) (lf 855765297221861396) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3227975)) (node (node (lf 2080595991) (lf 7527091322972686172188) (lf 2080595991) (lf 2080595991)) (node (lf 119310502125705) (lf 136353133035596) (lf 119310502125705) (lf 119310502125705)) (node (lf 15973834922) (lf 91264834125856) (lf 15973834922) (lf 15973834922)) (lf 3539321))) (node (node (node (lf 106662426919046) (lf 954863185621057590) (lf 106662426919046) (lf 106662426919046)) (node (lf 16040468655) (lf 1117009263874179112) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 7010438362724686807048) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315055288) (lf 118753162035268) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1695879) (lf 16107233392) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 1053968763756265516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103972048137830297584074776) (lf 6124985642184786214924) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3178785)) (node (node (lf 48930482233367) (lf 1008918473160097816) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033746499) (lf 112163071557696) (lf 5033746499) (lf 5033746499)) (node (lf 53332555735073) (lf 81369229721620) (lf 53332555735073) (lf 53332555735073)) (lf 3244369)) (node (node (lf 53328528777241) (lf 8855301932278463594524) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634004080183119200394) (lf 136353669906516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833839) (lf 108856349327392) (lf 61030076833839) (lf 61030076833839)) (lf 85770966892568))) (node (node (node (lf 1122313) (lf 963875882433953856) (lf 1122313) (lf 1122313)) (node (lf 91880723694654925561987088) (lf 900819985864507436) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 74772159660040) (lf 52232775720983) (lf 52232775720983)) (lf 17248821441)) (node (node (lf 9731940489) (lf 1053928081825431576) (lf 9731940489) (lf 9731940489)) (node (lf 102816351084699) (lf 9150485880549023481910) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967087307) (lf 7969687071156861091852) (lf 14967087307) (lf 14967087307)) (lf 3244331)) (node (node (lf 102814874558611) (lf 1117015860944044056) (lf 102814874558611) (lf 102814874558611)) (node (lf 98530627489893313900199942) (lf 8633995070778330677320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427854647335) (lf 6494001593950499291158) (lf 65427854647335) (lf 65427854647335)) (lf 3342687)) (node (node (lf 56628003282983) (lf 9150539909450900865052) (lf 56628003282983) (lf 56628003282983)) (node (lf 120960038027404) (lf 136354877866086) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856716849) (lf 999900283486847014) (lf 62129856716849) (lf 62129856716849)) (lf 128651921014808))) (node (node (node (lf 614411) (lf 13422911560) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 963875879145439276) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068487) (lf 792708305771692040) (lf 135804653068487) (lf 135804653068487)) (lf 3326217)) (node (node (lf 12013756563) (lf 117653515894808) (lf 12013756563) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 128655075131446) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241820749) (lf 6493929535256949604372) (lf 6241820749) (lf 6241820749)) (lf 3277119)) (node (node (lf 85837127663781805736280084) (lf 1053928081825529884) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489772093574) (lf 9150639012831959007304) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712081639) (lf 891795194960723990) (lf 16712081639) (lf 16712081639)) (lf 3309935)) (node (node (lf 1400875) (lf 105557411594280) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 96764875374624) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 855785096081817648) (lf 679987) (lf 679987)) (lf 1080949679992307723)))) (node (node (node (node (lf 155659) (lf 109960491499564) (lf 155659) (lf 155659)) (node (lf 3288719399) (lf 1008911876090232872) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 666607513789169672) (lf 5839167571) (lf 5839167571)) (node (lf 1117028512710705334) (lf 999907981276201030) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 647215) (lf 1053965467436007520) (lf 647215) (lf 647215)) (node (lf 105015777091735) (lf 1008922871206674476) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 1071931485487398920) (lf 66526426882073) (lf 66526426882073)) (lf 3326231)) (node (node (lf 84023517546408279848181766) (lf 1080969471201902616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1441187618913386528) (lf 126456320278586) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1576312102153994270) (lf 999880487445200916) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3408201)) (node (node (lf 6375596055) (lf 100066027552796) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 9150548947436481200212) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 101166881308704) (lf 7584194667) (lf 7584194667)) (lf 3391869))) (node (node (node (lf 1409392645) (lf 1008906381418037302) (lf 1409392645) (lf 1409392645)) (node (lf 12819226791) (lf 14362001448) (lf 12819226791) (lf 12819226791)) (node (lf 102762974708232082422267924) (lf 7969669054559328321544) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007709) (lf 999917870841004112) (lf 1007709) (lf 1007709))) (node (node (lf 7600842271574581133446) (lf 16643981323) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136902151184567) (lf 1117021358502264876) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509769) (lf 7010429357724455305228) (lf 123709622509769) (lf 123709622509769)) (lf 3326241)) (node (node (lf 48929945329673) (lf 1008922871206674456) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161600707) (lf 8855401031261475225664) (lf 14161600707) (lf 14161600707)) (node (lf 12986944727638820388896) (lf 972858889278717972) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3391829)) (node (node (lf 53330676293657) (lf 7822320292945868685340) (lf 53330676293657) (lf 53330676293657)) (node (lf 42336231399437) (lf 9150666042126304673878) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 118753162035232) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100064886702104))) (node (node (node (lf 40134926082057) (lf 12885426187) (lf 40134926082057) (lf 40134926082057)) (node (lf 132504104607919) (lf 1035927976698888236) (lf 132504104607919) (lf 132504104607919)) (node (lf 65426780905495) (lf 6494001586253917896712) (lf 65426780905495) (lf 65426780905495)) (lf 3318163)) (node (node (lf 1204243) (lf 2953117720) (lf 1204243) (lf 1204243)) (node (lf 102816283967642) (lf 8265096208204882935862) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967005339) (lf 972854491231813644) (lf 14967005339) (lf 14967005339)) (lf 3457325)) (node (node (lf 12550627475) (lf 1117021358502264856) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 8265096218100487585864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 8191102048734865047574) (lf 16577847527) (lf 16577847527)) (lf 3514795)) (node (node (lf 88858040197222780681601030) (lf 8634085118581622439964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 666609718516678668) (lf 5436465227) (lf 5436465227)) (node (lf 17248952559) (lf 91264834371622) (lf 17248952559) (lf 17248952559)) (lf 196615))) (node (node (node (lf 1663115) (lf 13691314252) (lf 1663115) (lf 1663115)) (node (lf 1466517) (lf 1080969471201902636) (lf 1466517) (lf 1466517)) (node (lf 9076798002144061571270) (lf 855785093397463048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260685)) (node (node (lf 46731190509587) (lf 136347495268376) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115691405471) (lf 7379562422871689527354) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810645) (lf 675621313334919188) (lf 1810645) (lf 1810645)) (lf 3408193)) (node (node (lf 86322065875085) (lf 837755296490553372) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 136352864600136) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974473) (lf 8191327228716233981974) (lf 1974473) (lf 1974473)) (lf 3457393)) (node (node (lf 129205167055019) (lf 126450682658856) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998051014) (lf 101166210785318) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1728691) (lf 1071957878195994672) (lf 1728691) (lf 1728691)) (lf 10470121500)))) (node (node (node (node (lf 548883) (lf 131950724382764) (lf 548883) (lf 548883)) (node (lf 4228243499) (lf 12885426216) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 7305577260705321746440) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 1071975470918910040) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302673) (lf 15033171979) (lf 1302673) (lf 1302673)) (node (lf 105015642841239) (lf 14227767340) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865737) (lf 8781541966586139164680) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 963857191810515078) (lf 954873077803057176) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 141300197695665) (lf 7527172407557188288576) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025162911) (lf 7969741118750436147220) (lf 123710025162911) (lf 123710025162911)) (lf 3244363)) (node (node (lf 14966579355) (lf 8633913981795782049820) (lf 14966579355) (lf 14966579355)) (node (lf 12175328513094792527882) (lf 9150593983432754987092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194605) (lf 104465953177632) (lf 7584194605) (lf 7584194605)) (lf 3506557))) (node (node (node (lf 73735) (lf 1116992772206690358) (lf 73735) (lf 73735)) (node (lf 26941189365801) (lf 15033172008) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510599237781) (lf 7305604282303086018568) (lf 121510599237781) (lf 121510599237781)) (lf 14020074998952721350716)) (node (node (lf 3288473613) (lf 819740897712504856) (lf 3288473613) (lf 3288473613)) (node (lf 33539064422427) (lf 16643981356) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930389) (lf 666609716033650700) (lf 136904298930389) (lf 136904298930389)) (lf 3260711)) (node (node (lf 10330573015638421454856) (lf 14227767320) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 97926090784102505085681668) (lf 123158187999296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589668572) (lf 7010456384819777716246) (lf 140752589668572) (lf 140752589668572)) (lf 3539285)) (node (node (lf 87046201075363972919787536) (lf 8855337961075482624028) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 51132727140365) (lf 8855491120846208843872) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407411994799) (lf 828759099599880230) (lf 131407411994799) (lf 131407411994799)) (lf 112159246352408))) (node (node (node (lf 79791760605869320014209030) (lf 1008916274136809479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 131953275027600) (lf 900822184887795756) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610110881991) (lf 7453232278088559411208) (lf 122610110881991) (lf 122610110881991)) (lf 3514795)) (node (node (lf 5570224147) (lf 123151745089560) (lf 5570224147) (lf 5570224147)) (node (lf 4362575917) (lf 116560447045686) (lf 4362575917) (lf 4362575917)) (node (lf 122060556353690) (lf 828759097855049740) (lf 122060556353690) (lf 122060556353690)) (lf 3244337)) (node (node (lf 18143888236557) (lf 16643981336) (lf 18143888236557) (lf 18143888236557)) (node (lf 127007486189767) (lf 8265105225299742343240) (lf 127007486189767) (lf 127007486189767)) (node (lf 15503777959) (lf 891813891356016662) (lf 15503777959) (lf 15503777959)) (lf 3359083)) (node (node (lf 100067236438150) (lf 126454307012636) (lf 100067236438150) (lf 100067236438150)) (node (lf 5302214727) (lf 747674512212148236) (lf 5302214727) (lf 5302214727)) (node (lf 140753663541424) (lf 8191246172719034187814) (lf 140753663541424) (lf 140753663541424)) (lf 819740903416971292))) (node (node (node (lf 81000834017446539126980612) (lf 1008922874092453972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307680279) (lf 954873077803057196) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002144061472918) (lf 972878683709308936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211535)) (node (node (lf 10182981044251920580612) (lf 1053942375476805656) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911309471) (lf 9150485882748046737466) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 6125012668180596998164) (lf 15101305037) (lf 15101305037)) (lf 3522881)) (node (node (lf 120956816408716) (lf 954848888547016732) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933166964745) (lf 9150593979034708475980) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 855768595756744730) (lf 1925227) (lf 1925227)) (lf 3391859)) (node (node (lf 128655344099466) (lf 954863182198259752) (lf 128655344099466) (lf 128655344099466)) (node (lf 53331750395977) (lf 101166881923120) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 891809488611885104) (lf 2023543) (lf 2023543)) (lf 105562176487464)))) (node (node (node (node (lf 1204359) (lf 1138732) (lf 1204359) (lf 1204359)) (node (lf 7449600047) (lf 13690830888) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 675614713043927048) (lf 14430134419) (lf 14430134419)) (node (lf 17249018073) (lf 891817185193279550) (lf 17249018073) (lf 17249018073))) (node (node (lf 1433739) (lf 1080992562758418538) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 1053965465221333036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287234073) (lf 8781650052977196253192) (lf 53332287234073) (lf 53332287234073)) (lf 3391773)) (node (node (lf 18143619768341) (lf 1080973869248479256) (lf 18143619768341) (lf 18143619768341)) (node (lf 140750441873584) (lf 8855337980866691924032) (lf 140750441873584) (lf 140750441873584)) (node (lf 1843297) (lf 7969786154746709934100) (lf 1843297) (lf 1843297)) (lf 3457357)) (node (node (lf 53328528793629) (lf 7896071240443822080028) (lf 53328528793629) (lf 53328528793629)) (node (lf 15772262603) (lf 9150639019429028773972) (lf 15772262603) (lf 15772262603)) (node (lf 62129856929871) (lf 118759604551712) (lf 62129856929871) (lf 62129856929871)) (lf 9060024331))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (node (lf 62125695672361) (lf 15704342568) (lf 62125695672361) (lf 62125695672361)) (node (lf 120960574963860) (lf 855758700152094728) (lf 120960574963860) (lf 120960574963860)) (lf 17249018081)) (node (node (lf 5435957257) (lf 918820090991050776) (lf 5435957257) (lf 5435957257)) (node (lf 94905178115550791936065562) (lf 105565330604086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570708) (lf 5682272791614206427148) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3424553)) (node (node (lf 10404224882845128286218) (lf 14362001432) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1630279) (lf 136352327729216) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 855766396733489174) (lf 1892455) (lf 1892455)) (lf 3162463)) (node (node (lf 1368103) (lf 8265060165114212745244) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 131956428636256) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080995317913600174) (lf 891813892429758502) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 117656804573208))) (node (node (node (lf 1138699) (lf 1117002667811340360) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 12482723884) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 8781397851398063046664) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 14161191059) (lf 105557411594264) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 8855446061760190873654) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 891789696731480076) (lf 1810525) (lf 1810525)) (lf 3359035)) (node (node (lf 33537319477269) (lf 864776894657396764) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023109831) (lf 9150593976835685220424) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720617126) (lf 1071957876451164182) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162479)) (node (node (lf 26940786663433) (lf 131951865233436) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 972854493581082636) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 972878685991010346) (lf 974899) (lf 974899)) (lf 918820094950866972))) (node (node (node (lf 112159850864778) (lf 14227767307) (lf 112159850864778) (lf 112159850864778)) (node (lf 11437260579116744491030) (lf 1117002666804314156) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106603593) (lf 7305766411889671651336) (lf 48934106603593) (lf 48934106603593)) (lf 3326223)) (node (node (lf 116558702747794) (lf 1008908577555300376) (lf 116558702747794) (lf 116558702747794)) (node (lf 864796144299262110) (lf 8634031091878768312378) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832738461) (lf 747678904554356756) (lf 14832738461) (lf 14832738461)) (lf 3227973)) (node (node (lf 2214846491) (lf 1116978477548273692) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 9150639015030982262860) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609002) (lf 972862187813503002) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424633)) (node (node (lf 11068316686594672508940) (lf 12214255656) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62128917192777) (lf 122058139721822) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 972881985465417790) (lf 7986798647) (lf 7986798647)) (lf 123154362794024))))))
set_option maxRecDepth 524288 in
private def p27366 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5fc05e812b03be00ac0aa8f109d4f00ec7534ec981aa00e47644e9189fa3a4274ec6051d3939fe0368e7e810301a4040407f80d201fa0ebc04303ad0e9e03783a683b7010c0ed41d9808607620eec04303b907ce03681f283eb01b40fa41f180da07c20fbc06d03ed0d8e0228362822b010408a411b8082046a08ec041023901f6034807c80f701a403d41198082046208bc041022d0546035815086cb01141b24367808a0d9a1b0c04506c139761968e5c9eab04c40d94f119e22014275ec0411d793cde294837f1e6d1b3e3b886ce9db702f476d4f538c8e390a1b4c04506d11b9634486e49ea314747a5c41b09b51ba63a286e88e331bac38c46958f121a52362c2310cf7010c7a541ed8d8a07b202dc03f00b5024633d80909dd700fc7754f4f8712016a328c65100ed3c5e1138f168d0b03cc3b286849e9b171c2034f4b8aa607627a4c59d14853d1e0328ee69e8b1c0c32e4f43806e019c3278f2c9e831be437b830e9e0b3c140db4f3f864e3c920e9c1d301213a9e10a8ea69c9313ac7244f3d8e0a1c563c587149da701b411080ae8ceb00dc04886750f12197402a80071e3d1c1e0488ed3021519e604886750cf21e243bc865d0e0e014c00483469e77010c11180ae9e730dec2024f3780ae3cd677681b69e6306240318f309e6709ec35c4f3181aa09ec7734f2d879e00dc1938f2c9e5f00dc796c37506913ca679480909e571c8c2034f298cf2198402a467f8cfe0242793c037024a042a792c57b072d39462928e5084fb1984393427784fa09dc7244f23847e090450b4f07824a3c1a790c67501213c7e75581d08eef1e443bb85e89e3b0b7c4814ed9824a02ec0ef820f0d713b46183824c9d77149420446b9806e3b443a286b9039e00540038eba9da300dc332868d1db1074e76881d28dcf1d943734ec380360244761864c9e37036413946c98e8a1b2278cc0410336116c08b46ff8ef21bfa386c6eb0e193c5e2e882588ca3194404846778cee0242728c0910812394433a4f15805600dc05d815500a61a040794f139dfa0c3a788ceed03613c3e330866c9deb010c77a41eb80ca07aa786c1e11e171b043c14f0985ae08f418746538ca61afa370c7910dc13c1e01b80bb030206c40848f058d121aaa781c72d0dd619ca780c0c904a53bfe03480c900f53bf639786f09df7185477cc6370efa1e443c746c18ee21b0277bc0970146016232bc6570e693bd611181d68eff090c184472f8f021dfa33ec67d01211b7e3c8872e8cb70c2432d86de9de7065418146818d021e2c32f4ef1812e027403d4ead8082066475646c581223b0c3624eef837215140ea46b58ef21ad2776c6ab0cc31de43304edb8076077c76d4eeb818e0162774c12503613b9e01c80911da60442772c79b0dbd3b8e05583029db700ac028466b8f1619aa369c6d3049139262f486371c921dd2768ced10d693b2e01d8eda8d6305fc0ab809100ea194633a87890cd1193e38680910ca219fa325c6b10d72192c327865d0e163b2a770c67901213b2e76580549dbf02441a486791dbb1de43834edb8372074276cc051000a0422766cecd01213b5e1178043051a075a76aced301213b3e76780908d131de43444ed38d123b463bc86789d9f19ec73381089d9b19f412586d98c9e1b62765c00906911a1e3c486869d4b01440488ea50cb91a6e3b2869a9d6f3adc3584ec9830e0422763c7890d611a5e3c586968e071e243814ec581221a5c761c78b0ced3b0635381b29d7f025c1294ebd81b20452345c68b0eca1ada75dc10900a23ae63438eb78f12197275ac1b11d6703cc354c6a91d631e2c3404ea980da3aa2757c64f0d711d663c887589d5b0a3c08a4eab8d720244327867c9d5308ac0fa4ea78372073a369c0910da63a963c486749d4702641814ea1808608bc0eb405d807e01723b7c043045e076232ac5cb05fb19543b742fb85fa02a417d4e9f81560bfa36ec4fb0871196632c86dc9d3b12b431346578cae1e1274dc4e5034e14b203cc07907953a662fc86129d0f3a1c36f4e9784c209ca74ac607055a189a376c6070c820abc313465b8cb61bb2748c413095a3a42749c41309fa3a4607e843a9d1f1bb436dc79b0db5194e32986f09d1b13c431d4e8b820a0a0a350c6a10e631e0439846918cae1a42744c04f091a30ba743c79b0ef51ce63cd87389d0b07cc1664e8384a2093c0574e8189fe01e40bb4451820a114273fc22b03e106ae12281ab061d39f6278839f078539ee309852b1cf31dfc3c0874a9cef0b2c1678e7580da08ac0f94e7388d2118c0754e71807e032c02c4e6f807e0e2c02e4e6d8422092c17486d30dc71e243714e6b808a0d8c30483609cd31c24733c7650d15399602283e31cc70d8c730c5550be1397e05080a7004d397602283e306c1396e1f680ae9cb300fc02c473f8f121cfa72bc0d901fd395627b83ca9ca700fc065805a9ca31e243914477844e1702238c4770bd611c2727c41d083e009a726c63706121e3c3c886ee8c2f17f425086169c9713fc31d4e498f361e32723c2011c8b18dc36787710f29390e27b863a9c8317cc2fd848f0c2d38fe2f985fd0c2d38f616c82db14dd38ee4d382d712f938e620b8419004d38de2cb82410b9938d6315825f05be0b4415e4e338482165c1004e3183920782309c5f30c252dde1fc83ff16ed) (q (ReplayFast.packedGroup 6 0x1ac15f8be51e85195632a8774998701a4036806b198635cc0ae8cf8999b3d9c2c442bd8c560b4c15e489f8b1621b240acccd113e165c40a4ccd8b1e164c40b4cc580d201ac6668cc49a0f17f48254ccda082341c0ad8ccc998b33146bb504b8506184c32cc6590f0d3d2e037806b1e9521e643c8493111d41263028626a08f008404e8114a08b027c0498256a0870bf43ba47318e6219327f2cfe5085533ee3c38614998b33ec0ae8cc4a08305540ab8cae999f056c667503f84520762772c22303b11e361f48e3c857b164c0f4878d1dca0af281ec065041a19f281dc3db064e15141a750398a8a0d3281bc0d50e0d3fc61d384f11fe102de05b80c1180d40d614b8114a06704a408750318a421432817ce0506f6384a816c3eb06cd40ae110858503e540a611081f0a04f0b5c1855025883a119c2f8428780820a1a7e9c41b1fa5408e1d683ab196140862f9901f9c7e0b5c77c501d85ae0904726457f9f6e15fa80dc5cb20330bf43c145398a720d1a2efccb902523282143c04508e109fe13f85df050d35961bf837b1ac9405e1128252a02b1d343c94f3180663cc2809c57b0b554046036822b015d1a061be84270d02014a807c0d101aa328a340c68101e91c1e01c8706a01b182c2f8500b813602642df50098b8e0932803c19301c20472802c45720070fa41b34fe787c63f9a76ac1811daa043a800c195058a08ac17c4fff858a39fa7fec2ff05863dba12dc0c900fd095612d809904a93fee11283029ff3103c23e842c9fef190431d4ff589ea18ea7f9c4f508713fc620d84d69fdf036c0a847498d3e1d227f6c22b06013fae20a84389fd30fb42e04fe7865a0d8a31ec63d0c753f9639a87929fc718fc31d4fe1882a10fa7efc6330c6a01840328fbe9fbb183423c4fdb882610f27ecc41308753f467e8842c9faf191c18d4fd589e63f4e0a584d69fa31cd43c286128e631cc42164fcf8dfa1c927e6c6450c753f2e3a4874b0dbe3f26397842d0bba184a7e3c1af0a5d3f161fd859507793ed62728fb49f87105426a4efd9dfa0c2a7e0c72f1c7d3efe12082049f7b137c31d4fbb9df2184a7dcc26305913ede397875a9f6b018c03082d91f6706a40b44fb18e5e184a7d7c6470c753bce11582c51de53eb601d870b1dba3abc770801103a13eae27884da9e8b0d247a280549f53084418382e68dd30844183867d0dd20b9a7d3c02d06e20d2429ccf4500a514d629c86390a693e96073826302a13e8e0c981149f43063413d81089f3f106c276851109a93e7605c8031076a01da7cdc15101d213527ccc38b00b53e5e0ce851c9f2b009406e80df06d23e4e2ac85f09dd73bac0b94f91865e17c27c7c70d068d07b60328217057207b27c6c4f707853ade75b81d09f1713f40bb4f89862e18ea7c3c38700b53e1612b8f838c8a0c6a7c0c2b506053dfe1f483689efb0f4c3a74f7b808206640574f0f80520dec1da80531e1e01d27bcc19b02293a3e74783089d831a1c7604f7783320894188828f05f13dd611385d104ad3dce27d863a9ee309d41804f6f85fe0c047b6c267059d3dae17780ae9ed3067472d4f678b1616fa36ec4130db93d9629484049ec70c8c1a34f6189ce18da7afc3ed1e5d396e1198e5a9ebb09f42024f5b9dda06ca7acc3b500e93d5e29481b29e9f026404b82fe9e873b943c64f3f8e9e19fc32e870d00aa00241a34f39889a044279bc74f1d813cae3a78f2a9e63109c07a4f2f84661702759ceb303653c9e35381b49e4b098c1674f21888614fc1b44f1f8cc2015278ac6f70c6d3bbe0c5874e9db308cc18042a7854e045a768c45f070a0d9a764c1251d913aee3128574854f1834150429f853e17b41534e65806e3cda328c0610ca1398e01d8f1e83a700ec0e946b1816a1ac271ec0451cc538ee1eb8f428c9700f43254e33865a39923cdc0bf1e711e661e98eba8f2f0844768479580ce3c923c8c0671e7d1e3e10d8f308f1700f4777478981a63c523c0c0451e9d1de60c08f268ee3060476c476987a23cba02ac03700a9014601b805080a700dc0294057806e015a2c0c6290b0115fe314857e8afb18a42be41cf8076073a03bc06100ed04f6031813c8283018c0a0434b807a0d2a1a4c03d06910e4e0338392868f00f41a3434f807a0d3a1a6c03d069904fe031813e83ab00ec0ea41d180760742088c0390221042e01c810a821b00e4086410f8072043a084c03902110e460338390872b019c1ca407580c201d2217c5f5085d10c62fa8430885b17d4216439780ce0e5a30ac5f30c290af631582bc857f18ac15f46198be61862215c5f508551d9e71e8e3a8ecb0b5c71940598082016235fc7810d7d1d7e3c8878e8e3b1e4438e46cb8f221b2a34fc7910d3d1a0e3bc86828e9f1e2479047138f121d7a37cc7890e251bde37c86f68da31be436846c38df21b0a352c6f90d491a4e37c86928e9b1d3c3a647358e9e1cd2390c74f0e411a8e3a786a28eab1dc43aa471f8ee21c7a388c7710e2117a63cd85e88eaf1e6c3ab47538f361d4a375c6eb0ed11d1e37587468e7b1bac39e472d8dd61cb2380c6eb0e011d163a287668e871d943a1473b8eca1cea356c7650d59006e3c5801a8dfb1e2c37e46378f3218da3c9c7970c6d1e3e3c786368f1b1e3431b47758f2a18da326c7930c6d17a63ba85e88037193400d4f11806e) (ReplayFast.packedGroup 6 0x30563ff8899110922363da856d10a11ffe44c87fe90b3011442c837506f6349242cc045007e215660b836d182920d6020803f20a51ffe15787ff10a920061ba837b1c011ffe41a88010ffd21563fe8625008600fc62887fd008618940208d49008604946c147fd90aa1ff444687b48ffb216437687fd008615ac446888520b6376a446c8590562414242cd05b1132216442a87fd008601046b78ddb1b6204946b6901490b31ff401f905b193521563fe82af20b6011401f8c9b06ea38b2428c7c107fe1f2a400c5710ada1fec1ff8800905b103c21547fd808a010401f882d0ffe416c23887fd090a0e343fd482d808a010c44c882d0c820ac4313904920a2416c30188550f7e22147e484491bad20b642c882d03be0abc1bf8899111a214409487b51adb15ac44248998c0e0ab47c54851812a02940208d451a7635b412c857310a1223629481310f8120b642c82af008a010401f8899055a22346158c1f06e614a480a856b1059226601f905b18f12236157803f111a1f04294905b1895223601f90510246049c1388c0e90b30abc0218041007e21646b688510ae6223444c8c21024e30e244cc043008204a40988d38911b0254052825900861ecc3e087cb0a52090c6c048598086010401f8c5d1a9e362c09485290f8120d62b1856d10b220b41ff88350392226242dc3231f4d21662b1857110b520864108243106921467178855111a2142157c2af1ada413442c4e2f8f8221543da888d09221eea42cc0a70146011402090590a39215671788591106127c42a48598912123442c4e2f8f821ed424287be911b0114020841308e921464288499092a2162428c875093e2142416c82d039222326b6c0a70146181428e42afa09a38bc02082af1ad9417e37e83369f93010c0208d4f0ad622142448e2b905a22340e487fe910b1eac7e487ac855f011415784491c550abe020904d008a11c401f82af1936010401f8c310f7e049c62542afa09a417c8308041008a11c483182af0f7e1ff4415804f039221542b58884a0c70104826804508e2220c42390630f7e01040d78d44a0c70104826804508e2211c44187bf035e04a46d85061808201142388043007e376c62e8d4f02521efa82fd04d20b6385282ec885105607243fe505b814e028c02280410a3a181482cc41b08e94146020905120b204a40988d3ca0b341440208d5b024a367a828d051008200fc82bcc77024e3092826d04d0fa1414e68290531826010401f9055823e3092829c0411a0a414601f8c3c9a0b3414092812b19d1341668281211a79413e0ea868b022141363128d589b4304946d0504b808200fc6188c4b023e3072642c041007e30c413d8c84a08f13cc0a58174a08320b40d78820a02b21643da81af108533be092812b19dd3f6644181af108d3f260e487c49f5313cc31d4d57808a010401f8d5718e604946cd485b9046072442d4f8b8086010413082a49ab3010401f8d5918ea04946ce4f678cc61c241ba83470012014a7a5c1831f51192e32581d09e87064c22f81169e3f13cc0bd4efb86460dbc1a34ef9843a074275bcf1f0e4d3a2e1e783ab1bcb0e4419b8d738dfe1c5a69ac3eb06c5346e2ab81d89a0f026c04c85c29a0308540ea4cf9818e016a67ac1af19ab3bf430c4cc98826331630685f0998713e429b4cc180fe05da1e4c39f079132fe3ba871f07812f96306846e8afb167429e857c916331446de83711b7d22962ce8dc8913f3adc02a48419aa236dc13d8de68fdf1fbc420488f89d203c467b48878bea3912440c1e91bc921e6259904890ef01bc03584f309b10f1e0378069078d21a612b831e907b17bc139481fa02a14b23f7c83d19c6207c0bc88690fde21dc44081e90b26097c1698069004201b42748be519aa056c07f8d1a90ef2294436c06f00da162a3dcc7b9104921ae27f83c690d301a403584f302ed20be1da843082f305e440f47bd8f7a331415c882e906712d421c48298efa18520b9c27100d201ac0b9417982f221023f1c06900d63e2a3dcc06900d61ee23e4c4f509523f62352c5ad0e8a19f20bcc2b1116205e43528828857b17cc15e46a58f920ac4458806f00da07a42c587e282d718dc352816a905f01a40358cbf19891f8e26f82d30c5617cc41985fd09de13b4278887910da16647dd47c9a08e0ac445881791f5e1f8c3e4882984e21ef43f747c983d20ae415d87c8904b028404e806f00d63d2c28e84d88f9301bc036858b0f92223c41984a11e96341c08288868fc7024c037806d00d620940f482710b1639643e487e3111e069c6998cf5024230ca412c06d00d634d4036806b1ae609c43de8cf9023e1ea23e1c5f31df51ef60368cc30f7a055c0ad8d008f7b330c034806d19520554664417980d201ac0bc87b989f205da0bcc1790f7213fc660417989e620942cc82d30c5617cc034806b02f203b407e87bd10521f0c417849b1f821932414c5f309261e4c32687351f911ef62f987bd105221dc77c8616904b01a403584df09ce138c0bc80fd10ed1ee6169862b0be601a403587b9104a21ac30b872f113e193426f84e102f203f4434489f80de01b42c9889e99c701bc03584ef19c535c63008e8a99ef103c241842c99c7105426d4cc180d201ac1388178997f330413d8ce31a66057465f4cc180d201ac6b88cf702ba33025f2c62b00da))) (q (q (ReplayFast.packedGroup 6 0x3ace0ce8ed89cb713847fc4e2f89e63f4a716c0e11f4538ae06587808c2f17cc30b4e03845207c26ebcdd700fd38062a2864a9bb7052c26c4dd7813207ca6d3c22d015d36961fd852a8caf195c7204d918e5e18526c0c4ab08711d662be87590ed6172a6bcc22303b903de21380f68cf319e400180130a7135be3a78013068d35b67db86129aab173480c86189a8317bc1524d2b9d72014a680c26305950d2e191834a8f8b0f9c11685830b79192e3e2864a999f06e46804a919522165c5ce47ab8f56333c6bc443b89ea10ea693c60d0c160d92692cb630b3a2da2670c60d08d20a9266fc03f018e396a663c37f0a52102264fc0c700f9326e2768c97882a135a647c1971fdd323632285d698bf0c941d5839098af0b3c1814c558aa234d22ddc39d0b0916e62dc80ad0b75313e1bc83b5006202e41e88323189e3bec3828edd0dfa1c9c19b84950809313e1bc83b5006202e42418489066e3f3c202489380c603540c38ec29107120c244848f172d21d60658f988feb1fd443a848710e51fd62498481110517a62a28ef881eb17a407a8041189e0dc41ba8d628bd303d402287f506e2224c2f447f58fea1f4408f8c549127315c3fa46c983d61b2481e47fd84ea40023f2c31106011eae0ae8155198d140e2f585ef055112ce226810a837b090416b830e81eb317c3fa804501ea366c0de8d9101da1f9402280411a82010c6c280a5012a094c15583110f5a09ec6d242af8622094a0dec7f518be03d402280ed008636140ef87e50f5503d662f8045008232340de80f50302359c1bd8d6081eb317c3fa812b017600ac1b58045008601041578dd31ace37dc0688edb03be083c32e87fd0d0e147c3bc88931c521e7c07a42af98be1fd409580bb008a010c1bd84b303661aac33082af1db63732157c0451be106f60de84b318be0dec64687f5025602ec01582af01a2060475944b38a3e12ca157c045008235820decc8d18be1fd402280430082382c6e98d6701a20abc1828311037a3c1a157c0a5012a094a07ac18101a204ac05d802b006a197432f86630d0e1d3c75886ad0ef203d40d98443084a147c28182af097532363fa8095008a054c0ae8c8d00f63382646c7f502a6317c1bd815d008a337c04a807a896714942594c7382ba31ca642c0650372006a639c0b500e9317e01f80450fea010461587d1023e310a62bc11f0fa1224e223848509160abc4494c55808a00fc42ccc41188e0db462147f58fea011401f885918e631c41b68c74989f010401f8c29189b0db461648598fea09c401f88591831311662a8c5306da316261bc27b0ee11ff60928f5b00a11fd6622837b186e1fd413887fc8feb31141bd87f4988b30dc0228e0104e234923fac0450fe930de1ba83711a4e0dd41b882711c0530d6020803f030a063c60f4c338a8a226a60acc150cfd308639f8508982f07a471a4c158e8e1432606c5ef0bda11e2603c5fb0c25301605280a30c8e0c02452c0bd03be083c3a787070cba0014028488d86ea384a428c1b91cc5212610a8eca8f4b1e9477048478d6a0742411c0a5012a09622f4cda706ea36a20dec27b1c3d06ee0de81bb0bd120863848edd1cce3b84007810a8d63018c35847fd808a34aa3fbcd55024a36623face0b0f970dc470144b389660dec3e5804500821f446b081251b4d1f9602280411a82048468547df88261ede27d843e8f1f0e7c2c244b3855e12cc24e849f0f9912ce02287cb007e310c01f87cb008a01046158181055e324c1b584c3088613140218c5507e60fdc20087e50f1e305c068811f096608741078c970ba231a23c7c045007e324c21b878f0f6e069c07e87de8f1f00fc02280411856010c62a8c95078618ec32285cf192e134410e878f186d1f961b582af008a1f2c01f8c93098a010461583ff10a2047c0d38c1701fa1f923e5c3ff114e0dd41b9836b055e029c051803f0f9614742618c9a8f9710041fb83f306ea1f2c32285cf0baa1fd43fb8043008200fc01a8c5d1842317c62784d10426315c033832707221c6433f818118711fde20d87fd09a21fda3fec0a501460114020803f193e11e42a2860d0c120c0464288308fef110c01f87f7189a3114193903b1e7a0e423fbc7d1035e21323fac40107e60dd41b687cb0c8a173c05380a30086010401f8c8d0a3a110c6298c29191e30d410e878f814a028c01f803500c603540c3878f206e19dc773869704ea04f418081a7187d1f2e15787b3007e0db41ba837319160dac26247c1864e0e423dac187206d1ece277863a82b7056c6078c0302ae30320adc7b3180e056c61947b382ba055460244b38f3a1c1a157c2af0ffa18942598045007e193c01f83750f470db4638464f900231ca259c7fd096622643e087b50c4a029404a80430ae615ac3d987ab0f96096444282431b6d12ce44c87c1012a1ff431280a50c9e12cc2b9856b04b21e8c82087f51042363a3d1c04300821e8c42387f7109204143ffc1c91a911e8e02180410f463f640d781051c5635223d1c0430082360c69e810520b9193e05187c10ffa189415780450086010401f80350f4640544118d9b1b0630f469e83d104f602fc08181051b2e3b646d1821d0c9e40e23e3c4e10a591f1600c80071e891f0615887ff055e029c05280430f8222342b9856b0f961f141fd87b7182a39f43e385bd1149) (ReplayFast.packedGroup 6 0xf0a6fbcc6b1be60dc46fb511d828a135a88dcd5b18ee37b46e287711b3d446616982d715e9445601391072229445e30591010be1445607c8272a2272d5484f8b6916c62d845b784e10c52164c2fc906ea2230b7c588501f8b32082255cc5f316fe2c4455c8b0d0c52424480f508193fe282416f8a16a0ff420483f510f854a443607285f0a2172f2c0f48b149fa718347e945b58b1616d40f8510981f2009a883c265004d441652f8aa5156e29cc5bf862b05a242447ddc5f3210e3eea876c043014a43b2145c28b0be1440e23084550be11dde2f98776a20309a401347fb81ea1fea87fc23103b1229601d88a4997f2f2c5b79095174e32fc58a50fd89c60fdc2974cbf8b2217d416883f7197d424627084e316e5423e16f82d11da912462489091211d43a68748b0ca1f72dbc19a8ba6a04f2c8c5938335165537fe2f782a089232dbc5d38491178134c66ff8ded060e367a697cb4d204e34ba5a6cd31169919e601e8678a1f3183c2f850f789f23f8a06ec0dd21eb037c2f850f384d20a82874caf915f643a458250f195d60b7c58950ef81c611d20f6c1b903d943a61fb90e8a1db010405182ff053d43ae21184d6975717ec2fc8baaa1d30cd42488e269ed70bb47b54d6389f23eba496c92d092e2a3624d8922925b2d5425189368917122c5468497094624b2546c48b16aa126c48c448b8902122c5aa48e7951a120424d88e6951b2a3424788e4971743a48768d6296a32d444a8849909062d625a8cb8b126612345a8447fa1d643b4491847f127d43b624c848316b943ae5aa8b91091a24da874cb8f126a12345a94d63924211fc49e4d6183e63ee2614cd6318520dd46b0446f88ea3de4237480d81ea2032873c14b09b5439604c80970601438e8438612a1c304146ad50df8c522e82228c40f08a138be2888e2e8c7f18fc258853a9d0b13e429d414382863a1286ec64309f218ea86dc2b10635436638a8724a1af18fc25c853aa1ab052c16550d389362522868c14b1c5e146c7f650cf8d961bba866cf0308091b2610686c8a04f06bc62481211a853c5616b8f15204d431e15690c6a197013c0f25099a1322efa135c26b1ced432627f863ca18f03f413950c584820b5c84950c3820a013c09b852f0ea31a4c3a850c184862ab2850c53d0bfe16745abc1c90a952d368508b4d0912245a49cc93916ae120c48d50bf81361472851c14b214542de85b8200a17b08f471850bb8486355285cc2dd216f079c7dc50b584862982859c2d70ebd41861fd823f0b9918de16b81af20c218da858c23f0b9542be1fd90ad847e3552855c2dd1a0142a67f2906ea14f090432a50a5855a3a5a851c2631ced24e623f849912714286242849f1259427e59182d71501427614682c89fdb0b3c7f682caa13709042e550998b3a2ed284bc5b91bdd42563148bcaa12706bc1874fe58bba3f92848c493092e126c48d457f8afe1852548ca910b1e164c549508f973212745aa508d9732128449b508b847e0802844c23d06113a1604e8e849ff30f9428e401d80d60074842447da11611f47fc9088a117423c846908aa11f2e245cb848b169d4236240849716ad422e5af847f175142265c7848516a5421e2fe85f915c9421616582cd00da41f2841c06b00da0b32840c4a1090e127448c507fa0fe123c2518b56a0ff246c2458938a0fb09ac013507b815a026c12b5075844207ca5bfcb7f0b22164c5454b7f956216645c04a87a0ea164c2c78ab4950b2a142c885930b1e2a1a557caaf0b22164c5444aaf955e16645bf50798b26163c52850778b1e164c5504e858152067474243bd87f601cc1de50759792165c5584b7d8bde39da542ca8516fa16645564a858b2a165c5425073822a11e27b3c4e51ecd41c60278138a0df17cc7dd4fb380e63eca836c6090be141ae2758964a0d341a45bc84eb13a941a627184e51381419e13386070be101e627f8078a0cb18142f847538ea61dea831c60b0549418637b8f0897cb106c5f24fe58bea3f9282dc7370d2604e282cc1050e6e1a4c09943598c120d642375053834a3c22826c5f90c292dc619885f0937f099c17582ca937b26fc5b889bd09c6270a5b8c4e509d62dc24dfc4e709c213a44df5041835235b281dc423029e135a81cc32d07c60e9a81bc6090abd40c60d488c69cf314b473c8612a05f03d4431501981ea217a421c0f510853c4e20e80269adb3c4c30948298c1211ba3bbc6290a7a17e43bb88288afb17e46b6857ca0131d7c3be86189a6312546984ff9890e12745a64fd9804e09ac7e9c41f0be13f3e14e85f09f9322f47dbd02f18ed3e9e32185369f4739e430c4f958b3a2e6a76acefd1c7d1f7601c8ed48d4303d43ee41678d42059a7b3c1a902cd3d6611481f488fb1244249847d16b534c6248847d123134be6868d2f0a4a34c27aac22d0b7d33d62508cf483db06240f64e65817e399207bc03301ed331e05f8cc69e8b02fc7b34e8b864a3a2a7a1c0c520113cf605d8f549e1f0f4c8184f0787d63e5271dc0bf1c75337e0348cde990b00ec6424ef9831605021e4c4f107913b6e1ef90389db302e47ac4ecb81723c3a3ccc0c30f311e5e06087968f2b0f6c3ca479187ae1e423c5c2190f151e260958788906713d44194ddb89e6376a62fc3cf18bd31ce0178c729d8703847a1457d8b1e15f205bc0bd016d)) (q (ReplayFast.packedGroup 6 0x1fba8ddc51d09da136a8dccf2505fd46de0ab81b2a36b3b741a44f2580da01ac79244dd883613728d9c6290b2213ac3af51b1804a10847d58ce799ce13528d7c9c709c2274a8d6c027029e42128d5c6290b1e41ba32ac5f30ca946a616d84e50ebd469e1198586a34b03440c7810aa34702fc42d51a18df60cea8cfc01903a13bf605f86b6972717f477e49319726128449849418926126c4a0504b8066412a5abc60b05510afe0f482be8bff17fc5ab457f8a7a16742bf519d858e133c2f8519b8c560b4472650efa1de11ba8ccc4571cb908061698200a32f0fe42e64df586f637d28cac39f1bb544960cb9124a32702f406080c5188d3d0e29281b49ae70c941c98d7306713c562fe8614876317443e24249801202fc02a86670e5a199436c801307aa171c7a18f4d1e52092466382e507660ec478a519181b6037c26b518f89fa10fa6c0c4131b0146362d885849bff17ac6ff4e0187be38028c5c183018619fa8a1c5ff0392450a32dce3505be196a8c4c5f509d21d7a67eccb919fa055c686485d8af621728c3c271063d415e82b8131024a356a29dc64709ea14ea8c2c0d50215460e06a813c9f3706541628f9a9a6f060c69b51818052014a561c5fd0bf62b0a673c19702a1308e0cd811a9823339c6118c10a2ff0a6414983189e0b0604782517d830245ec782cf05021145ee08f8cac8e031c043394f5781863d5a8bcc22903ad44260709108a2ef046c8bac09700b545ce1f1832d06d145c67d683491213004c00c8e62876f0edc10448c3921206bc0d488c2921324240d3899ea2df45bc59b8913034e26aa8b7d16f13aa06944a4516f835e06a44664f6586e63d92295c3e107aa14aa8b6c3e10b5d45ae1cf8faaa2d3036408c5167846207728b2c1990235458e24d9144a2c30f3c203481f89ca207a8afc4e901e210c254ac0fd1d2d23968af88e909262392477ca9515461254477515f8942126c54750c784c2431a8aec3a509a9456e1558e96a2b307bc8514f4d818a3d32794c0371e51455e116858303e945560c784471f51454e1ee8efaa2a30f442248efa9e7b0f5c19383468a47148c0c28f3c8d0300ac3404f39831e3ce2825c32306de109c19b4f558b063d52673c12b024a339a64bc4ef192d1c3e36f870e9a8b02f402a4d0f8cc6014a679c04120963514687812519e53516090812b1a89453e0a585ef05950b9e10d82e6a29b07342a54da19aba368463c514b8c1a222a8a4c583074d36962718da481af035c068842ca28f02ec0d88eed00a539e627084931cf14516274906ea287097c16f8280a283182c7c5513f8ab643fa7b3c2d91ecd3d161e88f449e87084c7a14779823e1de286bc4f721ad439e27990e699bf067466f50eb89e643aa7f5c4ef1fd53b3e01c8ece8dd3060c3744821807220823bcc1811f511ade1bd802d00a514e635b866300a2001c0e84005824a3d141ba8e670ef2005c00285388f6b018c3da513d8486393289dc26504e53bf677e86148a5b06a4272852ca273348463b81211ab544de05480ab0b7d44d6089847521f611ca899c2910be144c616f83089edf17ac2f680ea803b01ac036809d013e3dbc00e512f818e01fa611c12b023e308a697cd2f167d051e01381472109415620e8332908709848064331908643742488330852b0a542f8420183d20802682cd05187a4154609512d86822eca198d0dd066144ae315862916210cc64218330a25316c42c3512780d601b41674e059bbe37b40fd8cd8866313cc19884c5079605ec138805d1c0942468488b9909ce2de2892c19d0595448e2708a28a243138429750eb829243aa88dc22103e9331620d8cc4a03302b480c51138442089c2c351098326045a0f2c23d03c93afe0548ebea1d30b4452f4f4f9e9e405a80cc09b04a53b660188ed89fa7098c1394e0599b2384c7028fb7076a2d2a7e7c5d10b0d35fe6bf8d0d183604946784fa981a2042a788c8ff11fb124c47e4331866213cc7e64d7f9a5230bc0958d429a53047c0908c48910336ac6e88c8b1bea34a47888d7e86630cc4421c4fd01fa10fc220841321ba130a3fdc2a50542066408b4331a1ba124419845d78ff62ae2198c881029622048518263059e34041158f010ac240fc67c85d720320cc23fdcfd31e25175e44090a304c60b3c680822b1e02158481f82dd19f218643c386f70ff60cc619885cf1f510cc686e80690b0a210c03f90e50bae09d431c84c502ea03e4138802722360cc47e7484389fe16ec88481748ff720343fd884321130b5c844502798ee37b40ef8dc4910343744404ff99ff2136a440c49121d222042b084f300d2409c013910b81f205240ba51058466170a87dc3e906c543a62da839f00fe0264279863b03e2173c2c35027901a03d48895009a2162ada698c44d0f6934be58a82df15d92bd62f990088b6b16d42c248818ac213cc31d85cf0baa448465f849111012ae61308cc4910301fc7a781f715722c9c59d8a73166e409c5918af507ee220265fc39b07852ae621084f319f201c403f8097013634c40b78d2f220a2ae45e08b87212243ec65f4ab985ae421c8918ab89a5f098474b85f10bee183414a851d098a43a41689123178234bc4ab51238c562dfc30c906f0efa42443658aa5177607a41035121874a1612153c2a7053d34c60ba8271098a34c288fc4ff073a) (ReplayFast.packedGroup 6 0x19c811802d1dc2073637f8338838f3bdc653821b039a071c65792551d7248d239ec73d196248fc65b8ef7194e00ec0be802d0d6e494c32e81c90d0e1d3c031800f194604240c98ca08e7b12cc1c28cb289673bdc65384b319420664657821b02fa064c6518063196e3294061803b0e7a300c1ba83d11dc23b743b18545197a32dc2598ca1194a030c0c98ca300c605f477b8ca700760664657821b033632ec39e8c0306ea39442e280ab015214fc2e0473d8e7a45d28e9c36d1ec51cf665b83d1096632840c98ca300c605f477b8ca7007632940618199195e086c7708edd033632ec05580a906d639442e2838b197211141a68edb0a7e4802259ccb707a23bdc653817d096632e465280c30e7a113465d819d032e32bc651900f043609ec0318ecf024a195632a8c02a3a3394c601473d996e32941e880c3000a300c2598cb90cab025c7cc44b3994a112465b837307a23bdc653803b02fa2f440618529024e12cc34786890e1a1cb439e86ab068e3b6c20291d1094a129c7ab81b70026165427382d91dc2083c32a44b3824e3bdc65391d30966494275cceb900ad49560cc8ca5024a328232dc2d10cb5494e91f8ef7194e00ec0be8ea500c6328c0c981950e3e32ba928c27b195d493e0fa924d856a0502259c17d033206540ce8ca1201e12cc65d52358332065465292351941491e04b8f869def3bdc65080a91da33b446564ef79dee300c923924b824a3292924c68f0e1a0d32923c0a903b2300c29f85530aae32f465983df194a02ec42d8cb0a48b48fc921cef71805490622291530a1a1d0c3844c9b993648fe65c919f8262329264dcca5015204946508cad1936329c768c29303ad326e0559219024a32846568625247e32cc05d817d006e0664657821f0326328c0318ee10d6a3b740cd8ed1233e110c64d836b0ec71d8c1a4519f9db60d3c027919e9937130c64d84c0a47f0e1422f836109861304197923d89ea10fa768c53f0a8a3b44659523b889a0d3291cc5c7196d48de0098ca9069e14fc81f52359d92328a919c53f1dc948c613a81d6a45f3964601522d87d60da208ec19902390a661ba80bf07a200f411191091946018c772853f0aa60d2465e8edd03ae0a64657821f03123b82915c3cf064a0e4a914cf0f196d1a9629f8cb7045232a40328223195608c465e8039041603141ea85c70d49489e15c8140a44b063401c827b209e3b8477386b5002a0752827c00f0022413a911c22f0e36329a886c0e322193ace1888eb2a443049490fc11519414876221844d2079486e2348cba9ca30f4c728521987aa32da90bc19d0b0646ea90acca71daf3b5c65652138aee07d2908c53f0ba21702907c03f019602ba906c18304221d3a905cca3056a0542904c065042e3b82903ccad0526329a8ffccad05263282805d1fb01860c9c01e83cf00ce00fc7388cab0cf647fc38b87271dc2060c0c2818102fe32bc65d8ca11946038480591d11e3232e2805c06b079e17142e38cbd1ed2402c902c577072d480e0cd8116a403170465e51ff9dba3cf422191ff030205fc6509109194547fe33d803d00ce0f3c061874f0e4639bc06183cf1972408c7b251fd8132026c2e0467b8416083c1098ca70cf632f28fdc36d196147e61888caca07b04746504763864632c2282c0bf00a907e638d8ca7018a1c4c39187631dba1d141ef803d06ea10240fc853f207e0764654822f207a32bc0c68ca103b60efe1498cac83f30dd41ef87691e5a0d340fc8cb50a0a0efc65d42538442094a8fbc28d195947d61928cb090a3019442851f384ea47c66549001a002328a799ccb70e3715141ef80c50b8e38046018e6f197232948e883730e4e3b741a4834d064e07e42228cb50e3632ea700c0c5043a077c1ba8e009d9b0f4465b4e63818a32da44fc20f0076398c33e81b90e8a32a42d48fff1cfe15dc1608e768eeb329406681831ed232ba3abc0030022227a38fcca10bbe3cca38dc17f09a2328a1dfc4d123cd07e600982130b8e03141e8803d0cfe3cac39686eb081207e42d5432ba07e32a20fcc4e3064e0c8c1958019002603141e8803d179e2f442c883bf0e361c7c3ab87750b0207e476682d10d9147be1838caea3db1d142d651eb8332046c22d8cb906e632da8f4ce2d23cf328c8f2c17f1949478e2a2832307be0d3a8f0c54f0be1389e8f08c8b06ea389a8f0c36d06e232628efc4a3093a24ba8eec0ff1d2d2b9659c8b0f05be2b928edc45d08a617c28ecca7323af294c16f8a5e9e3b23e478e89129dd3367c61e81291a793396094812f02623392477c0bb1dd1239647288eea3ab11b42f8511d89e64472696c4ff07851fde3fb8c70875f475469683af196d47561da83ab19693ade05f8eb722c1474e0c08449021d47461e8852906e610228e7c0d11d9d471e1ea91c6a39b0eac8b0857b23971c9438a8392a39309d43c55161875645828e3c0bf06fe102413e8052a027086480949658e0e208400b8346916722cc4b281af034e257a4b2ca0f034a2592459c8d711a606a445951c5904a02ba8e1c0e702a1470656b8b0505be2caa103c599040d46fe3158af8a03b0b5c16c89729feb104c8364e87881e12042164e359c7e3a1c71a4cfd8c863fd23d5c7ab19f9365e2cb901c878301cc1e04d539b2e04946a951b9813e02748dc4f6d80da01ac7b651bd9e4a)))) (q (q (q (ReplayFast.packedGroup 6 0x6247688ca70076018c07280e3010602449008cbb196e0f441e78cb3196a11a47c99172a4030f4c65b4ec99d9247de39e8cb6a3c715dc8be8ca89d9332f40708ca303123b44653803b00c6020c8e591ef01223b843a18edd1d92110c8fb8cb323c632c28fbc44301c2328c0c4846908be32ec9148cb89d9303846518063010606247688ca7007647bc33f87190cfa1d147578ec9197647dc2a28cb322e632d465b8c5f196147de16e8ed1194e038c0708083002a45b42bb917d1952333c13a811aa3df038c07083e107be0f6c65d8cb3196a39cc8b951cb802a4434304860b023545f616581f48abb15742f8469d872e0ad4909408f802a41b408d4083811e32f404185530106082c0ec408f8106082c0eb821f195e47dc041c20b194e085465481f3194e0854654821b195e45f416280250042007c83e8083043a32f40478cbb072a107c7ec846b01d50e562119216811f329c10a8ca9043a32f42c18cb50aee086c657917d058a328c15a8cb7011e033c77c869d0e32408c1ca517d994e086c65782151cfe32a2041cca7196e083c655821b195e087465e80830416033c00a83ed1976472c18182ff04ea09a4652830506221494887829d22fa32828e5c21d197a0f9c65a83eb19660c9c1f68cbb003e0854654821b195e023c067802500420ad483e82c519463be434e8719072e15dc73b4f819f023be28e4c19123d20a3c65751c78a420f4c3a388210a113086601852107a61cf465886b71042308432e51b5802a045a89fc037008a148423d83d30e7a0054770874f0cc21c8c35b8ef70bbe01bc19683e3182a110c1b4913f0236108c88b513f806e148439e8015182a111c807c11719413e861ea8cb5075e3bdc2bd832523953d760c28e508657063401c873d024a3d7432e86610e061a1c084800f002e3c3c65e913f19660f443b492090a7e0caa7aec73d0ec53c3e1ea821f1dc13c1601d8ca900ca19743a78efb995e060c6524d4583be351232ac525030a32cc1e8838b248232e214cccb119660c8c1e8803d00de0dac39e801507ca3bec65e8ca5053200fc065920f1e763b4c1128ca7195232bc2a28183236a482214cc06f1df632f46528cb319620dac601838d053214fc32a429986460f4401e873d10b60d24092870d195a328422d829918464424653828f19460874657806323153bee1f28cb319620054113920f071a32942e8801507ca089c9078c0307a21cf477d853f10b60494650804108b63c64611802501ca445a77dc02d06460f4401e873d0f8a3d7c6548caf00ca060c10b8ee10cee198435b812519423b9478c8ca7019e32123bac7470e1a32c400a877519660f448a88efb1942110c2228cbb022e3b266118cad052b09a407282948eeb0dac294877519760f4c0c287990b8e32f42a88ec922e51dd6658852907121dd46018cbd005a04c42e391c68eeb0dac294873d008a08d41c48c03019a32c409886b70cc6199c356872d1dee01bc3ba8f6923de06da77bc73d196a0ebc1e784049d93110c2844ebb84663a8e00a87e4993702ec098805284330864410c185194908661ef821900ca208464d86558a8a195264dc06504320f7c410803d0e7a19f4757867f0e1a0dd400a923b069a32842218ee5194e472408d4821807a1cf433e8eaf0cfe1c341ba80150a7e1da491d834d00323284221811b04ea075490347b58af616ba32acee5194d12ce4108346811302247158cab194a03041968cb5196232dc1d783cf1cde32e4294837908c7101439281c78e2a317a044d0fb0112155c653408987d20d842348ca108c6110c87d853f007e005465b80890e7a154471e8cbd043a1ed49128ca3195e01ac161805b222e3a8a044ccb707aa315465e4015a486005465b837b1961005665b873d1dee329c00a83d31976066c0ce8197194232bc6518ca504f6022460181251d9205f673386630ec5022665b8015079e32d41e98cbb096632cc0448cb9070e4662044cef7194e32dc00a83d319760674657819b194209ec6528197201e12cc65983cf196a0cb41ea8cbd0e7a14a40938fa11e0a1a3c75d872d0b8a102c1d490390b62146c9164015996e05f46528c9b180600546578199032a0674650900f197602240e38cb9088e042c34787471e1d071e64d8654811312cc6598097024e3e1c65c4015996e1cf40e38c9b1806022465284b319663bdc653803b02fa025c10d80910d5a0054650819b1976149472885c51d7606dc7c392449d77025c0548305060e096465540159dee329c01d8cb70e7a02240be821b1dc21ad42598cb304f6075400a92471d9e34ae0938cb8811332dc39e84b319663bdc65380ab00ce018c0448cb519460cb40c98195032e32846578cbb244a110c2238361070e32e264dcca5196e1cf477b8ca71936018c001800f1946064c0ca8ca1195e04946958fa09937329465b873d096632cc77b8ca7193632f42a88cb11d76086c10a820f195e32a4655819d24aa0ec465d86b7075e14947ae51758e5a101275dc4b31966326c65e8551196232dc39e81c71dee329c01d817d1dc219d433081df0d6e32ac656923f0ba20e1475d4c9b996e1cf477b8ca7007605f464d821d1d733b8433087638d6e32c239ec0c31949071e2598cb3038e300c1c49174838f14fc2598cb3196e3bdc653803b02fa02ac0e3873d06c63f9c1908cb51962) (ReplayFast.packedGroup 6 0x32ac04281108d3b156c347872d06d60e1c6528cb7196232e42948ef70eea1a6e7158caa8bd3023c1c285df0ec632da02ac5e900a91a2e0ef8d450bd3001c0e7455b811e32842ad85c383023292086c08f1942033c22184570bbe04322adc08f1942033c08483a7874e300c2a3c3850bbd0e9e1c38d2b194904460478ca10072020c0678025074e088c1128221194e32bc654818d00ca04448fb8ee088971a2c66743a7811e328404180cf004a007c0108015015e483c0588c03194a04940c081091d9e399c03180030cc6328c02980e701d2112a15bd219197a156c0ec41ed844648c2088c6890d6a04447908cce81c309d40ed408f804a038c072808f197a472c8ea81ed011e32f41188ca7074e08b46548099044e32ac1f08ea704ea005408d81ed011e32f41188ca7045a32a40418227195600ec0708ca3046632bc15c8e6301c60adc03180e5019e050434d809107ba32ec23585f087c3077c91743a783da023c65e80e1194608cc657822d19520ae415b80cf053a1aca047c2b703da0384651806301ca038c041808f1956088c1d3854707c2398465943e1994e00ec1ef83e08a8f07b40478cab0446329c01d82b701c2328c0318083074e47bc1f0d1f70ced0e9e0708ca303da023c6558225195e088465482b9056e033c14ec6970281023e14e8ca7195a038c0728293011e076a14ec1ed01320a740ef8f3318061e04659429d9cc607b414e8cbb07c20e9c2a38c028b5f0e241b145479e6632cc04c8780874f0adc01d80e11946018c0418ee11dba19f47578015074e32cc2a285e903a6006413a834f0886046a1d3c2b701c2328c031808303da02b407280e3004a0e9c225c36b1c790e9e79482bb805a32c214ed2190076398c15b81ed01c2328c03180e501c6020c012867d0db23abc14e8caf194a48e43cb429d815a08ac65481b90bd20a7465942b781c2479a14ec4691cc20da20f6cca5053a32f490c80e1194605fc0f6829d197a112c010801f002a0adc05780b11da2329c01d80630106033c048867d0d361d1442885af195215dc92741ed83da32cc15d8cb5056e0384651806301c6020c012853f22e60d8c22f8e7306d60e2465c8cbb196232dc89f8c0283db0aec65a829d197a112c010801f002a0adc05780b103da32bc7688ca700760384651806301ca020c012854507be32940bf867d0a8e1d141d385798aee16ba2a1c7430a1d0aee14e8cbd07b6008400f8015056e02bc05881ed195e3b44653803b01c2328c03180e30106033c15d8cb30a86044c739830319760ad40c58ec51df1150e15d8cb3053a32f41ed838f0896008400f8015056e02bc05881ed195e3b4465380e11946039404180cf004a0da429f8543237632ea15dc29d197a3b4465385450af10a7607280e30be20adc34e85c10b8a005407080e303da32bc2e1844b0042007c05780b11946020c067829d05760c0c18082b5060a3a0c655824d0daa1a5c77c8cbb08d60e5234ec01501c2038c07281ed195e170c34e8cb50a7e3e4c2bc8cb28d3b160c15d85f08b870adc0f68caf01ca038c8f091048af3112c010801f002a0adc05780b103da32bc7688ca701c2328c04180cf07ae150c65d91e50a8f018c0e9917104ea47aa2a1c03b00c6062c0e9809104ea1a6c7c0444b8042007c00a82b7015e07b46578ed1194e03940718025089632cc71e83891806077c2a1444b8042007c00a82b7015e07b46578ed1194e112c65e8f330a8732ac656828f06224392225ced1194e0adc07280e323c2112c65485c10b8617442c18cab196e32d40ef8c0320163292225c0e101c607b465781e7002a315c1478cac85770a7462b42b783da32bc7688ca700760384651806301c6020c0678bcf17a20f348fb869d195215e46598795197a0fb41f38cb7197632d40c591fb064e0244770867f0d363b7438c8ef9027a3b2479e839707220adc15d85430a8e112a3cacf33195632b41678f768af33b4465391f70d3a32a41e6803b01c2328c031808307d20f8c1f58cbb196a32f40c5867f0e3247d43ca444b889615e4724469d83da32bc34e8cad051e47a234ec3cd013607b46578ed1194e00ec0708ca300c6020c048867d0cfe1a6c3a287190d3a32f48be83e3196615147998cab03e615dc2d485c523f20962764c3cd01360d243b48ec8a2fb0384651806301060f347688ca70076024434d867f0e321a7465e8ee11dba026c0678cb50b0a07d415a8ef919760fa46598cb70a8a0c9c79683491d93300c1b5805a8d3b0f3406783eb07da0f9c6598cbb196a3be4193869c83db3b44653803b01c2328c03180e30106033c16e81891d9247dc903869b03da0f341f583ed07ce19fc6598cbb196a1c6477c83270572478c1cb41ed9d92039407191e1240e1a6c76491f701c2328c0c482dd1da2329c07280e3019e00949149205196a07b48be9227195148160128ec9246a484c65991f701c2328c031808303123b44653803b01c60394914867f0e320c9c90285c2a46b3b248fb80e11946018c04181891da2329c01d802501c60394914867f0e32481c34d82dd019e32ec91a8cb51df20ae4654917d0aee17c41cb8327196611b49165235994607b41d3c3a709e2135a0f6c03b0aee160c0f68ca8a45348a465d83dd23ab32cc8ea922ca453484c90bcecd1965484e234922ca40f3b248fb80e11946)) (q (ReplayFast.packedGroup 6 0x9ec2258f38821b03ac65582270376043465241bb81c2328c0328067195206ec65a410d81d632ac8fb808f1942063c0428cb3089a020c06787071dce45ec13a827b1d7632ba075c08f1942063c0428cb3089a020c0678e6301d6300c65281f5197a0434383844f824e0ae67378cb8821b01940338ca9196a04348ab41f5810a3ccc659410d81c2328c0428cb3011e328406782b5058a32bc13d8f390dca3d2a075ce63011e32840c78085196611340708ca30106077c0758545197a04340328067195232d411681bb8b06053c0fa410d811e3284041818f010a32cc22680cf24961c1a075cfad12120d3a070c08519663b340dd8caf01d632ac08680151cc6023c650818700c600e404180cf0cee1a5c0708275249a0c0a070c06301c2329c0478ca1030e03ac6558e63057214fc0428cb30106033c77381d30892077c65c83959cde300a0ddc0eb19560384653808f194209ec0dd40eb81d632f40708ca7011e32840c38063010a32cc04180cf0042005411391f7072a483c6018ca5196e04941e88cad1a623b3c65d827504f63acc657439581d632f40478ca1030e018c0428cb30072020c1e683e707da19fc65a8cbb196e1c341ca42b981d632f40478ca1030e018c0428cb30072020c6558e63089e19fc38682b907ce0fb465a8cbb196e0e56193844d23f60d1a15cc08f1942005409d8f6f01d632f4655810d057209d40708ca704f632bc1ca8cbb1cc6061c04180630072113c33b8697019e00547c043958042007c05780251a0e0c0c83e8fd9072a0b3a227c08f1942038465382b904f632bc13a8cab021a03ac65e813b010a32cc012801f004200541e683d7015e32d46838583060641f462b42b9810a32cc7668cab037632bc73180eb197a023c650818700c602146598083019e007c0108ee7089a112465d8cb91ed207b673780cc8377043473180eb197a023c650818700c602146598039010606ec33b82b903da1c5465482b503ea15dc2c18cb5064e0e5a0ddc085242d043673180eb197a0384653808f194202146598233045a32bc654827b1d9a0ae2075c0e1194e021465981bb01d60384653808f19420894657827b23ee0432075d1f7010a32cc0708ca701d606ee7998caa81d7023c65080e1194e0434656827b195e03ac751410d810a32cc1ef808f1942061c0418063007219fc386867d1d5e03846538545019e3b3c0e981d51e660064655834906d6013c8e840eb810a32cc1ef80e1194e1514047813b1942061c03180390106033c5e78bd104ea09a4075840d23ee19f433f8ecf1dce074c757870d089e3ccc0ea801903760d2435e90ca81c304340708e631dca32aa070c13b021a14e42bc8229045e088c6548caf1956038415c4579821a076229cc0851966023c1ef8cbd04620774134842301d5043676b91f70a7e32bc2a9810d010a32cc65e83df011e04ec7b78ca1030e018c01c8083019e009400f80210cfe3b9c3868443089a112465d8cb90a7232ac77a8875196e09a488b82a3180638e43128f2d0982157614c8cb48a73023c650853f195e154c65e810d0072021465983df030e020c031867d0e8a0ae465481ed056a15e47ac41ed811e3284031803903d90ae60478ca100c600e415c81ed8dd23292086c085196632f41ef808f1942061c03180390106033c13a81ed1956398c8bc867719521a5c9134085811e32842e1808f194202143468ca7195a09ec65785e918061574086853f04ea020c00a869d0a7219d63f28caa8a73023c65085e918061574086853f0106033c0128e6303be1acc1f58ca5024a14e4733810b08860d841b587570ce91ace0418e630aba043429f85e91806077c4288ca9011e3284042827b195e09d465e86d5113e1acc031830520011b5691c8cbc8d67398c44f824d0022211c36b469d844a08ac6558ca91cc6077c428468d8aae04322f4c38900b916be65b83d3197515760868cb70ab70f542a88cbc821b32dc0478ca10b8604322a3c5c50b8e3d7c65e43a7805a3adc1abc4d119690436012810d06d20d5c65d8457011e0e9c60185df0e7a110c65080cf02fa042a1d3c025021a16ba1abc73d004a04341b1808f1942063c1e983570712300a1abc025021a0d8c1b583690886023c6508083019e0d5c08587071cce000c6874357804a04341b1808f0a8d04360478ca10106033c04d83cd07d20f8c65d8cb5196e063c033873d06ae1c1c08683a719410d5e65b873d011e328401c83cd07d232ec0c7808307c632d4033874f0cba02140128443020a111c1b28cb9070e044665886b7180502160478ca10106033c0128085079a0fa41f18cbb196a32dc0c780670e7a3b9c2218447197204441c28364822302141f48cbb011e32841e6818f196e1cf4067808307c632d40338ecf01360d5c086c05b0113492c6014085996e009404283630a7e0d840478ca101061cf42ad8cbb08ae32e40448c030aba04342ef837f19561a3473381111d5e198c6538053000e0752044c089024e32922aec025010a0d842ad8cbb08ae023c0868e670bbe198c15b455b8e7a009404283630a7e0d8420f8443011e328404180cf031e0f4c7738063209e328c65380e70ab90216047855b1cce198c34e8c03010a329c0888cab196e151c15bce630ec504460888223056d021634e8c030ab6399c331868d1d5e0dac041868b0bd2) (ReplayFast.packedGroup 6 0x175431d810f1806094c6548219098e32ea124c24919650a668fc8cae849307540568f7504ae32f465b85c520320a641248ca68533043c6018375079a08746568311194a32bc0c18e3b196a0f9465d879923da1caa124c5611dc9075665b81d504a6075478b8cbd2466329c2a28cb30a7e09247f38cb5021e300c6548cb1051715ec1ed802d06f60ebc6b9424986d648cc65381d51e2e32f410e8015008a0e1465b8cb105163b4c1248ca9197601940fa4249802a01147698ca9021e300c0168cb70e7a32e49198ca70a7e0f54124806f22e602bc23482250bbe3c140294249853232da0ead233194e14fc00a82490b8a17441278cbd196e08742a28cb3008a07541b58385197232c41458ed3015e32a403782999f4214a4652428b87d20f8c65d8cb500ce07d20eac73d002a4864182810f180600dc0ea8fe707d232d465d806723f232bc0c880910cfe1b9c37582e90b56404c15a8577223632a2124d233194e14fc0878c031eea095c65e80ad041608941108545195232cc658802d04920d8c7f3858b064232d465b83db021e300c39e837b1a4a4732124c10f18060dac1c28cb719721cf41ea8f05193632920faccb1070a32e41b5810f1806208489f41ed9e9228fa0eac045015e008c1b141c3a43632820ddc2131dc1043e0e18ca50376328465b873d03aa32ac33d82b907a2060409383730892043c0098964821f049c1b9810e83ab394c6588cb7194a0e2465986552016157465d41bb996e075c65281bb030a05fc65d8ca308d232cc80583568377075c0dd8cab03aa07b465d84690532394a0eacca5196a402c0ea8cb283db06ec6558e2b037632ac65880cb194a195402d41d7803246d20eac69b037706ec0e1c5e9196506ee65883d10cf6329439e801906da0c8c0e18f19197614940dd41c386460db465283d10cf61cf465c8529037732b401e8ca50032005408b81151d5a110c13a8caf068e0c1c3848edd0d5a1b9c77081b51e96018c0a9920a821f060422484b280ab32cc653820f007a1cf41e6809b0032005438d8cbd07ce0fb465a8cbb00ce0c9c8fd88210cfa1d3c7708eaf0cba3b741a3921d088a09d465c80551f32300a083c10703760fa465581c306d2110c2348ca10bbe0adc32e8687021d074e39e822f045208c46578ca9197a06340328f0e821f076c0ec8275045e043c0c68cae838706ec65c837f0e7a0c841968cb1196a0f3c81f90ff195232f42e391cc83770e14802410d824a47fa083c0e91af103ae7bc8cba81d3329465b80e7995a09d4149828d19420cac65740e183be083c7318019002a198435a80570d16177c13a8114811f077c1078e63006e14fc3ab855b0e9d0216658802d06fe077c2a38eb7196a199c33286d90cba1a1c1bf847b03be083c731801522e6110c65891c7197611a46508083195e151c1268305010a023c7b89032811f061c1d38ca2810b00b432e8ec70cbe0dfc0ef820f1cc600dc5e78bd1045608cc6548cbd00ca3a9c1ea874f0492041c64240839942063438f401b822e045422a8461051500660428cb31d9a32dc652801b01c232f40dd91f700320214659808f1942020c0678181000a1c1c2278c0281c347dc00c80851966023c65080e1195632dc652800503ad03860428cb301d23ccc653401b803203a465380851966023c650808323ee006c65e8545244a32bc1128cab244632da00dc01901d2329c0478ca10106033c119822d195e32a40c6827b1e8d00668fb808f1942170c0748ca7010a32cc00d8caf003208941198cab1e6632f200cc10d011e32840748ca7003232b40828275003632bc0428cb3089232e401c8083002a3b8433080e701c219d40ef839481c303a465380e11946020c4288fff1951039e0e4834100ae0e5200cc01b195e0214659808f1942112465c80e71976007c01080eb03ea32f40dd83ed1ed2006490881ec80370214659808f1942112465c80e9194e00e404180cf04f603ac0fa8cbd03763b8433b8ecf0cc21ad400c83410686006c02a8394803703a4653808f194200e406781c3003601241ca4019811e328404180cf1d9e00e477086b51dba03a465380851966074c0ea80190692013c1ca41f581d2329c0428cb3011e328401c80830a8a04347708edd0d6a3ccc0ea8cab00320d2465b837503af39c4601410d81ce32ec070810d194503ae0738cbb01c2328c075810d80ce0d5a075c0eb195602640748ca7011e328401c80831dc21ad40fa8cbd045a32a41f08ea681d703a465380851966023c65080390106089c1108cbd195215140328eab199d03a60738cbb01d208a46548231197a019404182231956398c0478ca1007208bc657818d0cfe1c640708ca3010a32cc2688791196903a60708ca301d2009400f802103ae445c0ec40e781d6329c086822f246203ac653810d045e023c650818f010a32cc22680e1194603a40738083019e3ce4347870d23ee3b9c009834f0a7e077414d85f0821b32bc0428cb3019e023c650810d1e721a3c386868901d6329c0c7844d0072020c8fb8ee7241248da086c0eb194e09d40478ca1031e076c35281d681d7023c650810d04f603ac657410d810a32cc0868cbd0a8a023c650818f089a020c06791f7209e3b9a075c0eb19560214659810d197a1514225801504ea1f94656444b810a32cc0478ca1019e08841128ca9195e))) (q (q (ReplayFast.packedGroup 6 0x43c6018037003232dc042ceb900ab002465b8015194202c40878c03001e05f40844019802a32840878088802b0024058810f180600dc00c801503ae110c65b8ca5011e1c0c0dc8055244204c40868cad1972329c147845f195e32cc0c1821b06ea35ba02ac0eb194e03a40dc808f0012015465280b1021e300c01b8cad051e32bc0c1821b0e9e01946549029010a0c1408341b9996e075c1e883d3243632ca042c10f180632b40048055194a32dc0588cb104aa1adc2e285d10cce32f43969219010a331c65c418b8a4a1432083c0eb194e03a413a808f0dc6329415a82eb195e060c17340eb877e03a607480e1194d03a665b81d701d232cc22f8cb908d232ec221810f184103a60478703001201546528cb703ae110c058810f180600641ba83d11db63cf41a68cbd196a14fc1d88ca9042a19e40c280ea81c33bd402a408f8cba00246528cb70162043c6018cad010a32e40988762810b006400a801a80ab043c008c0cd00130024659801100aa0fa44108cba80ab004402a80838b86328202ac1d7021e300c0ea80e9194e077c65b8015001232cc0228055195e404465480830a7e2124763865d011d020e02a8caf002232dc0048cb3021e300c0ea80e9194e077c73180831942063c65d84571972177c1bf808500ad020e2218cb7001232cc0878c0308be11a465c8cbb233e308202ac011001232cc0c681910385004665b8055001232cc02281d501d2329c107810f1806077c7318019002a03846548cb1005a0dec0418f290cba019c0088ec7196a073c1f1827520220a62070ccb700aa07540748ca7041e043c60181df1cc600dc0328ee10cc2023e6588083805a0dec2824055996e480465d81d501d2329c1078e63021e300c0ef8055011e020c6578009196601141ea83cf197a32d40378f68811f16bc0048cb308ae32c465b810f180600b40468009196607540748ca703be0f3c1bd8505196a1974047917280ab00246598019002a045c23485ae801332dc19f81d501d2329c107810f1806077c73180151c0201541ba83d1197a0024654806d045a02bc0208ca10b861e7c01b874f1dc23ca479f865d0d6a001c02b8105039d00260748ca7021e300c0ea81df041e0f4473183750c9614fc7008cbd067e015400c8009195e08cc08385c319423dec035806f194632d40c5832719763c6488280e10aee1c5c1cb410781d2329c0dc806507a2043c601837503aa083c0ef8e63006e006400a874f1dc23cfc32e86b50886015c0e78105201d00260748ca7037201941e8810f18060dd40ea820f03be398c01b8019002a00247708f3f0d6a110c17481ce80130f440878c0306ea07540748ca7041e077c00c8015031a328408381cf0d763b1c32e8d450012045c2218f8e820f063419540e983aa043c6018219041608c465e8cb707aa171c0838cb303f203a429f85ac81d3043c0748c02820f041c65b8219045232a41188cbd021e300c2ab8cb11fce0a2c65a41078432082c1148ca9196e019408381d31965041e0878c030aae07d40838cba83a732c40878c03195a086465b833f06460e340e980e981d2076a0e9c10f180600dc00c80150a7e1da400d8edd03a6328210cccb703aa043c6018d1b19660f440ec853f0aa632f410985c703f216b20eaccab0432075465385571dc9075665b8cab0432011400a822303aa0f541e78cbd196a089c03780ae83ab0924111822119520854032810f180632b465b873d1956086402281d5006e005477086b5199e09d41298cbd044e3c5c05781790622420a129ccab03aa08846548215196e1cf40878c03006e09240328ee10d6a333c13a82230432011400c801504a632d403780af044a0a66657827b243d094e65581d5044232a410a8cb70e7a043c60180370492019433f86eb0f6909266568cab1df608941574223844232a410a810f180632b465b873d195608640ea8037015a0f341f483e307d632ec65a8cbd044647240c78ca0844715ec032867f0dd616a42e282568443043c6018cad196e1cf46558219008a00dc00a8ed30442094c1f483e307d617141888cb1197632d465e8ca5195e0dec033821d0306394210cc249196607540878c03002a32dc39e837507a2086465a8f2d1dba1c9c1118ca900da3b4c79d8ca705320ae42e29023080d0a660208ca1021e300c2e18e3b04360a62111ccb303aa043c6018cb7043232d4796870b1d5e088c14d8ca7042a333c15b8e3b065709d48f48ca0853732cc0ea810f180632dc10c8cb51e5a1c1438a86c50f2232f2111c1e7043232d4659810f180632dc1ba8249002a0a6c653822303b21b1479d858d04b215a442e8cbc853707540878c03042a38ec80b8efa843332cc65b83d1021e300c1ba873d0492075401b8019002a01bc79d8ca704320a6c15c8ca904b23c5c1128cbd195e3bec9048edd0d6a0d343c5844305d309d413d903c857300544118ed28537092400a806f1e76329c65981d5053632f411380af0082328415b8f5519510ade1e8810f18061cf401b8cad062232bc77d827b24121ad4667429b87a2043c60183750e7a075401b8019002a08746568311194a32bc0c1822119523c149048edd0d6a0d243c5800904ea488402942218442095a10cc249002a01bc79d8ca71966075465682191d060c440208caf194209ec2b082ab106108662e88cbd196e) (ReplayFast.packedGroup 6 0x226481780a50ae6025412c884d0146010c0208301114e20e44018243108117262c7859d0b9121260218041056609845ab48478be20b1c0f848318bf617f4415482389ca41ba410c2d305aa25ca3fec5850b1608b611681f08feb02b418147e589fa11023e0c4e901e23a1a3dad24902151e7e55a8797847a2cf23cac3df06991a362fd868c80ef0f3c1d684051e0601da3c8ce39087d1e2e12089ea8eeb0c8c01e83df1dbd1d8e3a791a08eaf07e42f84745818a171c736455d8aba363a39ec3d50b8e1022398c6bb072d15fe2fc857e8e57138c835418d8c562c520c3c72b030e06040c68d768e571cac0bf81891a7d1cae69b8d328a6f13b429b471f9c063aa415043e787ce452238dc0631ddd0b0e0ca82c323851ad635a899a8e3313ac27389ae8e1b105421180fe8e172e9c24a8bc08e03440489946eb8152025c0cc8f851d7d1ba6032820d1dc11b9e221907f16be122449046e58452157a371c2df1d1e450a36bc49f20e11b56672812d0d7b049c60546bb8b6e161235ac6b513551ae65e68a4504862cfa35bc9c909ca2e6235ac2df131d1ace5d284e1177d1aa60d781a51329085e10d82171b6915ee2bd8b33139e06944a146a581ea405234ec8bd0d3726740d789b0823b038c08e468f99ce136a346c5fd15b516b60bf85ac8d17165c84d4223805a088a342c3dd247519fe1cd91b08403164c100467d87aa3d3233dc3d70f8119e61d5922a8ceb0f448e940b381664602332c12322a9195e22291528cab12ac7ed401d80460072327c4ef1f8509a6134910e877b13941de464b8b3242ba2f4c2d71f65177e01c88928bab165c85645d3826239922e1c1231a5116ee2788cbe8917122c5c545af89c63f121f5c5850b160fac6d345ad816a46da2d4c18723090f661ec83ab0a4a317c86c879a86ef08b41b9c58303e50dbe2f58d4081cf039c713837706e60dbc64440e781ce16a41be8379192116a6711837f190d039e0738e248b1b193c705457b8af6069c0d789a48af740c4486457989423e8c74d455b85be156a2b4c10502d515762e38da281231a1404841cf8b2a073a2adc25f1ae1154e2fa87308a8f191c7424539a0361852087c5f5021d148e0788fd08a370b6c2cb864c8a1b123c87044c785b244f2259c2d90c99115627480f10cae3a1a227c64309ee14da073c0e71c51112e2cb908a8893378466e81fb1bdd0f865e38bcd0b3a2f2a1edcd5318dd0f266d18d5f024a31ea1e1c51b22390efe16d807309d6391410443b18b3246a21d7c56f06610e9e5c8849b127d0e5e2c58585045a17021cacb4d12722d3c497848d17110da625485110a6908be23a80d908dd07768bc81dd045e0b221abc2a30ede0a92112c22504ae025c7fd434f9b0635240928c50868745e47dc82cf045e0654180433f85f6379a195c031066e1c0403a42e9807200dc09b42e7890e301a15dcb6f16c2121c5ae42b988b64422157c233033a13cc0bb83ed055e1474267814b15720c0a15bc40f0bf63f42157c4f31f5e08cc0ce84f302ee052c17f429b83ea3d7a002c3d100090a660c081b28517174c31d4253825a3cc2042c087010a0f22126c64121b509262a99166848f091c4b882d112dd091e16b82d31321041e08387f50f9908c66918d1f19e2306c6868c371a2d08a67c88360844f0b7c591422386fa148c7768c9a844304b47ab86a91e61037e06f8f1284330b5c1048241047a290a0fcc4230842009a0fac6430c75075e88385f083ab07c40fb822d0b75074e249906e83a318ac16a906e839f0fec2e441c38c86390a0ddcc5d0a4a31620dcc2df034a2e4a0bec1a519a905ae30c81330d221e12088c2610bad043e27480f10e6104365598aa307f62a22083c883020e126c2508b8882132504498410791062ea44418495171d03ae89c80eb19d204bc61240eb8252048c60940e981520762073ce2706f6324a070d0571dd1023e2cd858681130a441898300810f0e7c2c5408580f6026473e81f2810746bc27484e5172d015631c83c280a303040dd40198c7205ea00ac0c31ef9004627883ca801316e42e083e70b15001e0038009194e083c10e821b195632f46578cad0622174412a4009994a001c0878c031dae32bc1088cab196e039c77a4007821e00440038ecd1966002404d9219197a15442e88476800f006490a80151942043c601924b00aa005465080090162043c6018037179e2f440428cab010e0c14003865d0cc6199435686d9194a091c126818111de06dc2cb874f09ca0b6c031816a800f015400480b1021e300c02880830006001a043c0550032005465080870b86001a041c0150105001e0428cab00aa005465080090162026c0878c03006e1d3c7708ea5114a197435a80070886015c0e8836b068214fc1b38cb2810f005465080090162043c601806500c6021c6548ca30ffa1ae2042c0550032005465080090162043c6018ca503021ae4656827506220214032806323e1021600a8ca1001232940c080b1021e300c01b82bb1d49015600c801519420024058810f180600dc0ef8cab195a0c4465b8ca5024a060402a874f0cba021202ac015194232940c0810f18060494032806323e60152042c0090162043c0884019802a328400480b1021e300c01b8caf031a32dc65281250032329c13d80848033038413a8015194232bc0c680090162)) (q (ReplayFast.packedGroup 6 0x3244616819f09ca39ea0cfc18507ba067a194c041007e047c61643138faa069c3d641c5807e311a085c01f01fe01140218041007e042c6258c43183e30e41e98c3501a2067c0e287d501e2209a0e2c043007e30e40208c1f01ae09ec1898c3e833f1eb40e487b4821701140218041007e14940618cf3192a30c462e879d0f5a0f440c080d1038a1c1a01ac285034606ec0228041050e06b400f80ff038209cc23d8443026622541b5802b006a02fc08585250256149c3e687a70f761eb4029819f1c7e19743be87030d0e1b7c7d483291ad1042e0d181bb035a007c07f81c104e60a1401a844300860d2c0858d8a8697068c0dd8041035a035c00f80ff038209cc14281df069604847c48d3a86971594442410b808a010c0208d391b0a063c06881210216399c7a24035806a0d2c06b81df1f12364a1a5c0431b0d00d6015828708f6110c099889506d602ec09587cd0f4e1eb402984e5033e17f432e86611cf61a1c7d487390f5a1e740228041006a071477083dd1acd0a160d181bb008206b400f80ff038209cc0998895008600fc1a5836f050a077c304888519e611442928cee88a3035c7c48d0286df346467f85251a290d2e6078c1d0a4a3062142c045008211e20e0c045008230320ddc501034604cc44a87eb115a15e43e841ad81ae010c02082ab06de2ae20d1c53b107206ec0998451097e110c3e88041008600fc1a781c1039207146ab8153026622541b580350fee3564191834b07a21c1476e866b1db20a140d681a30f490a1641a8041007e34f461e8ccb009601240b785df1ae906ee099853b08a212fc221847b112a0dac022804300821f4435088ad107221f471f85fd09c21df43c1877b0f0a1b7c3aa86db0e9a17942cd852b206e226c0e482850a9a06ec69c8d8b0a5e040c19485430e1106ee021803f0e7204940dd4739808601046a785251a95179671f877b0db61e0c3aa86c10efa13842fe8045008217940e4889b0c1211e620d84788bcb1b7c0228041050a17fc44d860908f2103439c842c850b010c01f85e30bca10b4142811f024230e239cc0430082078c090812b1a711a8609988950a761f4428088ad0d4220e2189c3130c751a862fe887d1cf2035c020803f1f9a3e244538271182208fc40d43298cea1e84194842a8b7f35fc3e84451808200fc22887d10266225429b84a1092a21ea29dc13301ae010401f915b05563e2c30685bf08a303843e841338ade035c09982ab014a025412b8450826704cc41c445181ae10be323831e82671f442178501026611ec25784b5115a17f471f877b0e72222c228887c826704cc29d882b115914ee29d80d6826704cc29bc041007e1b52298cc2f04f6320a217c0d70c8e14da099c0a5012a010c020803f0d4212bc3e88531026610bc444453181ae191c298863a826711ec71f84b5095e0dac05280950086010401f8133085f04146a48c2503be095c6a841338f0a1a443be86df008221cc4068133085e355a099c1031aba0614099480d808200fc0768d04885f147c020803f1b420f7421746a1a0a21f42241c4831059048e020801f020a03c407f8cf081af035c0918625115a200c42680d702461894350884905ba11ec30c87870dee42242b2880c8fcb13b40fa46a589de3f82350c7e501ae200c091862508f61f4407a884d0ade217c30c87870dee203478481a50d4a437435047e59136200c06b81230c4a029404a825908f61f444268041007e229c1218271182220c418686ef0de21bcc365872f05fa3a6440c87650d16079c2cd85870fc920c6426880301ae048c31288a704860104052809504b21f4401f827118220acc13080a700860b7415485c10fca161c0f38831103206f486787649063200c09185f7109a090c23d8d6d05ae206a3f2c84d1006090c06b81230c4a22b414d88a082471f4406b8041007e048c36ac2711afd048e3e880d7008200fc13886d502451f862ce868a8f430f441a345bf81fa12fa217c5090e823b747b18347082210ba2b9c7c10fa90f6e0d087748247010401f8ce5183e048c60743c981fa1f9214dc5f90b1e167429c40d78fa21f8443e803f0082035c6d0801f0fc220d407f80e11aae010c1a78573109a029405185bf07b60c041b791411572226c25f854509f20a6c1e445bf8086010416e829f05ba20e416f883f04c6435206bc84d10a2007c3f0883501fe010401f80e10ae6140406b84bf09f23e9c66187a1180a0f6c2df883905be3f5441f45bf808200fc070847b1062184c3be86df106a03b405380a5081a10b4273885d0b7e39f4437485d8bd6355c0208043007e0d3c022855f18660f223d0c501003e1f8441a80ff0082010c1b78fd521d9035e28080d7008a010c020836f1fb9035e01f884d205e010407084af112a06bc61e84e108f6214441a80ed1f9614bc05f8d3d031e110c6ab83dd00860d3c05280a306020f6c10d827b0f421864773877d0dbe035a428c573115920ae24d887c8fc340bc2b9884d014e028c020803f01c220d46ab84ab096a03f444a81af1a7a1f84444844d0a3a36823f0c041112a06bc69e803f01c211ec6ab8043069e029c428882b053e3e2c16e85f70c263e5c3c38da10dee113418582d90fc120ae41886130f0a1d3441587d5089a3a6a428c10504f61f8416c8ed4907b03f441e918e8fef010401f87f68ae7) (ReplayFast.packedGroup 6 0x1baa383c097217d1c0620a85f088ab0a7422a42f585ea0bdc05746e5a2123402350c261051e3c6c08b46178a3a065c26d41f584ce07d416545e585b2091a0b3c2d9034a059a1d3c3a70902123c49b45df8a222f921dfc599077d175e07d80268b9f067c42145c181b20a922dfc2d9231115ce06d80fe837706ec2b989ae8383070438c8b408a47126c29145ab89da3eba2b9c1bb09ca2d3a2b5c6491c95089e2b58abb0ad6089c577456b95f20b7c56441c5838a16122b4cf911c79156627287c28a9b07a458e4543834a06f2271c4e309d613945a144e39362138c4d6453b81fa3f4a29bc1e90cb5042e0858aef05ae295a154c03f055114ae2f786e4803f007c3c84489803e1d5a243c01f0bad11e600f870087d7007c1f540df803e037a0ebc01f03ad115600f911688a3007c8d643df803e47120a3c01f028d0dbe00f91148223007c088434b803e3daa19bc01f220d0ca600f91008627007c83e4301803e4212173c01f20210b1e00f8e82858b007c72740af803e02ba013c01f004d0a7600f8e38850f090c0fcc2d9034a0c3a0fad109054507be80e899d05b629820e2ce5d0abd070627484e7135906ee27484e1136106b6147916483470f4c202410f8936043a0c4c5fd0f85042e16982d114c1041e00f8629237e219c5b481070346042c0c4814f038216142e787b28313007c8df81070c522da443381a3021613bc20a84db074a41f4167801f0c522da48df8867020e068c08584ef082a136c1d183a520fa17c47358a81169617143158583035a051c01389bb0102033c0398bd317c22f6c5ee83df043e16ac0c4829d0ec1068e3c785cf1d19042e0d184f3137613b45aa81070c5e15b45b78491021602520d1c1bb0842108c0d141bba37e18a45b48b4b038a053c0dd91bf029626ec09d81071f9a2c8c5aa862f09aa1404540863d03ea2d8424881a90bd21d243e341c5a37e041c7e68b230bb215b450c8b6f0c2a1e1c37b8a81215642220d6cc97033a13bc20a84db07463f340f782c1035a331418041ad83ea3e5a085c0f11245041e00f91bf0c522da4085810710ce06b40e283a509a242120e2c01f082a13bc2c5858509b607bc8ce83ed029e009c2e08559066506b608384ef0389041e085862916d246fc083839f050e0212083c10716c22db40fc8b6116960fec24881ac850f453c87341078c522da473e84ed020e3f8c5b7410790ce067c143851116ba2d542408b4b0c522da427691bf1f5e2c8c289810b058a26ec5408073020e2db4120862916d246fc31686310b160e5c26d81e7058e40341028ac91f821b32162c01f0296439c1d29084850f13b40e2c867033e18a45b491bf207613540ddc3a50347007c43380268217042c0ce81bb0c522da48df81c503450a161f68f50834706ec0d1410b837646fc3148b690216068e5b08b6d034607e65a583fb003e219c2b181f914322d8c8df906703b62b240e48bf28217465408541bb834613b47f141a396de068c14281bb03462dbc2888b5d091e248a0ddc1a316de06ec142cb610942248a0ddc01f0c522da443391bf09da40ec0dd8b550382193a0ddc1a3151a2dba0d1c1a316da06ec0ce8501237e2d845b7862916d217647d8874b1b4a2d2c0e2c4f1073e1e3c04383ed058a3d420ddc01f237e18a45b4886703762d54277864f207607061d28026837746fc433862916d204cc0d18b6116da10940858b4b07f606b62628c008347068c3148b69237e06b45aa8415037626ec0e087b30f1e2a040408533169601cc5ef41c1a37e098c8f08f5e837703f482341ad834614445ae84ed16de2db42ec8fb10d9a3ebc59181ad1376115449141ada37e098c3168631029605dc1678a8100e2079c7df41a389da068c8df88670c522da42c382c5033e135a0d1c4ed237e219c3148b6904c6067c26a85f10746153c797419f803e07e2099c01f03f23f52091c0ed1fa5042e278839f010e3e6c26c410789a2340207ac01f03f2457401340d78352246a047c1e7011d010e14691788083036408b403fa21a045a00fc0d7003e0ac407a8863003e226408380d7003e190443c856b0f7e010c020803f20ba0d3a083d02f0216041c3e8410b803e226441c4107820a007c2b5889b1006010c02087fe814f0dc46e740a586460cda051c48f0ad102562ec85e11fa101162078552803f007c40140358c720c7a00fd02f0fa2025400f8133112a0114173877d0dbe121c221803509de12fc051882709e615ca051c041020a14dc6ad4095803e011401a8133106e22543e68489088613bc279887b097e048c3f4401f915a011401a84df0266225404a801f0fa2222c41c84a10c2e1df43c286df0e9a02942808287095621f427884f300fa21bc07f80a30fd502962508e9b09e61faa051c1a701e214bc4178006808b035c1558f8b229622b406b82ab2282456c01a8133112a121c076889b1d321df436f8e5b10fa10dc022403581ae3f340998107006a360444a80a7014a028c04a8041007e095c2b2851d0b821f446ac8da1114e14942ae4045808a00fc1c64107806a09c47f04035826600d425f8133006a041c0d18041007e007c07f85be81df30f463c852518e900d60d18133112a0dac0228041007e007c22181bb050e03fc23d81ad038209cc14280350216071418983290f9a1e9c3dd85fd1c7e03bc3c186c103c6))))) (q (q (q (ReplayFast.packedGroup 6 0x184c3c386f70c220acc364824501de062416c8141089e14b4478823d110914b616c85fd0c261e1c37b81a502fa3c248eb444f99fa230a0a0c5fd0c261df42f982d92366190c3148141038627a20c4c6430c52260416b81418b263ef40c440ef848a15bc364844f0bfa184c3be85f30f0a1d3431486110566050409180ef0b2646a44a440ef91d223840d4852d09ca1404297805d1b320dec077412385b217f430987870dee1e143488611056606940be8f09154a476454081230dad050616c85c50bfa184c3c386f70f0a1d343be88b319aa0c3c3e089ed119e1fc43f981408f8318a42f98593235228da227c6c9048a15bc30882b30bfa184c3c386f70bd225ac4ea844f116a45bc784444f809e06bc40d42458c220acc36485fd0c5226ac4858247048a237c4838593228909162fe86130efa1b7c364856f048a26ac485844f0b2618a430882b3048e17f48a28b2a889f298453284e901e21f042188a67066a14442278a6292171b242b78cfd0489091e12388c384c622867e985731ced09162fe86290c220acc4d582450bfa184c3be87d10f061b0431488230b260b6c1f98b19009e15840f181c91661208e5348a61034e013c40dcd9f1cde30f23e8c6290be6257c507854913cd091645088df0b2609123e6c4a90f5b017463b47778c22130c48488c31b3d1b2630883ae8d8f0b4416b89e48bbb23443d688ce8b930b640be450d9d4245e47dc43f389ca2bd2185c61105661434185900722d23baa0a0c211034a14b4272814103220fca2d3c6190f061e1c17e86f70b4e13845268adf0fc22b722d3c5dd15a5150e2fe86130f0e1bdc5e48ab113b6150c4a845a5835e423a2bfc0f109d202548c4455b8b26163c537454b96261eb455a4505a14618a42fe87d1112a074c2c987a50b4a29721a2c62914de1f442c981d284f327240e1881a848b208c48541eb8b32139c19a87cc83970b6416b8976814717f429e859d0eee09e42a5403b820a38fc3bd86db0ab61e14348878305fa1d542fe853d0b4e0d143f0857f0b3a0a6c2e4854b048a00ec0e586c903d6068436380a3026e1984015850492130c2c8bb850c861714348b4830a92030b6416b896c8b4b0b7c67a45498b2646a21a2c53d0b4a0d142a445a78a7a169c8a648c39186272a477c8ef130521de4d381af13a104ce43b81328e7b031439e418b87a6062a2bfc58f0afd217e06189008d03030c3404005817600123f1c7e310bd19fe278867e85830b04754411d852e04723dbc4170f6d06e616881b883a713840e940c18182483200ac1850029062e0c2818a88a3420c228490187a23d92340c1851e8504be0978680877b16641de48f590da0a72477c989035e22da456d16922760462453c8a705b60b4c4cb48a794b60b544bd48a585ae0b4446e48a191760b6c46f489f85ae0b4452d4819903226ac16d8a729137226c53682db1349226e16b82d912f514ae2f5852a911718244458336903f434440f4885861e0c244428f1c9133243c5949163134d22565948ad3173a2a4c3d68b009127098c7fa488b86ba157a444cb9509ca2712442c1a50d69220e5dd84e11741177656788f5157a4314525410fa0de17742fe88f915ae043c4c7487d9392150c54b486f8c5617642f08629132e2bfc2918900888310e4437844090f70b4c4fa47b58f6a257416d89e490f312d420c850c90eb276416d8aac8fd3428c3f44359895e0d620a2c097028921ce5d08b051656305c54b42bf84be0afa437c0fb10c7105c013485f81fa0a748c7485d921e14345974851804a04621e1c511078510ee5c284e71749106608c9169083210ea426c98b13b225f44d38c1713310d6620d851106b105360a6884d09b217bc892484d829a136a424d1251fd905b60b682d705a2296241fcb9b0936252a41cc9d723122e6a135cadd09262b420a7c14f04d520de16d8a5e906b0b0c0ca8fef04e520c659b84e116550f0e1e1841b21d641ca417c5ef21dd20ae88c90e914e5209e0ce819908e1207e40d89c909ce270240dc4e909d62dca395c72b143613944b1481985b20b5c4c0480d8c52276a401c1a91e111fae03987ea8fff28e44fd89ef14061eb450847f78fee29d42c88a7a8fef164c2cc8b468da713944dd4401820e2d844dd91a915010fce297840107e61b4a3f5c0f1000d1fa63f482d105ae29723f4ca6f05a62bca3ead13706051f468518bb7166a2b7c55087ad16111f3621590a88f8f1f1c5b2859314f91f1e2c7859714f510ae2f0842a8f7f0b6c16c89e68f7713a427089d485df02a41778d608f6b0b5416989588f5b07a471a47a781b2480a21ec43d003e13d4261474b81ba03fa39cc7a70e95107e20f87388bbf3e7c81c85de8f4f163c2cb8aa68f4b25342c988ec8f3b18a45e447918152025c12b47618c5228fa3abca3309c228923a5cbc30b262aa2100c2010d9e1cca3a4c0791cb11ce630691348d3b06a487e469792e616644d645e98d3a26744b98f0912c10c2e63b8d210256367a0b6ca6b05a62bc20a0c4a10c261e1c37b87850e9a1df434f81af09ca0b6474d852f1ada0c2c1e980c5032208443698f2b0cee166403985e90d2e07440b680d3028117960d382db103d091e12385e505aa0b6c52a471995560b4c587414589e6051466043c388360f0a347c41509de1a3c06d84da8e131a8415242938526) (q (ReplayFast.packedGroup 6 0x28e01d813701de1844159804b0c321e14348877d120217cc4b681a502fa46cc52480a311864762051c80909f6007c07681390ade013c523404b8c321df4480862913c6164c0258cfd014504de01d86290c220acc07786190efa1e0c3c386cb0d821bdc4ff86c920f2095441e813705ae08f4784908915ea37b416e8141216e0564865822682b30e2c2578c63024a04ac2be8d50828318440a085a6826f2944121829b149e15941ed8a4681df00ec55f40a393ee16fc4ad404b93f20fcc4ad403b8c52184415985f30bfa184c3c3872f0dee03bc01d804b04aa244c051858f119a0b6425988db04860c2418782dd02b205940b08d7d19ae34747168ef1108214347f740a38bfa184c3c386f70efa1b2c46c88c911da1e9411e8f0902be4082025c03b01de17f430987870dee1844159816d0146012c09b8243048e230c44241418aca1312025c2550bfa184c3c386f70c220acc0258137048607e46f684a913020b5c84482dd110a14347e99169108104de2fe86130f0e1bdc4b581a5037a27d2025c611056609542c785fd0c261e1c37b878305fa1d543be86e10c5204dc12190a103f2172c0d08ded1b1e168402581af0aca25e43bb8c171fea098c35441378bfa184c3c386f7116606f44ac814113d9028e0b6858f007603bc2fe86130efa1b8430882b30146091c46189ab0afe21ca051c2550b1e17f430987850d221e0c17e877d0d961cbc3148611056617cc0c480a303ca26ac09b85d5047e146c2e5859b0aba057e16d8165041104de2fe8a6106d2013c5338105026a04dc0af8161235507963fc895f0f7e091435281ab8b76175a051c4f50bfa184c3c18755096a360420c8ff310f215946ad840d01462cb20c4c58f0bfa184c3c386f70f061d543be86290be61f4485081890356208c8d48b36835717a44b889a107fe17520c4c1890aca2cc48d48a6a831315944d1416d807603bc2fe86130f0e1bdc3be86e10c220acc0d5816d118621340d281b9031105b60b681ab007603bc12a85fd0c261e1c37b87830d82184415982bf148607943cf81f883cb26dc4be804f03c90afe27a84b51b0237b443c8429145505b60d5803b01de17f430987870dee1844159816d211e062446185fd0c261e1c37b816d211e06243be869f057e1d9c76a82e305ca0c3c3c2869105d218441598d9f0616130c4498574831306247848a5c861710941b5838b070a36646ce9193187a366c01683d106461d8a15fc8911f6a1f9a0d5c03b01de1d9c2fe86130f0a1a443be86e10c52269c2ad8a6f07e62cd444c8a130c220acc0d58b1f009e1f345978105026a04dc07681551fa60afc57941ab89ea12d46c0841910b905b60d28876807703bc2fe86130f0e1bdc3c182fd0eaa18441598153007605b42c781ab04aa0c3412190a12176172c6f685a10b3e0d1428f83c311e21f3c3e98923037a4224201830a87870e2c1c28c631bd6468c6f443458bfa184c3c386f7214622948d58309061e0b7c29388fe861b428c2ee430b85ca3cda0d5c03b122505b601d80ef12a900ee07785fd0c261e1c37b878305fa1d54360877d0d9618a430882b30f1605b428f830b068a163c12a803b0486428485d85cb1bda16842cf81a10096159418682d7037a42248108fdf0356432c4308b552316139c8ba430d87b62a02025c575113a0dac1c5838518c637ac6f4804b0ee9068617281a1061900ee077825506160d143c585fd0c261df43708611056600ec2ba83c31bda13044fa8807182e0b14504826320d900ee0b6830b068a03bc12a8611056600ec2578ded078709044fa403b86d60c2c1a285650bfa184c3c182fd00761f8451d403b93d600ec4f74345861605b407785fd0c261df4370861105660d141e185050a9622ac13186c7858a41b2282c2550c2215d4257879f1bd90f0e2fe86130efa1b84077878b06160d1412a861105660f0c2b284c11bda2424214c23d15310f0e077878b061617f4309877d0dc20d141e182550c52184415985050b2608f48108bb1020a37a46a884290afb45a468e4505902e2a64554836f020a072401281db023235221e1c2550c220acc44a8a93171a3f4c11e810522d235421a2c9f3182e428c503430b82da1e2c07785fd0c261e0c3aa86110566095459e8a1721420c2c1a28575078608fc59183db809e017463143c38c121844159880b06de0d741e14345895e15946f6823f14d50c2e308830b0aca13046f6890910350c2e596884b14d604141b7823f10a235420b6c78b01de17f430987870dee1e0c17e87550c220acc1a282550a0a163c18582432142172c6f685a1098a0e142b2836b02da37ac44e8de903560f6c187430b8f160d1407790a30a0a09542fe861105661b1c8d584df0f720dbc012830b058a15f426285750c120d74237457d8aca0d4c3ff9055071e15f2185c611056612fc18586d68a0b03bc3f48504868b1e2c07785fd0c261e0c3aa86290c220acc85182550ab60d143f990a1105e05b48d584df0f720dbc1628025167218242b288e986ba1314237416da1460acc0b68565098a042c3d6c04f0f5920be30882b3097e0c2c6f6881b847e299a3f9ca0f141a279c50082d303a50d1659487e906891fc62f687c1898a20ba3c5c611056620f236bc78b1bd914b60608f26848b257c8d98a0a831325a40dc8a0682830b641f940ef8bfa) (ReplayFast.packedGroup 6 0x16ac04144018f56039c45e43c381ce248a18ac7ab110222f44608335117d0ba607381418aaa08a2041c083028209b40bc86110aea130424585f3091217dc2aa861301ce1df43e384008283050404188c30c2215d4260848b03ca1064070831f063218e43238ea1106a0f0c1748fc9062a09cc3d585ed0102157c72e8054862b464407f41418106230c30885751dfe050432383150635050630884c10916079420c862901c23f2418a831b0c720f2c34689bd028241bc16d82d511b90c560f28315039510a679282630911106645682610611103e130860b05420bcc130860b0e11100e2aa83f39f22397c11443c384661f52053c0a706f60dd46e640a7814e374a003c02b0052001a1a9cc6706da31a2186c0bb036d0b961bd83711acd05e61558f2502f10a0e2c6830d0f9631d2126c24d093e121449e424d928e12345d441b9856219040dc847b1d2a189c45686030b7201741268b6d1a4a31ec6af81291245093602e80e706ce02b417241b98c820ac414181b90c4e180c2dc8e17044b34945b641b9844a158c2dc8b6d1a4a2d7412682b1034206e415888ad1abe0934174830b1c320d9c1a2c44d1c210b9604d8868844b12dc112428385620a0c2b1824d056206e415881a1044f19040e541b99fa610dc7fb41a18562098430382f105e6076438441358bae09ca041c47f010606e4260813516b626e45b58b53124203c42c781a105560d4c563810504e233c20d0cb53124226e40788b5b081e130469081a123ba036c17289bf15ed06864908b5b115a43845634135810606e42608135044e0aac4ab8ba706a62ecc0d0810506890d4e6118534868b291402e8e8883433d4c0d04227810606e426088c303ee40246ef41e5a2b6477430580dc834326344fe81a1159904d604181b90982254c4ee8baf174603c444787370d260794155813483cb254c3d68a40826b2ba45208105009e04d20d0c04f034106e60dc82b10c8e0912041c39503ca0aac158835307b6020c1e1834512ae27841138a4487b70e545ad89b916a62d7c4908ac7034e223c0789058868b251c4e98a35068a223c078804f0e6e1a4c09a40838106271c49a8b97034e24d45cb8b8f15aa289c1ff90c2878724f45d489cd044e28b21a9c39514822dac5de895313ba2ebc5d1804f034e03c482d888e83cb0d4c0f28b6f06a6079425e83951c260ffc5e043839782069c4f041e5872a12f432086270bda180c13985b903ca349470b4353979a0e5425e86410c4e17b4301827303ca2db21a2c947020a2b82187c3f717050c3640087a2861702b477142e9833a1fd47cb42e385d20b8a184ce5704e50ba62b88bca85cb13a431582d50aa50b8e59d82e3179611ec15886410dda41245a888ad044a0b9402e80e085cb24ec48e848512850b8e59d82471795068627483f90341091e5e486410562091c31386030b72385c692828380ba3eda123c641048e0a0c8ad82bf886e18ea143c19d192d0a0e30d82b10c82091c0e582631fa609e621a85f0848f06e432082b1048b230c0e5422787fe069c02780f122421d4409c42258562190431385eb1fe5079607f802506ca383402e888d18ed072e18f8225063506e6158915b04c2181c87a91dc83430cd407883830e1e10c20c4c4af0bbd05f64bb84eb150504de2888f9f083604da0b6cad709d2263a0b0c1c917d9057e44484e109d2273a0acc59315e904de81c8828824713bc6c0404b8c52152201dc04b12a2012c01d849b1742048c01d84a100960da45dd41238076123c5d6804b809623e4025803b0936048c56b40a389ea3602025c6290bfa048c02580a302b204dc47885930f8624dc27488cc8147012c09185fd0076056430a877d0f0e1b8437b80a302be23c460b8e2f1e3a4224468415f8bfa18543be86e10c2223948518c171e210566489804b824600ec24d804b02b2057c54b8593039618a42fe87c30c2a1e1c37b827910fa2e920afc5fd0c2a1e1c37b849b09422a3c4e181a51e12288a025c03b0936128c0918b5502b200ec091849b0bfa1284025815f09f2028c54b85930c520b5c3e1847b0c2205841e382b30e920dbc1a9838c82c32c14131881e8147048c051415fa1462bf20acc03b0936048c59541418b261644471413785b20b5c45a4123807603be23d8fea81470e9c01d404b8bfa18543bd86db05a2097c16f8283024e2e4a01dc03b15ce00ec4a885fd0c261e1c37b803b0c220acc051889b009604dc16f80ef0246230a077c0ef132e414c52d41238076028c02586110566048c227854282470504051804b007617f430987870dee226c09b82e305ca1e143488611056615ec1748f09061e367c409897b0616048a0a0c0a3009600ec2fe86130f0e1bdc44d813705ba1df434f8611056627c44b381a5037a3f4c6808a3d01da04ec2278f67146104de2e4830912ce08f44bd40ef940a06e44b340a38bfa184c3c386f70076012c851889f014604dc86e80ee826f17f430987870dee04dc7849089035e0b7c583413794b6169454f40a3913e17f430987870dee281405182df21ba33d451840efa22242248608308814727c451e8a05048244c2025cb3b007700ec47c803b026e03bc30c87870dee012c4ff80a3047a07e44c740a392da0a1c528404b81de18643c386f7007604dc30882b30096028c11e8f09211207e4477844f0d69))) (q (q (ReplayFast.packedGroup 6 0x4040f0811f136607244c2415994f20724523411f820e11ec26f8b4b1502166416d906f16dd040636187870c262dba041c0830202013413d82ba800f007c158801102f209b43638575000e14d428b8515058d001e13880111fb6007c158817904da1b1c2ba85d11f120aac77a8eff0622124420d8489023e38cc236902b0b12001c0dc411f9fb6124426f80e7023e38b42648470823f041c68087ab13261a5c4dc88211f75007e00f82b1002205e413686c70aea1914746410182020bb41b8837b1c3d040670e8c7d06ea386a00fc5ab003d03ae0758ac0809b047c15d401f820209c4136817905620aac0088081003e131424886c703b615d4322831d1cea12240d080071c5a3ab42358e77004a13741858ff0800f001c24884c5060a35fc0ac88db039601340dd41cb91f207244a541bb9a9a362466981d31a2d06866368c0903ca31840fd8980803f09c40bc84ef003d047e0d08859023e072a0dccc5b0376306c298898711e603c45654101837209c4136817905620aac00883050492020436385750c8a3f3418e841b0912040471984670b163bcc26e410185ba124426280e714320ba40808e2d0f5626cc4dc89851d32072432c827e85d311c46bf84c906290a4e7f38d350b0906e613886a4834304840d081b8843b0dec1ba8df08397215460c41b99a120dc468541a182560494675837119d9006646d84a3093e28d2008c05d002206e43208e4b002206e432082b10606006427c842f1fae096c0bb85630342052c0e54019802206e400c84bd09fa3fda0dcc01100321f8c2604019802200642798ff6821f35ac6b28c2e80330044181801922b6098415580f90aea103c20180e7021e045c149917e821f0aac07089228033004400c91bd06de16ec08780110792151c00c88ad08fa0c0c07083ca821f004400c83c90a8e043a00cc0110792151c23e8303037218e41368271003205d47168d7f05d2087469642e98aea01fc1e5809b05d10f2e48a891f1242246c46a864b11c10f0e5b58b4907f62d7a181c645037306e431d42e58ada0cc20dcc4f3002306e40bc82b1002209c417242ef923e24541fd891a84f709ec47c42ed98fe0db464042e5853a10f215ec9bf05d609e6884829e849b09344a283f9124d07162d881c484bb397481685848373004412e801104f206e48de82bd0aea23d412b813505c70e941994249a2f209242c342bd802219043d942798372004413c82610aea23d4806427984c2456c376860704f10aee61482e5057506e600881b909ea3eba15dcc4d185506e600881b904bb19143d94247848e0aea0dcc1b91fd600420dcc4c30372004209ac337026909361fb83ff1251091e83f824c8377322c60483b5193106b66e281291a91046e08d8c5906fa373a08dc37f06f2314a008c05d0236191400881bb056209c4260848b048e0c740d68d7f04ba16cc2d883670785097608d8c8d048f004408d81bb0c8a18ec2e883110b0e40a468084cb0b09087672e83c28377191418f85d103763f4c81485868377094407f856d0ac206ec06d80dd205226fc30741e5983631240ae8c08801300242c3411b80220794158857504ae046c10d848b098209c41558d7f043a091a12bce5d0aa21612123c1071242247c47088bd122e2b0c2cb82db09d21f0a10ec1e505621304073421b835a1b920f2c11b1fa607942ba84190e96155426080e10785079608d8fd30022158c7fb84df03ca079c20c80ff0e96009430d836501c2039c08388d5123e238445e89170b2e0b6c443844a83cb3ee42c382ed001106ee7ba8586823700440dd8215098215d424581e5043609c4136821d0c72191c12381f1013202a435d807b0236397407383cb1afe0f6c48f88e111aa246c3258914848f21b42c382458a9e122210ec31d035a39fc6bf858b0b0e39742db8303012e065403d84008437085424584c10022106418c80e11cfe3a842c590271cba039c46a42158562190418f41bb802240a40dd84c10aea122c2c5858703ca444c12b8e5d0a9e025c073874b023608066bf892283770ac432081bb0dda072a0ddc2b10832190430d84310395004602e801082b306ec0ac41d79bea37e20e9c18102ba034475a401184020ac4136817903a6456c0088fcd09be122c26082151afe046407280250ac2183c0eb42158982122c2b0815901ce0d943078f9082b3041c48e88bd11c2248416d81588403074c13985ed04ba00447e9864506360b0c16e831f1dfe10646828fcd09be08042768fcc840312f41ca86270f56232c46388b9057a22d20e9c0110c8a03b41389187083203fc01288c3046a15b42b084c106ca0384073863b123a246448b88e1124223ec26f81d282bf057c62d41d384023a1a0afcdd106f63762087c47d1f6d03ae0e48b44814f085410e821b1bc5004602e80108107029c62240118b56020c122815f048e2d442ba81e5060a03ac171895104e200446bf810f05de046a087c8a72256043a008ca8503a635fc08d809700f600420e9c94d0b2e23aa075c083048a057c123857503ca10d420c88c3114e113c075894f129a24ec499894311ee23ac43786010b2e074a227c5750e96155407341e585560792122c2470562190474a8244886b041c4da8b5914f61f1c5628b6705b618043e14247810611ec12384c088630ac413082a50546158c3b7408380ba) (ReplayFast.packedGroup 6 0x56c46f412d9afe33940b985c3025a307a0b9cce50d7a303a0adc243047a23b2094c23f047a243a034c0070566158c233817308ce02747928007013e0be4010811900ba076c034806b056609c417186251afe04a4672815b0fae1f6416f87da88d7025c7d24467800e09b4159861d0911118634d81a7034a2c62227c4f302f10f766df83dd1b8d0efe1df8b4888932364467824111a50efe4dc8a7f047a0efa074c60704c203a474b42018aca45cc2b78201245a1612194d03f0ede0b22089c60d0652044c01341d58b361e3c0ea443f829a021221ec18d04ce331221ac597208642c21aac60b06a910c65cf84e1177110be51a84e1144d0a8e3fd876f03b20a8c054811681d303a43b7842b8b821fea074c2a3054203a40204415978213845d343dba2120f6c187c4ef0829075e0eb8bbd061e2daa20ac41502f110868918a36872f2a942708a9686ab418c06c87fa85770aec2c2431d8daa0382142c397211908061aa8200829b13fc1cf878f232a052c0a68284862f0c7418b8afc878717cc37786f107861d7a0bec17d09ce13a44ba43eb90da0faa20fc025083d0fee0cc83fa812b18bc04a441989d2148a207c0c31eb90fee350916481eb0fec07a4403815a1cc2200d1250a390fee035806f09b10f2e2738497066a0e721abc3cb1515044e089835680ef02e403b439d8be60e743be86130bb23f921cec6df07390fbe0568e9e87cb43cc901829e87b7066c64b43cb8b32165455a43c98c5628221e2c4e315e90f0e2ec8d90873b10ac3af43978926434a1bac4af0a8d0c5618a8a5286e340fc84e435d938216644c0435390da46f401d42d585aa20dc4cd42d585a60b544c0434ba0523f3a101c23f04050c0e2cb8302863f13cc885431d894223f2135caf504d61f0a18bc49b11fd095e2b28256862b3c543a990a086172a6c0398b74860708fc29c42878b2e0a1a10ecdf7043a0d4a177c19f07363eac0b7886a85db44b45b742e9858e009a171c7af0f521ef43d8411b9116046a090cc111a0630ec0908d3a849b0934177427984f20b2a163c19f05c50afe0ca802685770fb41cb42b18f761ada135c5f90bfa09aa10acb0909c22c020e9c1d3042a29c2152cfe70c9e43ec8129002842b074c10a413382962124099429d9c5a3fb40cc82ca85172fa43af428785ae429a094c1290262049c6134129987e04a469f427b96ea139c5c742659b5636bc1bd8c4884b73f9c2da4251829613cc127c421074a136a117c41d20c9075611384e12132220a0cac1d50329089e5d28f951741085616c897e84030cb41a8839683cb266c57d807314bd075e5bb83c283a70b6c16b89a883970a7441940d781ae24120ddc263066e07540ca8336837319fc2788825004d06860f88008832b0e742c541799ff2135a0afc70b12ad03ae1f08448806b421c30a40119f2211d2003c05d006a358c01a82e5006a03ac0088007152a04448228215208a18341308491098a15d455c815f01ce155c23282a482bf01a40368e05101d03ae01a8d63006a0b9400380eb0c820c7c01a80eb0c82392c0af825b1e3d057e07591bd00220b14302815984de17c2075d1bd006a001c1b78011058a20f42ba80250c1223a201ac5ab01d600d43208e8c823721b436340eb8022046c00380eb0c8a057c18f40eb8aea46f4075800700220d740ac833704e5057e0758035000e46f40af82731dfe09941e2832d004d057e01a80eb237a05647f38eff078905660088609032903ae00381590c8a0c7c0758007002205e400380eb02b246f413780110c8a13140af831b104e1464163419584de0b142f841798fe209ca0acd1bd0aea0044075800702f205641394179802218243e041598c12037c262822e81d700d407584fb1f9a15d2075c01102b21f7a01ac011023600d400380eb002218143208e9d044e1d2c7e9403581d615d40ca80070022182401a82730bde09940bc4035806a03ac008826f208a1b1a0cac0eb0aea1a94008815984de3fd201ac0eb0aea001c0ac827304ca17b42f7803502f30044262846f06ba46f4013415981d615d400886090e9600d60ac80070022104c01a843e82b309bc00880eb1fea15d2075c56d002203ac08dd15b0c1a1d2c1308cc881d71914003831b02b202ac08d80eb04a246f40038ffb02f20f8c1f588c282f3001c075801102b202ac7fd811b04c614640afc4c5061211c20acc0070c8a0c6c0af80eb049e09448de80af00220d2c0ce819509ba39fc0ac415f81d6046c0038f830022093c8de8251015e1314413411b81d600443228007023602ac18d8ffb1fa63af40af83e307d2193a0afc15f0a320fbc23884370515057e1f282bf08e1056681c91291fcd046e0038645063603ac1278251237a02bc0ca82868203046c0af40eb8c8a001c18f4083803e046c0ef8c7506f231c200fc01f01060df41bf8df2810731ac1bc8c66803f075c636400780220ac40bc8007066209b43638574800f007c18b817905620aac008826d04e23bfc36380071ee63d4c1e284c509223f9c07382011c5a1eac4dd4007803e0ac4008817904da1b1c7c482ab1dea3bfc1388311046a001c23d91db02021f248818083143226ec07590e316922d4c49087eb14fd03ae3be87830d961b040f0815901d6047e16d8073203d04068ed847b1dea08d426284130be217dc23080831432)) (q (ReplayFast.packedGroup 6 0x1066c180c719a210bc6e180b1076a00c442f87270e4a3b7437f866b22a2029482580751a92109468981531cad004e737814d002636fc00080411b05033622186748083334462880291b860f4421780b1008203340a0866d0d321aac38b8727046a02cc32e813f080a16b41d68d7b02cb13446e0413f80c2370c1e8803d01622fbc2938163075a0ee46e084d11af6055c0bf81b1027e1d3c170919a82c702c403a867b08290116059865f0dfa1974381802907a20ed47658f9d0cea31cc20380a502c605942cb8044829b004c00080c7028201446de40058886116c0028d4880a3360c0648db7018e31446e18dbf07a200f421780b101360264016885b00a614fc32e86670cc21be439680510b8a171c6e48f5f0b7a36ec2bb8183241219e46da85831b8101466e18d83019236dc1e8803d085e02c48b08dc109a235ec031817f018201443748dbb1b920a8c6da41419b0607a462840138002026c22b83850282400a000c0130001022e1c2845d08a615a2009cdc31b8e14946c140019b8e00046df801319a2360c030803d1b860f4c21780b101160054251408b8116370c1e9814d18a2032c6db820d1b6a06dc3928715039a370419383ad0721073604c8372836f10bc6e180b1080a10241d483ad0b8a0ddc6e0414d830a370c1e982130083011c2178dc3012e024c76e866101660d3c0958d1301b2010422187a10642009a045cdc9011636dc0658c511b0600f42178dc3012e06dc0e687990e4e1c8c330873f0166062c1a7812b088605320e6c08b1b6e360c0c280cb18a2370c1e985a3039a084e3a0850a839b10bc04b8edd0cc21e5434280b308863524095814c836f31440148d83030a01846e183d3085e02c404b80151dc2197476e8c9b036e3712045c061007a370c21782130b8e103c6c14013800236fc6e380131b820c9c0638c511b8610bc6de802d02e60eac0e687268027360c0c280c91b6e00f46e183d3085e02c4009840508121cf41d485c51b920ddc6da86e9068e3b74045437787ce1f142a78b70868f0c8c6de408b885e370c0648db70e7a37241e980b1081217140638c510ed214fc8fe40139b06031c628803d1b860f4c21780b10e4e1c8c76e8377002a00e438d8013069e35ec1a3807788864422000cdc7000201dc6e0808b19a20dde0648db7042608346e483771b69022e6e38dc307a610bc045866d0ce61984396800d1b6e032c6c18c5101660e4c0958d128117371c00080771b820cb4049808b18a2032c6db8d83042608346e48db507ce0ea463984f11a264644013408b811610bc0588d830952344c095815d1eb602ca254c08b1b860f4c1c984318cba1cfc28543939b0600a4023842f012e10c405940779b860f4c03b87250e2a0e4a218cc9b069e371422f80408727370c62f8dbc80ef10bc6e180b1080a0eac6de40019b86371c1e9800119a2031c0648db7001a314401b8d831b860f4c21780b10e4600e438d8131069e35ec7618dc4807300dc39387230cc200540018052801b10bc6e180b108121cf42e28dc90aa247f2000cdc31b8e0f4c21780b100c200046a48039031e1d3c25140019b0601846e18dc707a610bc04c8431088612a437c8015006e00040068c51019636dc2578dc1075a01dc1c981fb0aee07cc6da44af806e31441c48e5c895310bc6e180b109471c8c20283b51b7910c66e3818500c2370c1e980b1182a10bc01b8c510712214c42b845f0a6910be6e182c11b8a0de46de44218072352220ac2151b810e5e0ae8ec10ef10b066e18dbd05730dec7378c50856335ec15c8d488547160c16084cd23c2341a133c37d1b7908560ab84d11af507a61a7812b08b61e9c68941b798a2360c059834f0256344c020844308be099c6df414d8082344a0a4c7230d4e02f429481b70486331a084c14d042a0e5c15881e90842105432d823d02120a8c3ab4109882a09d40848149007610ba158c421082a09d408481490076424415884af219210c210ac42105620524851841504ea042401d9091042a432425444218562052485184b3082a0e5c0a4814d0482196c0f48882829b04244184149a1220ac40a68148857f43241d74149a1220ac426f8149104a0afa20ac4a3082a424408482b1029a132441884211106132c25944c989be0ac40849091104a052426444cb872e08f41589091029a042412a857703d215ac3038261055a1c7c6ee44c983aa15aa259cb0d09c22c1220ac2b1075e0a8e84890c90561075630382ad04c2173c2f8841b0545042684881090aca001a084c42109be3f3435984df1f9a075420a8397090a1db43978619209a042220ac41509be3fda257cb9d09c22eda254cb0309c22c2a0a4c149084645aa0a6c14d2145128e56b84e115c5127e0728502869b165c6cb90b91c8d0d1615590751d520c62175ce19068a357a162c3f915150af60d384e50a5d0abe66f82ae84cf3d8c1a68e090a8a36f20fac267224e07d419482bc83eb182c133912705d60aac2f882c503e90af6155811105791236003803a876f18d41db448b833a0b9a242c597216111fe74890c700d214ea23ac2ad00d111c635f86cc88df18542fc8b6282bf0a140af446d800e0aca233c57100b9100e22f811885cb15bc17242f98b16100c0f842e383ce112a16fc551205905ce1e783ab0f35056e01680531dfa02ec6c341298252) (ReplayFast.packedGroup 6 0x197c33580c308f60dac5f8804502ae36fc6bd83e9032e1472035c0031dfa197434a806b01fe15cc067813d1af501e60018dbd1dfa198c356865d0d2a360c06181531d9633440b78d7b02fe06cc2928dc7000a01e2014cd830162000c014800701ae22f2014c0010052016c62880c11b7a000c0a98dc301923b2c66840c98572054c000816f02e235ec31e806302fe2db402d80c3000600046288037005a3bf48a3865d0cc60c1435681b307ea1d3c105823b04b236da060c02900d61312058c2c10053371403584911b8a01ac1ca86111b8a36f400184431b860de40148c511dfa198c39d80b1094d02ee02d8c5080d701ac7f540b18a52360a052c7a71a9101ae6e18425000236f4058806b0752014415c8003005a3bf432f86fd014a0e146df40b19b8636f4046c2b90006248a03bcf8718a101ae0358dbd1b86000c00084ab124a0ed466880fd00f901ae6de8dc3084a000c221806b06d60e146df8323011a0104628802d00ee3bf2046cdbd00020ed4668807d1b06054c0b78d7b00a205fc061844300063bf432e86630d2a1ab40d985251b8e01e63d380d480d736f46e18425000600040358dbf1f0e39746288dc106f600b477e83ab064a01da035cdbd1b860db40354077a0be197a035c003000224541da807f19a1000e6c180010006014672c8c50808f0ed4195404180023962014c00100b5000e023812b02620d3c6898dc501b205046e380030052117c201835522e636f46e083d91b8500a60018047026237140a0812b1a260d3c6df83dd005201040288309084a36f445881991b7635ec3758323005a018c01b8db701824682028c19901520f746e3818501b202ec01b80fd00a2440c08c84bf0c0e0a82028c1531b7635ec031851f09f23f5c0bb8f011b6e0c1c2964041808e04c46e280030256344c1a780d92206045a014c047069e4424716806b0221003676c8dc2800704ac0064001800200a46bd80031b06055400640298002000c0a9846a8007360c0148cd11b86000c6e383d3085e02c42928dbd007f0ed48668ed88053370c0018dc707a600040588097018e03246288db71b0600dc2928185005200fc6dd830704221a04353873f0e36142403b8d7a807f038c81a40299b86000c6e38d830a4a031c628842f016235241a782990d5619840ad8dbc800700042178dc30006360c0938dbd00523144020815b005a197432f86950cd601e46bd803f1db2451c0a48cd0807f00fc66880011b7a00a40208051085e31440ad865d0df2370c0498c5f1b820cb419b40799b7a10bc014804118a2056c32e86f91b861344046403f9b7a10bc014804118a2056c32e86f91b06370c10a808c805300a46c18001012e031c668813f1b7a370c0638cd1005200040018d83024e3b643348695007e04741618d49230635ea01fcdc3018e33446de8ed90cde1ab40658db7005200040018d83024e17b405880971b760c64183899f036200fc1f28d49020a260a014cdbd0002000c6c18127085e370c0588153005235ec0a680cb018e36dc6688031076a3b6403c866f0ce61ab4396867d1b920abc6dd8319060e084442281b5162e1ac429483d11b8a0e1c6df414d805235ec0a98dbd0002000c6c18127085e370c628804102b600b4765865d228e334434a8149819236dc1838dbb023a035609e80d51a9100a60a98dbd0002000c6c181270bda17bc2178dc3016202640148c51008200dc0ad8ecb0cc233440648db7108e13446da8dc1079e1ba2014c1531b7a00040018d83024e17b42178dc30162025c06580c71b6e334401883b51db200a433786710ce61ab436c872d0cfa37241578dbb060e08440da824b07ea00fc2108650827f055c7d28d7a824f060c0c08dbb023a352203ac7891af5010600180010bda025c01f834e805300042f685ef013207ec01440039b86110c6de80030082314477e865d0cce1c0c343872d0cea36fc22b84691b8a35242d48d7b00ea360a046cc5f1b8101d6294817302c901060018dbd088600046e180b1012e032c06380411b6e33446c18dbf08ae11a46e28d490a5206041cb8d1300ea19b433786890d5a16a414c8d7b02a63e9203ac0010bda370c76c8f9d02a6055c0fd8d7b1b6a467464740038006360c0208dbf08ae11a46e281271a9101066de80c719a200c46e183b5088619d438287150cd604fa001cdbd0002370c62880411b7e0f441a780e308b63de46e28297189e36ec0018cd08083115c23481ac8053211c6da400d84de344a001c42f1b8602c406380c918a236dc6c18307030600146e285d30026000c006400588ae00146df40138a5204c479a8c9a800300046de400d826200dc0c180c1029100060098dc5008231440148cd11b0604c46e18529019236dc000842f00a2056c33186670d5a1cb439e81731b923704196800d011a0c3418283071b76439467085511efd00a66c1804118a200a40098dc5000210bc6e18529193604c432f86630cce19ac356872d0b5a35ec03a83ad02c901d62178dc3016201d420283cf082901060098dc5000210bc6e180b1018e33446c185291b7a0ed402082151b820f3c2314041818e33446e18dbd076a01046df80131b8a360c29480cb1b6e000421780b11db219bc33986ad0e5a101433e808d1b923d5c093838905be11a46a44041802637140208dbc827f031c66881631b05)))) (q (q (q (ReplayFast.packedGroup 6 0xb60ed800c8057189463140298616273200bc4f51f4d00562b7800680273a342788643104a01541cf814f0736009a007cb3f178206a44f0400d83920002005c1db0001001612082d7060a09545fa834c800741dc54f8597176d00066c18dbd000237040028dc30a4a000c0168050800b00046e08005079e370a002c00d1b8a00141338c51005e002c6684005801a37140008dc1000a344c6e18dbd084e0eac0008dc1064a001468980331bc900366e3800d001e004c01780411161004e6e380011b8200346df83d7064e36f40098725002a0d2401e80671b86030c8b080170cee05fc0c082b0802f171429f820b0b463fa46e440158e0a004e0008dc1038e370a007cdbd000237040018dc30716314477e865d0df2317a006c385000a115c1f48361065e003c91e800c801f003c8028dc30026115c26140138006159c126400f88ae0fa41b080050f6e003425e4001800a344c6c18001002e3342000cd830072371c0c2802b1b86360c01c8dc70a4a0f4c06183a91b7a000c00a81530002003c32e87231dfa1014628800b86d633e2000c02b1b86360c01c8dc70a4a0f4c0008dbf01860ea400580131cba10141c3802918a100e60008dbf1b06002c0028d13233213441b58044802b360c06180031b8e005429281b28003360c6e180051a2636f400180531af6018c069817f02aa015c023803900de000410580af033a36ec10f821706e6372202bc3d1007a030c019809080a71344023c02b1b8636f41b683d11b06030c1d480051a26000c6e38015030a14940d9840502aa1c9c6bd8edd00ae19d201cc3990057370c6c18dbd00160014689802b0072110c22b845b1b7e35241e8836d1ec639a43bc4045870e35ec3c48c50807300e46288c9f0056001426884f302e900e66e180130056360c0028d1309a201d2015cd831b86030c6de80031b8e0f4c0c28525002a06cc0a98c9f18a210c477e4015800601146de40139b7a0dac1b68e5d1b7d003e2218dbd00161c0c34386751b7e115c02c8dc680170014689800b1af6034c6e28dc31b7a003c62880bf002604ba007c00f1b7a370c1d48dc5000a344c00a8dbf20961bfc393885f1b0500560008780802705546c1400f9b7a014c668800100fa054c6c180051a2637140058d7b01a605fc1108dc2801701ac6e18dc5000a344c00185210026360c0c280c303661aac34486651a92064c6de80c30a42000c0c281b30d561a0c353806f071e0014689800104a6002c007804700720052009c05319a20e3c6e1802b1b8a14841e980051a26054c64f83a91b7a00cc21383790026101439386ff0679004e6e1805319a2054c06280128057314405f802a80a7001468980171b0500be0028d13002f057400b402b9b8a370403780051a26314401580030002370c1bf852107a6014c32e86630cce1c0c34387130e761cb433284051a920ea40238dbd084e195c2528dbf088640e48b985770a7e15440178dc9015e082c8b640478e7e0f4c2908dc107c636fc2228506805f0014689819300ea360a00bcdc3000a344c01780031b7a3b643368edd0d06005c1bc8046802f370c6de8ed90cda1a0c76e8003000a344c0178017008f371407980051a2603440698d491af63b0c88480cd1b7d005e76c866d0d0602e42138f31002e011a035c4d11b8d01660028d130006110c22f91a51a91015e221844d22123522006c00d1b7a147c6e1800100ee000c0168dc1070a3972020ccf919a100b677e827d02e500360028d13001a35240688dbd1b863714001802d18a23bf432f8eb101ed00b66de8dc31b8a0de40028d13084e000c1c48916801b36f46e18dc506f200146898427006614d400684f902ea13447458dc0801b360c6de8dc5000a344c21380051a26000c88488c102aa35ea002c00d00d600146a480d91fd603fa002cdc30082314400280db1af601646df8dbd0006015c77e83d50cba37243438f07088616a2002cdbd00d63714000800506d60df405d400580f235ec0288d831b7a01ac6e2800d000a147c0018001005a198c35685ad016101e603c806b0a6a001203cc06b001a00142678ff301fd00b60168c9a80d736f46e1808d070a36fc02ccdc30002396462883d11b7a015e00680050a3e000c0358efd04fa1e6a006c0050a3e000c0a9800d19a205bc6c18d7b02fe36f46e180c30366011635586611dfa0142006cdbd001a02d46c1400d82a600040068d49008a000c7658dc2808b0164628400d82a60114337800c808b054c002851f00061ab414c8d828073082c0574005800a36f2014c1850186000c39387290072198435680b300ae0c34668823900273bfc6db4005800a37146e1802906d6000c00080131b8e14841e98d83008a352402c8c511dfa088c33381530e5a01ac3cd404587a61484223818b0186000c3a187470e521abc20280450531004e6c18005005200040098d49033601641c683e908d21472009c01300a3010462840138302370c0028dc50a52030c014836b000600040168efd0026198c33383050d5a1cb414c815300d61e6c20588d707aa090c6e48f171b6d01160a9806a800b370c00080511b7a360c061802906d6000c77e86670e5a01e403580051b8e14940d14005800a0114052406b80020ea41da807d19a101160c08dbd005200040358045016301ec6684045800a000c77e86670e5a) (ReplayFast.packedGroup 6 0x1363628e030b0d00ce0198017037e013450c8007011a2dbc23787830d82078402d8a80811b005c43385ce80f706fc50c8561016207845b786c30bf633ea019c00704c200cc30682a123720442019c261009a01ec00f906300660984026807b003e418c30582a10332001c1f782ff046614ac806407b9d2e01ec026826106aa0cc42ba407b802e2d74026800712461b9c26184611b3d016e11e8b22809b005c43381110ac603a2012c0071645006e5b78017804a09c402e807b004a0ab400b8261000e023402d900d04aa087401c804d2206039400d84c1013a105c22a405b8fca016a046c02500b60ab400f405b80b601ee00b805d01cd016e01282ad04c2130c66484c4804b005c011c05d0505007e3f28574802f098400b8023065a0cbc0468487201a0d9c056809b0156007c7dc83eb03e5007e00b82610046121c197900d06ce02b40f88051002e00941308023011a121c197900d06ce02ac08b80ad03b20a9c04d805b079a40b47c88607000e09d406187e50662130c123827102a2406403d8101003e0c74118810f030e02dc05391ce811b005c197832d00460984003808d1f22121c8068607205a0d9c1f780c30b0a0cc415288a0811b09841488f90802f023413080170136033200bc08d0192032c00391b9055a098406782f507d200bc8ed84c1002e130a067c08d000e032c1f78261019b022c1b0408d81923154065828f051a0ab4130800704ea033404b80ab033a0bdc02d83611c7a14d4080844308261244138808d1e9e007a066c0c901960a3c6938261019a033c068c78d08e5033e20d80cc811b0144107810f011a04b48c987710fba32641ea8c9c819b03240658007055a0d841b280ad05fe158401740cb9a4e0984065836106ca02ac2ab82a88197033406580a106be107c01340cb81960d8a066c26123b5032e1308e610aae11945ab40c981920d941b180a10221032669382611cc2155c1348dff20c6066423281168187181c2aa857481731a3c35240b38392090c6dc40a983523d02015c02b18d9019e11f8f0d1e2900c65fb80b28053338c35280fb10c600c4280856f10661f8c277812309aa0f6c2eb839b074a0cb404082710aca16e41f08cdd05d600a2018c0fb004e03ec2b78833024613bc4ab87e304e209bc018870700f6019c19983510c2d019e4198123074a0e84268851d1cee1e4489b856503ee03ac55b403186423fac23d84ef10660dac2128bff09aa2ff470380f507360cb455780811c1e336c018833b0dfe19b43938e15021a0f4405c83b51db21794202406381520bcc0ec829e80c317d47b0405f85a610d2028c06300a21df402f806080cb0acc000406180c601443be80cc80a3019c02880611cfa2042030c6cb0186018403282d7019207fa033c6cb103a030c030806505ae081a028c8a300c6019c03080510eb61d7439787210c2a18642fc847b016a227406588710ac222a42d78137112d032e23d80630aca1b74432849710fd014603180c300ce018403280cb0b1e16042ed86150efa1b2c028881c819722a406585611139032e03380650a7a16042c9881c8187030c0658063019b3c5441d40cb8186018c02fc05f04c2067c0888615201a2eaa061c84f0186005445440c584a2009a061c81d0efa1b2c2cb880500c2019410140638186213c40e8805018a0b64031806100ca08f406580cd040a18cc0b486a30dea3c22065c0cb0189033636786f31e11031606287ec819706943e940c5915e030c87b80cb00be0314131813281970184032882b109e207406586ef0d96014417288a88197225c402823d21261f4a064c23d1009031685280f903a9030e03c88ae818303045e390a50c0e0ab47b6826102220ca421540c18182030c06287870dee1df4365826114762aac84482dd0592079c55582e50eca2f12062c6150c322eac23d8e93107d030e7b680c30c2a04445d540c38f0e1bdc0608a3b13ae2aac11e81f9129503060fa8b38817f098c1a140bb8936123c510406f85e20c62036c06d00de027c0508ccc804300840128134811b02ec1328379011902ee620826506fe023205ac0ef074d029645d88b71192029446240b397ea3932058ca1916da08fc85a40af8ca638c2052c2430dc502466248d9503be3622046c265188e0df46d4408389ea110203ec25d045e0a4a03cc571000d0156275805480a30b5c028407788f6020a03ac49b0afd01ae24b81ea80b3120415b4011883a004202bc59520c101562cc83c080a70a241b840518b2e3efa023c6150efa1e0c36582fd008b1d94047868a80831e3c0dd8244807b1e7c521403982521122017c263005e09cc2368f250aea067c806402f805e052c13180391ced00be01c805d005e098c0038271007a0a7401d86b91b1e318c6a8812512ad00f638688430ae900e602e800704c63c9401c803d008a09c40cf8041085217dc30a85751cc247843be82830b0e1b2c5b681ef05c501161388f25033e017413185751cc20a0c50c40419e4a09441b7403d8072017407682631e4a09c40cf85f10bee18542ba8e6123c21df430482e905061e3c36f80fb01f22d744708a77038233da01cc0070d720174017803912222c8450a804f04e2318a01cca4504c63c94138819f000e1ae40178bf517ee01742ba8e6123c20ba4141878f01f20efa019c26307f609e2017c00704a9)) (q (ReplayFast.packedGroup 6 0x2a43af84f30c52203400b8ab1023e2e02054c82b21462062051ca870ebd014601f80910c22192431d403f8fca00fc54380a9009a159472a80711ac600ec00b803300a21df4365821901462cf2054c03f015a008c05440ad9ea62062054c7e5150e011405480ad01161df2056c033006a02ae2b28018815302a43be80330c2a17f40b640a98c5e2a1c0559189152e2e840548ba4815718bc543898113b6277c054c23f0536023c41c403f81521f9401e85ab002e00fc028cab1156a0a6c555403f815201340c4803d175601445bf80330efa1f9402285f3015600fc5c0808316f502ae59e879d087642ca01fc7e5002e02a4019877d0d96047c0268189007a02d41b5805116fe1e0c17e851f008a12142e6822707fa0fc41db803f05ae028a01fc209007e0e72054c4ed1f5e00ea053c9df17622e94447895481472cec14d803d1671020e2ce830280a312d47f54049892618643c2874d0d221df436f84e50af2069c078915f111e0af409c816b085a0f4c024818f08220ce4287873f0df501160288083008a428c2f98761147e27d44b5859300960b6c2ac877d0bfa00cc4ff4045809a028c02289ff0bfa020c02886150efa1e0c38e82fd014e27d450f81cf0b3616141c783bd013625aa053c51f087d01164fa8083006607d43be8783142e1b2c17e8045014715bc521409ba1460c7c43680c48107020c028851f0fc60f2401187b50e5627d450f859915ea128446d40839412020c4b5887b0792014428f8109145227d42498af50b2e166452182bf143d020e0a987b50792020c52180918ade0132041c083011f15940264083947601442fc85590b2e27d203ac56f0031014603a8a370fca020c01d8a17011e17e4028408f809a159451d4083942e1f945218083007a28ea041c5f900661e0c17e89f500a21f8451f407580ea1f9451b4075946e020c0268a4311b6028c4fa8a290b2e126c30c877d06ea25ac16d80748107013404784b5100e020a047c8db017618643be86df11b628bc514888f1ac625aa046c3651cba4632045c5f30ebe17642f08629101a437c20c8950810b0c7c013407b866a0012016c275005a2f1a03bce8f1ae101ae073838d00090136009801880833fbc18740238d4a338c0d5401980f618440208249009a158400c8007000a0acc01140198fca001412e829304b63f9c1ad82630b0a022c2e88fdb04e201747db80770031015640c8064809b01541a9807b0c22001412485750046095c2a8811a808301ec0208353009a098c19b83a50ff9010603583530c2201ec020857480d701ec308833101090156308846c80a3290c02389f4809b001c002804d00860b942b087e506ba00d4028877d0f0a1e1c38e874d0dee015404685990d3a2a92026c007000a01ac17285610fca20648349087078618543be871d00aa01341e589c1011b2de450f88031515013600388191452013454b4055964e2cac53989ab166e0cd41fb805480d701ec1a980070c2200142ba80170d8e1a3430a878305fa01ac5939197167901ae30a877d0dbe02340358ba4811b18543c182fd008e0b142e6406b956a2e1416b806a80d3004c034407d87f20012029d0290631009601480128017255c002801300ba013c69782fb18dd0016002856300a500165b1808f011a014c2b68b6d004a2a04120859705ae0c14005853f020e286412a801304c6001456481db00fa11d40e48beb0166181414e84351b2e17c46a38541081a09da047c0530ada2db40128a8104820b5c57c8a190dc6004c564408d80a615b45b680251502090416b8305001614fc08385b9044a286421a825517f1002e29f801314322b240e4801309be014c00584750c763f8c311810916c23a4c369405380a6001c84f407b800e004c01d405380262dbc029848c80cb1214047844a80a72dbc00380131432014c5308abb0bfa01945b683031e2a166c3be85870d960b8a032c013000e014c55d8a190ac2092458d81c900c9014e5b78a190026014c5b687e5066215840268a8080a7004c5408ac90bfa011a028c49723bd000e001849315210136843823d00a241340268787131e02a4571405196c62ed44eb849d2081013685e8f0b209900d6019803480870d5c2cc80428067186401980b4807b15940094033806600f4051804c8087165c5c2403d807a186430a85f9008500ce02880330c320d6449640518c2a17e441f861880872ed4250894a807b15940264033850a186200fc0511e55006e6828956802f00f47918a73048627d2009c013002e01345ae80331246001c00d8e410f0e1bdc02180b50bf60ab450c810b003e130c0fb8053066211845408f091b1a15345774053820e1f1c3248fbd0f85007e0098017009a2d7400d85fb008600cc1568261000e007c30587e516da02c43e385390b3601ec2af822907e639841f7849e802701340038043003600cc1568017005e1f9405a8107214607bc00987f70789006e01982ad0035013600b88670221010e02d8033055a0134017826100a6182c894918d038a17c402184d31a01014e02680330436005c5ae82ad005e248c130800700a6007c12e80c106621b9c26184611b1236b46a18545089a36cc6d885b30801013600b803312460ab450c8007009a017402d8b5d011a15d400f833106961b9c261846101210236130860b10da122202dc2611989) (ReplayFast.packedGroup 6 0x2fc0b0800c8133006c01d409780ce02ac045875f0dde00dc0168048810b008c2b2802e8047098c79286c7002a000c3f28f25022202540258049001e003411e80af1e1100862c980028037027c050802900460084236805d003500860118fdb0052028404f845f0042025c7cc80a8804311b40108114804700a40508023066209bc3f28099013e104c21c91db000e02f2011c02301fa0284014809f06d2021400380c6817b0acc0078d991b3602f4063c2b3001e3672053c029000d026604c809f0052029c003826f0539029e01480a1014d02660508029086e09c402e8098814f09c4003800b009502862568fdb0c0a104c0ac409f804a02762b88012812718dc04d40898aca029a03fc07d0b99014616b8048803b052c27980510126027404f80a1003a358c1ef405189e618ec0448d6300a2093c03f8423004d01fe279824f09ae136c299839f02ee05d4897807f028e009c87280d908f20266070809a80a313cc0288b7d09b5014604480c71ac613cc5be84d7028605dc06582cf00a20c4c04c839b00fd032e6eb8e8107360b9c18040c789e6144c26b8ddb0bde0e8c73b408989e618ec85180c701120e8c6ed83ed0b09031e8ac91a70599022627990a3049e05dc0ba81470626009c16790eb01b2122c383819d0136031c06e845901120382028c2cf059a06747fe404d809a014412180348193072400640c58006165c02340c3873e1ff2060c56d009500161c08004817b0db400240bb86f6001205cc37d0009013e0278004816f126400240b587fe0012059c341000900a62b880288163004c03140ad81e2026a055c0ad004602aa056c03709d60112055c03709d200ea054c00508da0a0a053c065212d00b60fc809a8003000401640a380020e0a012c0010049002e000800a80530004014401b8002006a04dc00112ad003e000800e812b00045e34091800210f2047c00105d9022e00081d2810b00040eb4083800209ea03ac0010319019e00086b880cb00041f04063800234ba02cc0012011015e000909480ab000456c405180022c92026c0011705012e0008a448093000459f404780022f32022c001170d010e0008b14808300045d9403f80022f0201dc001174d00de00089e0806b000450e40338002289a00fc001174500660008bca801b00045764003956e00060068001000618441d782f910da00041d28084801b026c000c00310da0034026801f039600ec0be8037003202440478001022200d412a8bab010200cc3be86df1032005c5458a9d11ce2a5c3e18d55105a0ed45ec403b806e023c00080910006007c01a80330f060bf43be86cb00aa011201bc091000600044368111003e01340e580330efa1b7c053403583ea0aac32381a105e20c6a00fc08f00060004048801f03ea0aac0d0911300dd007e048800d000602044368001022200cc3978261009a17cc12a80191032005c834864d091218ac5fb8bd9052208040f282c708a100660488043001b39f40014001811e421c0268003001a000455f8a53008e0062000c00d011e421c001804500021f9400b801f16722aac0238bc4803f0724786904c8003003404781db1032023c84380450c220acc8b7800103922ce45558bb5129608f42508d6c801b16ac047804d008a00344eb8981131e0724033856f13bd0036001804d011e01140068a53006a0b6c3be87830d960bf403280198ade2baa006c08f009a011400688f112960724033856f12a90036182808f210e01340228611001a057c309877d0076072400c8aa500ce15bc5df4019808a023c84386130f061b040e481e103c602f401b87850e9a1dec36d87550efa1b7c0ed804d06d617cc2bc82bd07a600640338237007e007c081819104fd00fe1d48081007d0066026836b00322a5a01fc3b100e62f5a01dc04d06d6023c02285f317362aac5da80f1012a0ec4024400d811e000c0ed804d008a184447a856f004600d43c182fd007600345e28aab176a015c5bd403b84e209b432a90f88033069c25084e503920124078915f085a05ac1d985e30bce040c0e881e10bfe1d141404003811e000c3f18019007607d400c8003007600fc02682ab22b6048c1ed80630081006600187e300060064055803b0c22012c3f7812301721a9413785d70c1e2dc2025c0ab0006006430881230c1e098c3804003811e000c01f8109009644ac02c80750e72014202cc04b000600fc022908700ea020c55880591569020e89590870212020c58882d3150e1f0a041d0870212164c02c826b05a62c4a028c71904d5012e001803f021201148518051006a1df4397808b0c62012c05488748097428c31880350efa17cc02580350e5e428c041408b821217cc05190a3021218b4045404b93be2efc0258ab481532ac42f9851b13b5020e84385f300b22aac28d89d680b3020c18a405180ea000e01f8611012200cc3be8109007617cc02682610556456c2b280ed0b7207d4895834500062a1c3af8051015213cc0a28cc5104a12fc0cf8e171bbe113c113816f00b233640fe8a9c8153184447282d3062d014601d915b00060aac27f83c705de0dba001c03b009a0aac2b281f52256456c076803f012200cc3be86df021217cc16a875f150a20540018a91085a103433f84f10372044c06d80d900c605e201dc051012213c426f803b00661df436585f3150a))) (q (q (ReplayFast.packedGroup 5 0x18ec2f884330e95000e131800700260a740008263000601a430e805d00d6106c00880d08007000402e8007002602fc2b6825501c2236c01c902718c602e46f4400180161f94006800100520094001801b0566091c004400b800200a4012800300ce095401782b300160cfa006c7e30001002e00180b08013000c000801b09860262001c0a7000300ec2fa804b0006003c00580010136002402084850ed61b7c4478037003a0062004c001007617d40258003001e002c2218023007e0052000c001000e15942cd8009001a012c001800b0b8a025403281c90b0e079c00f804305a608fc0f084710895007e0058001003a025a004c0090b3600041558007001617142b281f500ca161c0d0822b00a5002600082ab000e002c2e2800920f615940fa8477205237842c38058803301d400a400980020aac025800b000608fc0048dee802b017c021400980020aac025800b000608fc00385c50aca02240fa822d00de0022007c00102123d4c01d84e70089002e02380150003003c023803b000200dc02485f5000202ac007802105b202b4005809104aa019c00c804b098e00c41388be280330b74680813b000202ac02080850135002e01080750b7e1bbc025824300590006005801900920084000803b008a000c120805109ce17d4279801d00ea01843c986d10e6a0824038817b013603b467b805b00810066007800b000200840138019007a02540328067003e0e3c3ac4027801e0004036911f01360dbc013806704aa1d2413882950241007e7c6856a8017003c02340018002007402140018092003402a805704be0b4415a810900c6003c04d82b3001600d402680008017026c084800f09ce007c01982430003002c000807706b2020a02bc2b505f6018c007802105662fec033919a80ab003c03380030a6e196c00c81e7010d00fe03a80230081003e00781c30006015402b80490212008401d804b007e17d404940559cfa003e1d7808b009600840228049000600ec01b807301021f940078f090dde2f548c44021804216640014021808a015401180c30041015602a80218042006202ac09f008e1f942b784bb08fa01542b78013000e02fc2b080c1012a097404680c91ba902362b7808e80ab1f942b784bb08fa06540468013000e1584031824901820bec04a8dcb1c4207240598054813f171406240058166001204cc00f1b3d02160b3888e8047007400d8023010a0244023809784c607d40ee8095009600ec01b8003001a08fc00081c9013603c404b83110b560b2c051857319fd025e13181f503ba09c46884091804602140338255013217d404880c5012d024604a804b0122) (ReplayFast.packedGroup 4 0xb60068f1c805300348e040278c420002012c00d1655008e006891280431894000401f801a2afa00ec00d1679006e0068b3a802f003412a4005801a000450b8005146e236c0d7856d148627d40de86f50e9a005c3f18a29021212547e385710169005e000800d142e001451b88db035e15b452189f5037a1bbc2cb82d704aa005c4b584e517ce0a2a002c0010ae200040028a2909ea3f8a002c00d0002158c51d856d1486006c50f8a170bea139c002876103da0a1c4fa40058002003400d8a1f00f6139c002856d148601f42ca8a17003a0e3c1dd87210ee638dc4fa401d8002158c2b682bb0a690016000801b143e11ec25884b9096e236c5178a2909ce01ec24187330e2215b4521807d000a158c51d401b8002435c27b8001001218fc23a4019816e320a005c59500fd0026000809d00120054003805d001500562b88000800f001c00182fa802715b4000400980020b740048641063500260048011813a0002004c00108ce0022007c56300010026000800f1e3a42040048571009d0026000856d001e420412a91d90012318a007c0010ae2000a006c0790001002e6378dfb017637f2004c23f0f2d000e00080030c4a3f4c30f8f25001211fc005863b09f2037c25e400b8002000c131861b0be10026001800104c618947e9861b0c3e)) (q (ReplayFast.packedGroup 3 0x2e0088007000600bc00985c5000a00b40278021016e002402e85b90036167464e4007800e008c00180071206004c002824305a21dfc37982fd001624ac00985c5001e000c003890305a2001400c85f50c560044013800d09d2365c47840198062001e003805d002617140048005009e00640128243002e3192009c01d002600aa00ec007000601740088013000a0074004801912a900860108028804f009c725402580420092018c021126d00ae0108ba4803f072400f401da1e20072000c04f000100860048fea8033013c00c400980420022003c011000d009e0138008800300ac000400d801a0292017c00d15c9) (ReplayFast.packedGroup 1 0x54008805d0006004c2e28005000e008401680b70012090c00b8000801300140088003000e00b40278021016e002402e800f005e002c124801f18b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27366 : (runProg 6 (evenMask 217) (s27366,get4 s27366 0) p27366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h109 h114 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u114 (R u90 (R u82 Z899 82) 90) 114)
  have u86 := (R u114 (R u90 (R u82 Z908 82) 90) 114)
  have u66 := (R u114 (R u90 (R u82 Z910 82) 90) 114)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u113 := (R u116 (R u114 (R u82 Z2590 82) 114) 116)
  have u118 := (R u116 (R u114 (R u82 Z2599 82) 114) 116)
  have u98 := (R u116 (R u114 (R u82 Z2602 82) 114) 116)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4178 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1098 u18 18),(R Z5102 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2048,(R Z6675 u104 104),Z2048,Z2048⟩,⟨(R u57 Z3034 57),(R (R Z7741 u28 28) u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z4588 u63 63) u127 127),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R Z1363 u28 28),(R (R (R Z5257 u63 63) u86 86) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,(R Z6851 u104 104),Z2245,Z2245⟩,Z3413⟩,⟨⟨Z493,(R Z4822 u76 76),Z493,Z493⟩,⟨(R Z1604 u127 127),Z5548,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2401,(R Z7070 u80 80),Z2401,Z2401⟩,Z3641⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4936 u63 63) u86 86) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1839 u52 52),(R (R Z5749 u63 63) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2744,(R Z7412 u80 80),Z2744,Z2744⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1158 71),(R Z5148 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6751,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u116 Z3115 116),Z7778,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4718 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,(R Z5295 u86 86),Z1389,Z1389⟩,⟨Z2261,Z6884,Z2261,Z2261⟩,Z3454⟩,⟨⟨Z548,(R Z4847 u76 76),Z548,Z548⟩,⟨Z1659,Z5596,Z1659,Z1659⟩,⟨Z2459,(R Z7133 u28 28),Z2459,Z2459⟩,Z3677⟩,⟨⟨Z764,Z4984,Z764,Z764⟩,⟨(R u109 Z1908 109),(R (R Z5785 u63 63) u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2829,(R (R Z7450 u28 28) u80 80),Z2829,Z2829⟩,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4420 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1197,(R Z5190 u84 84),Z1197,Z1197⟩,⟨(R (R Z2188 u98 98) u122 122),(R (R Z6785 u80 80) u98 98),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z342 7),(R Z4741 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1484,Z5443,Z1484,Z1484⟩,⟨(R Z2292 u76 76),Z6919,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3512⟩,⟨⟨(R Z625 u45 45),(R Z4884 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1773,Z5653,Z1773,Z1773⟩,⟨Z2625,(R Z7195 u80 80),Z2625,Z2625⟩,Z3753⟩,⟨⟨Z919,(R (R Z5011 u63 63) u127 127),Z919,Z919⟩,⟨Z1950,(R (R Z5852 u63 63) u127 127),Z1950,Z1950⟩,⟨(R Z2876 u127 127),(R Z7591 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4509 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5235 u86 86),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2225,Z6825,Z2225,Z2225⟩,Z3353⟩,⟨⟨(R u65 Z424 65),(R (R Z4772 u76 76) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1555,Z5492,Z1555,Z1555⟩,⟨(R u62 Z2360 62),(R Z7017 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3591⟩,⟨⟨Z665,(R Z4909 u84 84),Z665,Z665⟩,⟨Z1813,(R (R Z5692 u63 63) u127 127),Z1813,Z1813⟩,⟨(R u116 (R u114 Z2693 114) 116),(R Z7265 u98 98),(R u116 (R u114 Z2693 114) 116),(R u116 (R u114 Z2693 114) 116)⟩,Z3820⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5056 u63 63) u127 127),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z6099,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),(R Z7651 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4196 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1102 u18 18),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2055,Z6727,Z2055,Z2055⟩,⟨(R u121 Z3058 121),(R (R Z7747 u28 28) u98 98),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4614,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1369,(R Z5266 u86 86),Z1369,Z1369⟩,⟨Z2249,(R (R Z6858 u98 98) u104 104),Z2249,Z2249⟩,Z3425⟩,⟨⟨Z514,(R Z4829 u76 76),Z514,Z514⟩,⟨(R (R Z1628 u28 28) u64 64),Z5569,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2423 u45 45),(R (R Z7074 u80 80) u98 98),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3647⟩,⟨⟨(R u7 Z719 7),Z4959,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1854 116),Z5754,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7419 u80 80),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4332,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2154,(R Z6756 u98 98),Z2154,Z2154⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7823 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4727 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,(R Z5304 u86 86),Z1393,Z1393⟩,⟨Z2269,Z6889,Z2269,Z2269⟩,Z3470⟩,⟨⟨Z555,(R Z4856 u76 76),Z555,Z555⟩,⟨(R u1 Z1674 1),Z5614,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2472,(R Z7148 u98 98),Z2472,Z2472⟩,Z3692⟩,⟨⟨Z774,Z4989,Z774,Z774⟩,⟨Z1924,Z5800,Z1924,Z1924⟩,⟨Z2848,(R (R (R Z7463 u80 80) u98 98) u104 104),Z2848,Z2848⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z155,Z4450,Z155,Z155⟩,⟨Z1205,(R Z5211 u86 86),Z1205,Z1205⟩,⟨Z2198,(R Z6789 u80 80),Z2198,Z2198⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z363 71),(R Z4748 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5453 u63 63) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u109 Z2325 109),(R Z6934 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3524⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨(R Z2634 u52 52),(R Z7217 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3759⟩,⟨⟨Z926,(R (R Z5020 u63 63) u127 127),Z926,Z926⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z5870 u63 63) u127 127),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7596 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4516,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5240 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z6832,Z2233,Z2233⟩,Z3372⟩,⟨⟨(R u65 Z431 65),(R (R Z4777 u76 76) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1577 u63 63),Z5506,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2367 62),(R Z7043 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3611⟩,⟨⟨Z676,(R Z4918 u84 84),Z676,Z676⟩,⟨Z1817,(R (R Z5704 u63 63) u127 127),Z1817,Z1817⟩,⟨(R u116 Z2698 116),Z7275,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3825⟩,⟨⟨Z1032,(R (R Z5062 u84 84) u86 86),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R Z6307 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),(R (R Z7689 u28 28) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4211 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1137 7),(R Z5122 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),Z6737,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,(R Z7753 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),Z4663,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1374,(R Z5273 u86 86),Z1374,Z1374⟩,⟨Z2253,(R Z6864 u104 104),Z2253,Z2253⟩,Z3437⟩,⟨⟨Z519,(R Z4836 u76 76),Z519,Z519⟩,⟨Z1637,(R (R Z5583 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u109 Z2428 109),Z7096,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3656⟩,⟨⟨(R u7 Z725 7),Z4966,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1893 u45 45),(R (R Z5760 u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u62 Z2780 62),(R Z7437 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4350,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),(R Z5174 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,Z6761,Z2162,Z2162⟩,(R u62 Z3183 62)⟩,⟨⟨Z334,(R (R Z4732 u63 63) u127 127),Z334,Z334⟩,⟨(R u90 Z1433 90),(R (R (R Z5309 u63 63) u86 86) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2274,(R Z6893 u98 98),Z2274,Z2274⟩,Z3498⟩,⟨⟨Z564,(R Z4863 u76 76),Z564,Z564⟩,⟨(R u65 Z1703 65),Z5633,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,Z7167,Z2481,Z2481⟩,Z3710⟩,⟨⟨Z779,Z4995,Z779,Z779⟩,⟨Z1935,(R (R Z5815 u63 63) u127 127),Z1935,Z1935⟩,⟨Z2852,(R Z7483 u80 80),Z2852,Z2852⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨Z162,Z4474,Z162,Z162⟩,⟨Z1228,(R Z5219 u86 86),Z1228,Z1228⟩,⟨Z2212,(R Z6808 u28 28),Z2212,Z2212⟩,Z3328⟩,⟨⟨(R u1 Z389 1),(R (R Z4754 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1504 62),Z5468,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u109 Z2336 109),(R Z6961 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3534⟩,⟨⟨Z646,(R (R (R Z4900 u63 63) u76 76) u127 127),Z646,Z646⟩,⟨Z1792,Z5668,Z1792,Z1792⟩,⟨(R u116 Z2645 116),(R Z7238 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3764⟩,⟨⟨Z940,Z5039,Z940,Z940⟩,⟨(R u7 Z1984 7),Z6031,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2911 116),(R Z7608 u98 98),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z4551 u63 63) u127 127),Z247,Z247⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5245 u86 86),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2237,(R (R Z6840 u28 28) u98 98),Z2237,Z2237⟩,Z3378⟩,⟨⟨Z453,(R (R (R (R Z4783 u63 63) u76 76) u86 86) u127 127),Z453,Z453⟩,⟨Z1584,Z5516,Z1584,Z1584⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7049,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3616⟩,⟨⟨Z696,(R Z4924 u86 86),Z696,Z696⟩,⟨Z1822,Z5710,Z1822,Z1822⟩,⟨(R u116 (R u114 Z2706 114) 116),(R Z7294 u80 80),(R u116 (R u114 Z2706 114) 116),(R u116 (R u114 Z2706 114) 116)⟩,Z3830⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z5069 u84 84) u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2033,(R Z6411 u28 28),Z2033,Z2033⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7705 u98 98),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,(R (R Z4121 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4246 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z6743 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7767 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4698,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,(R Z5282 u86 86),Z1384,Z1384⟩,⟨Z2257,(R Z6874 u104 104),Z2257,Z2257⟩,Z3445⟩,⟨⟨(R Z543 u76 76),(R Z4840 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5591,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u109 Z2438 109),Z7104,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3670⟩,⟨⟨(R u71 Z748 71),Z4976,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u109 Z1899 109),(R (R Z5773 u63 63) u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u62 Z2792 62),(R (R (R Z7445 u28 28) u80 80) u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4366 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1187,(R Z5183 u84 84),Z1187,Z1187⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z6780 u80 80),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z338 7),(R Z4737 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,(R (R Z5430 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2285,Z6897,Z2285,Z2285⟩,Z3505⟩,⟨⟨(R Z572 u28 28),(R Z4869 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1735 u50 50),(R (R Z5646 u63 63) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z7189 u80 80),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3716⟩,⟨⟨(R u1 Z823 1),Z5000,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1940,Z5848,Z1940,Z1940⟩,⟨(R Z2872 u127 127),Z7581,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4486,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R Z1233 u84 84),(R Z5230 u86 86),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2221,(R Z6813 u104 104),Z2221,Z2221⟩,Z3339⟩,⟨⟨(R u65 Z415 65),(R (R Z4765 u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1516 62),Z5479,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6997 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3550⟩,⟨⟨Z656,(R (R Z4904 u84 84) u86 86),Z656,Z656⟩,⟨Z1799,Z5676,Z1799,Z1799⟩,⟨Z2656,(R (R Z7252 u28 28) u104 104),Z2656,Z2656⟩,Z3803⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5051,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u7 Z1992 7),Z6059,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2938 57),(R Z7623 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4068⟩⟩,⟨⟨⟨Z288,Z4576,Z288,Z288⟩,⟨Z1355,(R Z5253 u86 86),Z1355,Z1355⟩,⟨Z2241,(R Z6845 u28 28),Z2241,Z2241⟩,Z3385⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1600,(R (R Z5531 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u126 Z2390 126),Z7056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3620⟩,⟨⟨(R Z703 u94 94),(R Z4930 u86 86),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1829,(R (R Z5737 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2729,(R Z7303 u80 80),Z2729,Z2729⟩,Z3854⟩,⟨⟨Z1078,(R Z5095 u84 84),Z1078,Z1078⟩,⟨Z2042,Z6529,Z2042,Z2042⟩,⟨(R u57 Z3020 57),(R Z7723 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1099 u18 18),(R Z5110 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2049,Z6713,Z2049,Z2049⟩,⟨(R u121 Z3046 121),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4594,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1364 u28 28),(R Z5258 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2246,Z6852,Z2246,Z2246⟩,Z3415⟩,⟨⟨Z499,(R (R (R Z4825 u63 63) u76 76) u127 127),Z499,Z499⟩,⟨(R Z1605 u127 127),Z5549,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2406,(R Z7071 u80 80),Z2406,Z2406⟩,Z3642⟩,⟨⟨(R u7 Z713 7),Z4953,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1844 u52 52),Z5750,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2761,(R (R Z7413 u28 28) u80 80),Z2761,Z2761⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),(R Z5150 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6753,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3116,(R (R Z7798 u98 98) u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4719 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1390,(R Z5296 u86 86),Z1390,Z1390⟩,⟨Z2262,Z6885,Z2262,Z2262⟩,Z3456⟩,⟨⟨Z550,(R (R (R Z4848 u63 63) u76 76) u127 127),Z550,Z550⟩,⟨(R u1 Z1663 1),(R (R Z5597 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z7141,Z2461,Z2461⟩,Z3689⟩,⟨⟨Z765,Z4986,Z765,Z765⟩,⟨(R u109 Z1911 109),Z5786,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2832,(R (R Z7452 u28 28) u80 80),Z2832,Z2832⟩,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1200,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1200,Z1200⟩,⟨Z2189,(R Z6786 u80 80),Z2189,Z2189⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z343 7),(R Z4742 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1485,Z5445,Z1485,Z1485⟩,⟨(R Z2293 u76 76),Z6920,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3515⟩,⟨⟨Z628,(R Z4885 u76 76),Z628,Z628⟩,⟨Z1779,Z5656,Z1779,Z1779⟩,⟨Z2629,(R Z7198 u80 80),Z2629,Z2629⟩,Z3754⟩,⟨⟨Z921,Z5014,Z921,Z921⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5863,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R Z2877 u127 127),(R (R Z7592 u28 28) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4510 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5236 u86 86),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2226,(R Z6829 u28 28),Z2226,Z2226⟩,Z3355⟩,⟨⟨(R u65 Z427 65),(R (R Z4773 u76 76) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1558,(R (R Z5493 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u62 Z2362 62),Z7037,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3606⟩,⟨⟨Z666,(R Z4910 u84 84),Z666,Z666⟩,⟨Z1814,(R (R Z5701 u63 63) u127 127),Z1814,Z1814⟩,⟨(R u116 (R u114 Z2694 114) 116),(R (R Z7267 u98 98) u104 104),(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩,Z3821⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5058 u84 84) u86 86),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z6127,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z7659,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4204 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,(R Z5116 u84 84),Z1129,Z1129⟩,⟨Z2056,Z6731,Z2056,Z2056⟩,⟨(R u121 Z3059 121),(R (R Z7749 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4618 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1370,(R (R (R Z5267 u63 63) u86 86) u127 127),Z1370,Z1370⟩,⟨Z2250,(R Z6859 u98 98),Z2250,Z2250⟩,Z3427⟩,⟨⟨Z515,(R Z4831 u76 76),Z515,Z515⟩,⟨(R (R Z1629 u28 28) u64 64),Z5570,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z7075 u80 80),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3649⟩,⟨⟨(R u7 Z720 7),Z4963,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1864 116),Z5757,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),(R Z7420 u80 80),(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4334,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1169 71),(R Z5162 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,Z6757,Z2157,Z2157⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7824 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4728 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1421 90),(R (R (R Z5306 u63 63) u86 86) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2270,Z6890,Z2270,Z2270⟩,Z3471⟩,⟨⟨Z557,(R (R (R Z4858 u63 63) u76 76) u127 127),Z557,Z557⟩,⟨(R u1 Z1675 1),(R (R Z5616 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2475 u64 64),(R Z7153 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3694⟩,⟨⟨Z775,(R (R Z4990 u63 63) u127 127),Z775,Z775⟩,⟨Z1925,(R (R Z5810 u63 63) u127 127),Z1925,Z1925⟩,⟨(R Z2849 u63 63),(R (R Z7464 u80 80) u98 98),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z158,Z4452,Z158,Z158⟩,⟨Z1206,(R Z5212 u86 86),Z1206,Z1206⟩,⟨Z2200,(R Z6790 u80 80),Z2200,Z2200⟩,Z3318⟩,⟨⟨(R u71 Z366 71),(R Z4749 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5454,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u109 Z2330 109),(R (R Z6936 u28 28) u80 80),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3528⟩,⟨⟨(R u109 Z635 109),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1789,(R (R Z5662 u63 63) u127 127),Z1789,Z1789⟩,⟨(R Z2635 u52 52),(R Z7222 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3760⟩,⟨⟨Z932,Z5022,Z932,Z932⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R Z5871 u63 63) u127 127),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7601,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4528,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5242 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,(R Z6834 u104 104),Z2234,Z2234⟩,Z3373⟩,⟨⟨Z436,(R (R Z4780 u76 76) u86 86),Z436,Z436⟩,⟨Z1580,(R (R Z5507 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u62 Z2368 62),(R Z7045 u98 98),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3613⟩,⟨⟨Z677,(R (R (R Z4920 u63 63) u84 84) u127 127),Z677,Z677⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨(R u116 Z2700 116),(R Z7283 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3827⟩,⟨⟨Z1044,(R (R Z5064 u84 84) u86 86),Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z6405,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R Z7690 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4239 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1139 7),(R Z5124 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z6738 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7759 u28 28) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4666,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,(R Z5274 u86 86),Z1375,Z1375⟩,⟨Z2254,Z6865,Z2254,Z2254⟩,Z3439⟩,⟨⟨Z535,(R (R (R Z4837 u63 63) u76 76) u127 127),Z535,Z535⟩,⟨Z1639,(R (R Z5585 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u109 Z2429 109),(R Z7097 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3661⟩,⟨⟨(R u71 Z742 71),Z4967,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,Z5769,Z1894,Z1894⟩,⟨(R u62 Z2781 62),(R (R Z7439 u80 80) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4356,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),(R Z5175 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2163,(R Z6764 u80 80),Z2163,Z2163⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z335 7),(R (R Z4733 u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5310 u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2276,Z6894,Z2276,Z2276⟩,Z3500⟩,⟨⟨(R Z569 u28 28),(R Z4864 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1706 u98 98) u113 113),Z5634,(R (R Z1706 u98 98) u113 113),(R (R Z1706 u98 98) u113 113)⟩,⟨Z2486,(R Z7173 u80 80),Z2486,Z2486⟩,Z3712⟩,⟨⟨Z780,Z4997,Z780,Z780⟩,⟨Z1936,(R (R Z5816 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2854,(R Z7485 u80 80),Z2854,Z2854⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z163,Z4477,Z163,Z163⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R (R Z5221 u63 63) u86 86) u127 127),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2217,(R Z6810 u98 98),Z2217,Z2217⟩,Z3333⟩,⟨⟨(R u1 Z392 1),(R (R Z4755 u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1509 62),Z5470,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2339 109),Z6967,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3545⟩,⟨⟨Z652,(R Z4901 u76 76),Z652,Z652⟩,⟨Z1793,Z5670,Z1793,Z1793⟩,⟨(R u116 Z2646 116),(R Z7248 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3784⟩,⟨⟨Z942,Z5040,Z942,Z942⟩,⟨(R u7 Z1986 7),Z6039,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2913,(R Z7613 u104 104),Z2913,Z2913⟩,(R (R (R Z4047 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z267,Z4554,Z267,Z267⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5246 u63 63) u86 86) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2238,(R Z6841 u28 28),Z2238,Z2238⟩,Z3380⟩,⟨⟨(R Z461 u26 26),(R Z4802 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1585,Z5518,Z1585,Z1585⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7050,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3617⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4925 u86 86),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1823,(R (R Z5716 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u116 Z2709 116),(R Z7295 u80 80),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3831⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R (R Z5070 u84 84) u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2035,(R Z6431 u104 104),Z2035,Z2035⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7707 u98 98) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4123 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4250 u63 63) u86 86) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1146 7),(R Z5141 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6744,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u116 Z3105 116),(R Z7769 u98 98),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4706 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1385,(R Z5283 u86 86),Z1385,Z1385⟩,⟨Z2258,Z6878,Z2258,Z2258⟩,Z3446⟩,⟨⟨(R Z544 u76 76),(R Z4842 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5593,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u109 Z2440 109),(R Z7108 u28 28),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3671⟩,⟨⟨(R u71 Z749 71),(R (R Z4978 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u109 Z1902 109),(R (R Z5782 u63 63) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2825,(R (R Z7446 u28 28) u80 80),Z2825,Z2825⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4367 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1191,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1191,Z1191⟩,⟨(R Z2185 u122 122),(R Z6782 u80 80),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z339 7),(R Z4738 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1464,Z5431,Z1464,Z1464⟩,⟨Z2289,Z6898,Z2289,Z2289⟩,Z3506⟩,⟨⟨Z599,(R Z4872 u76 76),Z599,Z599⟩,⟨(R Z1736 u50 50),(R (R Z5649 u63 63) u127 127),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z7191 u80 80),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3729⟩,⟨⟨(R u1 Z825 1),(R (R Z5001 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1945,(R (R Z5849 u63 63) u127 127),Z1945,Z1945⟩,⟨(R Z2873 u127 127),(R Z7588 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4494,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z5231 u86 86),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2222,Z6814,Z2222,Z2222⟩,Z3341⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1520 62),(R (R Z5480 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6998 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3572⟩,⟨⟨Z657,(R Z4906 u84 84),Z657,Z657⟩,⟨Z1802,Z5678,Z1802,Z1802⟩,⟨Z2658,(R Z7253 u28 28),Z2658,Z2658⟩,Z3805⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z5053 u63 63) u127 127),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u7 Z1993 7),Z6067,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z7627,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4072⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z4582,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1358,(R Z5254 u86 86),Z1358,Z1358⟩,⟨Z2242,(R Z6847 u28 28),Z2242,Z2242⟩,Z3386⟩,⟨⟨(R u90 Z476 90),(R Z4814 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1601 u127 127),(R (R Z5541 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2391 126),Z7059,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3632⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4933 u86 86),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1831,(R (R Z5746 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2735,(R Z7322 u28 28),Z2735,Z2735⟩,Z3858⟩,⟨⟨Z1079,(R Z5097 u84 84),Z1079,Z1079⟩,⟨Z2044,(R Z6533 u28 28),Z2044,Z2044⟩,⟨(R u57 Z3021 57),(R (R Z7733 u28 28) u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1100,(R Z5111 u84 84),Z1100,Z1100⟩,⟨Z2052,Z6715,Z2052,Z2052⟩,⟨(R u121 Z3047 121),(R (R Z7744 u28 28) u98 98),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4602,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),(R Z5264 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2247,Z6853,Z2247,Z2247⟩,Z3417⟩,⟨⟨Z503,(R Z4826 u76 76),Z503,Z503⟩,⟨Z1606,(R (R Z5550 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2408,(R (R Z7072 u28 28) u80 80),Z2408,Z2408⟩,Z3644⟩,⟨⟨(R u7 Z714 7),Z4954,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 Z1852 116),(R (R Z5751 u63 63) u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z7416 u80 80),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),(R Z5154 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R Z6754 u28 28),Z2136,Z2136⟩,⟨(R u116 Z3117 116),(R Z7799 u98 98),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4720 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,(R (R (R Z5297 u63 63) u86 86) u127 127),Z1391,Z1391⟩,⟨Z2264,(R Z6886 u80 80),Z2264,Z2264⟩,Z3458⟩,⟨⟨Z551,(R Z4850 u76 76),Z551,Z551⟩,⟨(R u1 Z1666 1),Z5606,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z7145 u98 98),Z2463,Z2463⟩,Z3690⟩,⟨⟨Z770,Z4987,Z770,Z770⟩,⟨(R u109 Z1914 109),(R (R Z5787 u63 63) u127 127),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2837,(R Z7454 u80 80),Z2837,Z2837⟩,(R (R Z3971 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4425,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1202,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1202,Z1202⟩,⟨Z2194,(R Z6787 u80 80),Z2194,Z2194⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z344 7),(R Z4746 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1487,Z5450,Z1487,Z1487⟩,⟨(R Z2294 u76 76),Z6923,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3519⟩,⟨⟨(R u109 Z629 109),(R Z4886 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1782,Z5658,Z1782,Z1782⟩,⟨Z2632,(R Z7199 u80 80),Z2632,Z2632⟩,Z3756⟩,⟨⟨Z922,Z5017,Z922,Z922⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R Z5867 u63 63) u127 127),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨Z2878,(R Z7593 u28 28),Z2878,Z2878⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4511 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5237 u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2230,Z6830,Z2230,Z2230⟩,Z3357⟩,⟨⟨(R u65 Z428 65),(R (R Z4774 u76 76) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1559,(R (R Z5502 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u62 Z2364 62),(R Z7038 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3609⟩,⟨⟨Z667,(R Z4914 u84 84),Z667,Z667⟩,⟨Z1815,Z5702,Z1815,Z1815⟩,⟨(R u116 (R u114 Z2695 114) 116),(R Z7268 u98 98),(R u116 (R u114 Z2695 114) 116),(R u116 (R u114 Z2695 114) 116)⟩,Z3823⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z5059 u84 84) u86 86),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z6245,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R (R Z7662 u98 98) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4206 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1132 7),(R Z5117 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6732,Z2083,Z2083⟩,⟨(R u121 Z3060 121),(R Z7750 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4654,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1372,(R Z5268 u86 86),Z1372,Z1372⟩,⟨Z2251,(R Z6860 u98 98),Z2251,Z2251⟩,Z3428⟩,⟨⟨Z517,(R Z4834 u76 76),Z517,Z517⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5571 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2426 u63 63),(R Z7078 u80 80),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3651⟩,⟨⟨(R u7 Z722 7),Z4964,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5758,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7430 u80 80),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4342,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1171 71),(R Z5163 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,(R Z6759 u104 104),Z2159,Z2159⟩,⟨(R u62 Z3181 62),Z7827,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4730 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1424 90),(R Z5307 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2271,(R Z6891 u28 28),Z2271,Z2271⟩,Z3472⟩,⟨⟨Z559,(R Z4859 u76 76),Z559,Z559⟩,⟨(R u65 Z1698 65),Z5620,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),(R Z7158 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3696⟩,⟨⟨Z776,Z4991,Z776,Z776⟩,⟨Z1928,(R (R Z5813 u63 63) u127 127),Z1928,Z1928⟩,⟨(R Z2850 u63 63),(R Z7470 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z160,(R (R Z4466 u63 63) u127 127),Z160,Z160⟩,⟨Z1207,(R Z5215 u86 86),Z1207,Z1207⟩,⟨Z2207,(R Z6792 u80 80),Z2207,Z2207⟩,Z3319⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5462,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2332 109),(R Z6937 u80 80),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3530⟩,⟨⟨(R u109 Z641 109),(R Z4898 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1790,Z5663,Z1790,Z1790⟩,⟨(R Z2637 u52 52),Z7223,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3762⟩,⟨⟨Z935,Z5027,Z935,Z935⟩,⟨Z1977,(R (R Z5872 u63 63) u127 127),Z1977,Z1977⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7605 u98 98),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4540,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5243 u86 86),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2235,Z6835,Z2235,Z2235⟩,Z3375⟩,⟨⟨Z440,(R (R Z4781 u76 76) u86 86),Z440,Z440⟩,⟨Z1581,(R (R Z5508 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7046,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3614⟩,⟨⟨Z678,(R Z4922 u86 86),Z678,Z678⟩,⟨Z1819,(R (R Z5706 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u116 (R u114 Z2703 114) 116),(R Z7284 u104 104),(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩,Z3828⟩,⟨⟨Z1049,(R (R Z5066 u84 84) u86 86),Z1049,Z1049⟩,⟨(R u71 Z2023 71),Z6407,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z7693 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4240 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),(R Z5125 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6740 u98 98),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7760 u28 28) u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4670 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1377,(R Z5275 u86 86),Z1377,Z1377⟩,⟨Z2255,Z6866,Z2255,Z2255⟩,Z3441⟩,⟨⟨(R Z540 u76 76),(R Z4838 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1641,(R (R Z5586 u63 63) u127 127),Z1641,Z1641⟩,⟨Z2432,(R Z7102 u104 104),Z2432,Z2432⟩,Z3663⟩,⟨⟨(R u71 Z745 71),Z4972,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1895 u45 45),Z5770,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u62 Z2786 62),(R Z7440 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3877⟩⟩,⟨⟨⟨Z88,Z4358,Z88,Z88⟩,⟨Z1182,(R Z5176 u84 84),Z1182,Z1182⟩,⟨Z2166,(R Z6771 u98 98),Z2166,Z2166⟩,(R u62 Z3193 62)⟩,⟨⟨(R u7 Z336 7),(R (R Z4734 u76 76) u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,(R (R (R Z5311 u63 63) u86 86) u127 127),Z1447,Z1447⟩,⟨Z2279,Z6895,Z2279,Z2279⟩,Z3501⟩,⟨⟨(R Z570 u28 28),(R Z4866 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1723,Z5635,Z1723,Z1723⟩,⟨(R (R Z2502 u80 80) u104 104),Z7176,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3713⟩,⟨⟨Z782,Z4998,Z782,Z782⟩,⟨Z1937,(R (R Z5846 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2855,(R Z7568 u28 28),Z2855,Z2855⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z164,Z4478,Z164,Z164⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z5222 u86 86),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2219,Z6811,Z2219,Z2219⟩,Z3335⟩,⟨⟨(R u1 Z398 1),(R (R Z4756 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1510 62),Z5471,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6972 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3546⟩,⟨⟨Z653,(R (R (R Z4902 u63 63) u76 76) u127 127),Z653,Z653⟩,⟨Z1794,(R (R Z5671 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u116 Z2647 116),(R (R Z7249 u28 28) u98 98),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3789⟩,⟨⟨Z943,(R (R Z5041 u63 63) u127 127),Z943,Z943⟩,⟨(R u7 Z1987 7),(R Z6043 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2922 116),Z7614,(R u116 Z2922 116),(R u116 Z2922 116)⟩,Z4062⟩⟩,⟨⟨⟨Z269,Z4562,Z269,Z269⟩,⟨Z1341,(R Z5247 u86 86),Z1341,Z1341⟩,⟨Z2239,(R (R Z6843 u28 28) u104 104),Z2239,Z2239⟩,Z3382⟩,⟨⟨Z462,(R Z4803 u76 76),Z462,Z462⟩,⟨Z1590,(R (R Z5520 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u126 Z2386 126),(R Z7053 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3618⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4926 u86 86),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1825,Z5723,Z1825,Z1825⟩,⟨(R u116 (R Z2717 u84 84) 116),(R (R Z7297 u28 28) u80 80),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3833⟩,⟨⟨(R Z1073 u86 86),(R (R (R (R Z5072 u63 63) u84 84) u86 86) u127 127),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z2038,(R Z6493 u28 28),Z2038,Z2038⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7708 u98 98),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4251 u63 63) u86 86) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1148 7),(R Z5146 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z6745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z3106 116),(R (R Z7771 u98 98) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4707 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1386,(R (R (R Z5284 u63 63) u86 86) u127 127),Z1386,Z1386⟩,⟨Z2259,Z6880,Z2259,Z2259⟩,Z3449⟩,⟨⟨Z545,(R Z4845 u76 76),Z545,Z545⟩,⟨(R (R Z1656 u80 80) u94 94),Z5594,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2452 u127 127),(R Z7118 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3672⟩,⟨⟨(R u71 Z751 71),Z4979,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1903,Z5783,Z1903,Z1903⟩,⟨Z2826,(R (R (R Z7448 u28 28) u80 80) u104 104),Z2826,Z2826⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4368 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,(R Z5187 u84 84),Z1193,Z1193⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z6783 u28 28) u80 80),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z340 7),(R Z4739 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1469,Z5433,Z1469,Z1469⟩,⟨(R Z2290 u76 76),Z6900,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3508⟩,⟨⟨(R Z621 u45 45),(R Z4874 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1738 u50 50),(R (R Z5651 u63 63) u127 127),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u57 Z2518 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3732⟩,⟨⟨(R u1 Z827 1),Z5002,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1948,Z5850,Z1948,Z1948⟩,⟨Z2874,(R (R Z7589 u28 28) u98 98),Z2874,Z2874⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4500,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z1235,(R Z5232 u86 86),Z1235,Z1235⟩,⟨Z2223,Z6815,Z2223,Z2223⟩,Z3351⟩,⟨⟨(R u65 Z421 65),(R (R Z4770 u76 76) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7000 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3579⟩,⟨⟨Z663,(R Z4907 u84 84),Z663,Z663⟩,⟨Z1805,(R (R Z5679 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2659,(R Z7254 u28 28),Z2659,Z2659⟩,Z3808⟩,⟨⟨(R Z968 u84 84),Z5054,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),Z6075,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),(R Z7633 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4074⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4586 u63 63) u127 127),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1360,(R Z5255 u86 86),Z1360,Z1360⟩,⟨Z2243,(R Z6848 u98 98),Z2243,Z2243⟩,Z3388⟩,⟨⟨(R u90 Z485 90),(R Z4816 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1602 u127 127),Z5544,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2393 126),Z7064,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3633⟩,⟨⟨Z705,(R Z4934 u86 86),Z705,Z705⟩,⟨Z1833,Z5747,Z1833,Z1833⟩,⟨Z2740,(R Z7343 u28 28),Z2740,Z2740⟩,Z3859⟩,⟨⟨Z1084,(R Z5100 u84 84),Z1084,Z1084⟩,⟨Z2046,(R Z6557 u28 28),Z2046,Z2046⟩,⟨(R u57 Z3022 57),(R (R Z7736 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4154 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1101 u18 18),(R Z5112 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2053,(R Z6716 u80 80),Z2053,Z2053⟩,⟨(R u121 Z3048 121),(R (R Z7745 u28 28) u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4608,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1366 u28 28),(R Z5265 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2248,(R Z6856 u98 98),Z2248,Z2248⟩,Z3422⟩,⟨⟨Z505,(R Z4828 u76 76),Z505,Z505⟩,⟨Z1614,Z5568,Z1614,Z1614⟩,⟨(R (R Z2422 u45 45) u63 63),(R Z7073 u80 80),(R (R Z2422 u45 45) u63 63),(R (R Z2422 u45 45) u63 63)⟩,Z3645⟩,⟨⟨(R u7 Z716 7),Z4955,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1853,(R (R Z5752 u63 63) u127 127),Z1853,Z1853⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z7418 u80 80) u104 104),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4330,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u71 Z1165 71),(R Z5155 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z6755,Z2151,Z2151⟩,⟨(R Z3120 u122 122),(R (R Z7808 u98 98) u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4726 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,(R Z5303 u86 86),Z1392,Z1392⟩,⟨Z2267,Z6888,Z2267,Z2267⟩,Z3469⟩,⟨⟨Z553,(R Z4852 u76 76),Z553,Z553⟩,⟨(R u1 Z1672 1),(R (R Z5607 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2469,(R (R Z7147 u98 98) u104 104),Z2469,Z2469⟩,Z3691⟩,⟨⟨Z771,Z4988,Z771,Z771⟩,⟨Z1920,(R (R Z5788 u63 63) u127 127),Z1920,Z1920⟩,⟨Z2838,(R (R Z7461 u80 80) u98 98),Z2838,Z2838⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z141,Z4434,Z141,Z141⟩,⟨Z1203,(R Z5210 u86 86),Z1203,Z1203⟩,⟨Z2196,(R (R Z6788 u80 80) u104 104),Z2196,Z2196⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z361 71),(R Z4747 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1490,Z5452,Z1490,Z1490⟩,⟨(R u109 Z2323 109),Z6928,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3521⟩,⟨⟨Z631,(R Z4887 u76 76),Z631,Z631⟩,⟨Z1787,Z5659,Z1787,Z1787⟩,⟨Z2633,Z7216,Z2633,Z2633⟩,Z3757⟩,⟨⟨Z924,Z5019,Z924,Z924⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5868 u63 63) u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2888,(R Z7594 u28 28),Z2888,Z2888⟩,(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4512 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5238 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2232,(R Z6831 u98 98),Z2232,Z2232⟩,Z3359⟩,⟨⟨(R u65 Z430 65),(R (R Z4775 u76 76) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1574,(R (R Z5505 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u62 Z2365 62),Z7042,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3610⟩,⟨⟨Z675,(R Z4917 u84 84),Z675,Z675⟩,⟨Z1816,Z5703,Z1816,Z1816⟩,⟨(R u116 Z2697 116),(R Z7273 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3824⟩,⟨⟨Z1023,(R (R Z5060 u84 84) u86 86),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z6305 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R Z7688 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4208 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1135 7),(R Z5120 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z6733 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3069 u127 127),(R Z7751 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4660,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1373,(R Z5270 u86 86),Z1373,Z1373⟩,⟨Z2252,(R Z6862 u98 98),Z2252,Z2252⟩,Z3430⟩,⟨⟨Z518,(R Z4835 u76 76),Z518,Z518⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5580 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2427 u45 45) u63 63),(R Z7079 u80 80),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3653⟩,⟨⟨(R u7 Z723 7),(R (R Z4965 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨(R u62 Z2774 62),(R (R Z7434 u28 28) u80 80),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4344,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2160,Z6760,Z2160,Z2160⟩,⟨(R u62 Z3182 62),(R Z7843 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4731 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1427,(R Z5308 u86 86),Z1427,Z1427⟩,⟨Z2273,Z6892,Z2273,Z2273⟩,Z3475⟩,⟨⟨Z561,(R Z4861 u76 76),Z561,Z561⟩,⟨(R u65 Z1700 65),Z5622,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2480 u64 64),(R Z7163 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3708⟩,⟨⟨Z777,Z4992,Z777,Z777⟩,⟨Z1931,Z5814,Z1931,Z1931⟩,⟨(R Z2851 u63 63),(R (R Z7479 u80 80) u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z4467 u63 63) u127 127),Z161,Z161⟩,⟨Z1217,(R Z5217 u86 86),Z1217,Z1217⟩,⟨Z2209,Z6807,Z2209,Z2209⟩,Z3326⟩,⟨⟨Z387,(R (R (R Z4751 u76 76) u84 84) u86 86),Z387,Z387⟩,⟨(R (R Z1498 u94 94) u125 125),Z5466,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2334 109),(R Z6942 u80 80),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3531⟩,⟨⟨(R u109 Z644 109),(R Z4899 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1791,Z5665,Z1791,Z1791⟩,⟨(R u116 Z2644 116),Z7224,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3763⟩,⟨⟨Z938,Z5038,Z938,Z938⟩,⟨(R u7 Z1981 7),Z6029,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2909 116),(R (R Z7607 u98 98) u104 104),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R (R (R Z4045 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4550 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5244 u86 86),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2236,(R Z6839 u28 28),Z2236,Z2236⟩,Z3376⟩,⟨⟨Z447,(R (R Z4782 u76 76) u86 86),Z447,Z447⟩,⟨Z1582,Z5509,Z1582,Z1582⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7048 u104 104),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3615⟩,⟨⟨Z683,(R Z4923 u86 86),Z683,Z683⟩,⟨Z1820,(R (R Z5707 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u116 (R u114 Z2704 114) 116),Z7287,(R u116 (R u114 Z2704 114) 116),(R u116 (R u114 Z2704 114) 116)⟩,Z3829⟩,⟨⟨Z1064,(R (R Z5068 u84 84) u86 86),Z1064,Z1064⟩,⟨(R Z2024 u104 104),(R Z6409 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2963 121),(R Z7696 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4244 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6741,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7765 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4671 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1379,(R (R (R Z5276 u63 63) u86 86) u127 127),Z1379,Z1379⟩,⟨Z2256,Z6868,Z2256,Z2256⟩,Z3443⟩,⟨⟨(R Z541 u76 76),(R Z4839 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1650,Z5587,Z1650,Z1650⟩,⟨Z2434,Z7103,Z2434,Z2434⟩,Z3665⟩,⟨⟨(R u71 Z746 71),Z4975,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1897 u45 45),Z5772,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u62 Z2787 62),(R (R Z7444 u28 28) u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4362,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1183,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1183,Z1183⟩,⟨Z2175,Z6772,Z2175,Z2175⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4736 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1455,(R (R (R Z5312 u63 63) u86 86) u127 127),Z1455,Z1455⟩,⟨Z2280,(R Z6896 u104 104),Z2280,Z2280⟩,Z3503⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1734,(R (R Z5637 u63 63) u127 127),Z1734,Z1734⟩,⟨(R (R Z2504 u80 80) u104 104),Z7179,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3715⟩,⟨⟨Z783,Z4999,Z783,Z783⟩,⟨Z1939,Z5847,Z1939,Z1939⟩,⟨Z2864,(R Z7578 u28 28),Z2864,Z2864⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨Z166,Z4485,Z166,Z166⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5223 u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2220,Z6812,Z2220,Z2220⟩,Z3337⟩,⟨⟨(R u1 Z402 1),(R (R Z4761 u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 Z1515 62),(R (R Z5472 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6982 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3547⟩,⟨⟨Z654,(R (R (R Z4903 u63 63) u76 76) u127 127),Z654,Z654⟩,⟨Z1797,Z5673,Z1797,Z1797⟩,⟨(R u116 Z2649 116),(R Z7250 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3801⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z5050 u63 63) u127 127),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u7 Z1990 7),Z6051,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2928 u104 104) u118 118),Z7615,(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩,Z4064⟩⟩,⟨⟨⟨Z270,Z4564,Z270,Z270⟩,⟨Z1353,(R Z5248 u86 86),Z1353,Z1353⟩,⟨Z2240,(R Z6844 u28 28),Z2240,Z2240⟩,Z3384⟩,⟨⟨(R Z464 u26 26),(R Z4809 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1591,Z5530,Z1591,Z1591⟩,⟨(R u126 Z2388 126),Z7055,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3619⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4927 u86 86),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1827,Z5736,Z1827,Z1827⟩,⟨Z2719,(R Z7298 u80 80),Z2719,Z2719⟩,Z3835⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z5092 u84 84),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2041,(R Z6495 u28 28),Z2041,Z2041⟩,⟨Z3018,(R Z7713 u104 104),Z3018,Z3018⟩,(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4252 u63 63) u86 86) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R Z6749 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z3114 116),(R Z7777 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4712,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,(R Z5294 u86 86),Z1388,Z1388⟩,⟨Z2260,Z6882,Z2260,Z2260⟩,Z3452⟩,⟨⟨Z547,(R Z4846 u76 76),Z547,Z547⟩,⟨(R (R Z1658 u80 80) u94 94),Z5595,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2454,Z7124,Z2454,Z2454⟩,Z3675⟩,⟨⟨Z762,Z4982,Z762,Z762⟩,⟨(R u109 Z1905 109),Z5784,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,(R (R Z7449 u28 28) u80 80),Z2828,Z2828⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4418 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1195,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1195,Z1195⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z6784 u80 80),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z341 7),(R Z4740 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1472,(R (R Z5442 u63 63) u127 127),Z1472,Z1472⟩,⟨(R Z2291 u76 76),Z6901,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3510⟩,⟨⟨(R Z623 u45 45),(R (R (R Z4875 u63 63) u76 76) u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1765,(R (R Z5652 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2613,(R Z7193 u80 80),Z2613,Z2613⟩,Z3750⟩,⟨⟨Z917,Z5005,Z917,Z917⟩,⟨Z1949,(R (R Z5851 u63 63) u127 127),Z1949,Z1949⟩,⟨(R Z2875 u127 127),(R Z7590 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨Z194,Z4506,Z194,Z194⟩,⟨(R u57 Z1248 57),(R (R (R Z5234 u63 63) u86 86) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z6817,Z2224,Z2224⟩,Z3352⟩,⟨⟨(R u65 Z422 65),(R (R Z4771 u76 76) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,Z5491,Z1554,Z1554⟩,⟨Z2348,(R Z7009 u98 98),Z2348,Z2348⟩,Z3589⟩,⟨⟨Z664,(R Z4908 u84 84),Z664,Z664⟩,⟨Z1808,Z5691,Z1808,Z1808⟩,⟨(R Z2665 u113 113),(R Z7256 u28 28),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3818⟩,⟨⟨Z976,(R (R Z5055 u63 63) u127 127),Z976,Z976⟩,⟨(R u7 Z1996 7),Z6087,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),(R Z7648 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4078⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z4587 u63 63) u127 127),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R Z1362 u28 28),(R Z5256 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2244,Z6849,Z2244,Z2244⟩,Z3390⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R Z4819 u76 76),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R Z1603 u127 127),Z5547,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2394 126),(R Z7069 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3635⟩,⟨⟨(R u7 Z707 7),(R Z4935 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,Z5748,Z1836,Z1836⟩,⟨Z2741,(R Z7373 u98 98),Z2741,Z2741⟩,Z3860⟩,⟨⟨(R Z1097 u18 18),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2047,(R Z6559 u28 28),Z2047,Z2047⟩,⟨(R u57 Z3033 57),(R Z7737 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4162 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27366 ok27366)
