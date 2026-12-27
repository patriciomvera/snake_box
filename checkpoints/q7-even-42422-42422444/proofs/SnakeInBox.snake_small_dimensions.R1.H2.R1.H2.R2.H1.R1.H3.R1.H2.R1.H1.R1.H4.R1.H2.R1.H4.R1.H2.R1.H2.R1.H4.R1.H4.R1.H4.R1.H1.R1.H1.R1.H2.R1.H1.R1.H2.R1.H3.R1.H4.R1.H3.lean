import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s30170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119855827861576) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 1035945568885194792) (lf 57727649128487) (lf 57727649128487)) (node (lf 122610110881991) (lf 720650714149552136) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 882796793409601574) (lf 3326217) (lf 3326217))) (node (node (lf 1138699) (lf 105557411561496) (lf 1138699) (lf 1138699)) (node (lf 35737416605737) (lf 864791189114060854) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087639) (lf 666609717644263436) (lf 6376087639) (lf 6376087639)) (lf 3277119)) (node (node (lf 84022336846697872777953286) (lf 1035953265466703896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441187619047702560) (lf 9150639008433912496192) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1108012517094375590) (lf 720657311219318804) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539307)) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 8634058128869695373398) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 765699904562872352) (lf 974947) (lf 974947)) (lf 1026906483658555403))) (node (node (node (lf 1335431) (lf 126450682920971) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 8412535047308448284716) (lf 15772000427) (lf 15772000427)) (node (lf 1777753) (lf 747672311913824264) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 7969876242132420296752) (lf 3227927) (lf 3227927))) (node (node (lf 94567463469188) (lf 981879282806915096) (lf 94567463469188) (lf 94567463469188)) (node (lf 30239992635415) (lf 1026920777310109750) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060556402848) (lf 7453205258689818394636) (lf 122060556402848) (lf 122060556402848)) (lf 3424585)) (node (node (lf 48930482233367) (lf 1116978477548240924) (lf 48930482233367) (lf 48930482233367)) (node (lf 6644359235) (lf 1035945568885194824) (lf 6644359235) (lf 6644359235)) (node (lf 13355938164705535475786) (lf 6125039690877872898070) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3219847)) (node (node (lf 1318945) (lf 94562832187432) (lf 1318945) (lf 1318945)) (node (lf 5302214727) (lf 9150639029324633423974) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 882793494874718240) (lf 8121147447) (lf 8121147447)) (lf 119855827861544))) (node (node (node (lf 9463472261) (lf 1026940568519524363) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 1035922479140896812) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711885013) (lf 7969849198544423469064) (lf 16711885013) (lf 16711885013)) (node (lf 3490077) (lf 1071965575314260038) (lf 3490077) (lf 3490077))) (node (node (lf 1433759) (lf 1026926274868150296) (lf 1433759) (lf 1433759)) (node (lf 1107986675685179542) (lf 963875879145504832) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 59930430971973) (lf 7305703363693911605260) (lf 59930430971973) (lf 59930430971973)) (lf 3539285)) (node (node (lf 10671579283) (lf 8412535038512355262492) (lf 10671579283) (lf 10671579283)) (node (lf 125908377182341) (lf 1053958868151468108) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941613) (lf 855785094336987158) (lf 1941613) (lf 1941613)) (lf 117656804573195)) (node (node (lf 11476967587) (lf 1053942375476805672) (lf 11476967587) (lf 11476967587)) (node (lf 14430134419) (lf 7969624018563054534664) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264583272) (lf 7305703376888051138596) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 963864884028997643))) (node (node (node (lf 1237127) (lf 1117021359777448042) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 8043744281021662281772) (lf 7449468971) (lf 7449468971)) (node (lf 999920078253801626) (lf 999873891047030792) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 8781623064364780814404) (lf 3195179) (lf 3195179))) (node (node (lf 14161207443) (lf 126450682920984) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 8634031095177303195712) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 6493929535256949604372) (lf 61029942616103) (lf 61029942616103)) (lf 3375461)) (node (node (lf 88521223397525) (lf 1026906483658915868) (lf 88521223397525) (lf 88521223397525)) (node (lf 126457193447558) (lf 8043744303011894837332) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449960495) (lf 6051252716781923729434) (lf 7449960495) (lf 7449960495)) (lf 117656804573208)) (node (node (lf 88858040197222780681601030) (lf 128649974579240) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311307415701) (lf 828744803935240200) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986733119) (lf 7305703377987562766374) (lf 7986733119) (lf 7986733119)) (lf 954868679756480523)))) (node (node (node (node (lf 155659) (lf 126452897726536) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 1053962166686400552) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804250415255) (lf 7231862342004387381256) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260685) (lf 972868785957175334) (lf 3260685) (lf 3260685))) (node (node (lf 614411) (lf 117653515862040) (lf 614411) (lf 614411)) (node (lf 11215908654132681310224) (lf 8412580088802280210486) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14967070935) (lf 6125012663782550487052) (lf 14967070935) (lf 14967070935)) (lf 3440961)) (node (node (lf 84023517546408279781031942) (lf 1117021358502264856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389089) (lf 125351037075528) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273498697) (lf 747678908983590932) (lf 57731273498697) (lf 57731273498697)) (lf 3342703)) (node (node (lf 6375858207) (lf 8412697168098940895260) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 9150611998930776129622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 792721502327144480) (lf 811059) (lf 811059)) (lf 1116978477548142603))) (node (node (node (lf 1597579) (lf 1026937272333533268) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 7822284272944942678060) (lf 1417261) (lf 1417261)) (node (lf 66526426882121) (lf 7305703361494888349704) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424537) (lf 972874283515314224) (lf 3424537) (lf 3424537))) (node (node (lf 385041) (lf 864791188308672536) (lf 385041) (lf 385041)) (node (lf 11437512784544503578662) (lf 8043735279319965663286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181492323) (lf 7969732107153134878732) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 48929945329673) (lf 7822194192156302082076) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235326147) (lf 1053962166686400584) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164155175485482) (lf 7231844335302459260950) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441021)) (node (node (lf 35736342732817) (lf 981879282806915112) (lf 35736342732817) (lf 35736342732817)) (node (lf 7449731143) (lf 792710508083281932) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 909815092638990368) (lf 7986798679) (lf 7986798679)) (lf 126452897726504))) (node (node (node (lf 10000375941) (lf 1117012563415990362) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 963864884029259820) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909840411) (lf 7969876220142187741192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 7453367415764194721854) (lf 3244321) (lf 3244321))) (node (node (lf 3288473613) (lf 5100863512) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 1116998268757803072) (lf 136902151184567) (lf 136902151184567)) (node (lf 107598678076771388835266596) (lf 101164465848332) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490135)) (node (node (lf 1286173) (lf 864776895462899740) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 1035945568885194828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693645) (lf 101165136936982) (lf 7315693645) (lf 7315693645)) (lf 2684551179)) (node (node (lf 15235113123) (lf 963875879145439272) (lf 15235113123) (lf 15235113123)) (node (lf 1744981) (lf 5903624711100845686792) (lf 1744981) (lf 1744981)) (node (lf 16712122584) (lf 101166076461092) (lf 16712122584) (lf 16712122584)) (lf 1035922479140667403))) (node (node (node (lf 22541666164741) (lf 864776894657298456) (lf 22541666164741) (lf 22541666164741)) (node (lf 11879702699) (lf 9150548925446248644652) (lf 11879702699) (lf 11879702699)) (node (lf 6241869901) (lf 5903624713299868942348) (lf 6241869901) (lf 6241869901)) (node (lf 3375405) (lf 909835983359918150) (lf 3375405) (lf 3375405))) (node (node (lf 46731190542357) (lf 981901273039798296) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575607) (lf 8486466149786613104704) (lf 12953575607) (lf 12953575607)) (node (lf 108203214782563847118798886) (lf 6051225691885624573972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506533)) (node (node (lf 88521223348365) (lf 954848888547278876) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259987013) (lf 9150548947436481200212) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 7969714100451206758426) (lf 16040911023) (lf 16040911023)) (lf 126452897726488)) (node (node (lf 88859811120685952352403462) (lf 119852807847976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990909030104334484) (lf 7969669054559328321544) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 210014640521278) (lf 855785095410728998) (lf 210014640521278) (lf 210014640521278)) (lf 1026926277485690944)))) (node (node (node (node (lf 548883) (lf 128652189450312) (lf 548883) (lf 548883)) (node (lf 10920940892388331913224) (lf 1117018059967332392) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 122609976533143) (lf 738665112659066888) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 882806693443436586) (lf 3260687) (lf 3260687))) (node (node (lf 1663115) (lf 128649974317080) (lf 1663115) (lf 1663115)) (node (lf 105564995961004) (lf 954863182198407222) (lf 105564995961004) (lf 105564995961004)) (node (lf 1827037) (lf 7231817308207136849932) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 963857191810515078) (lf 85766739132444) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115624272048) (lf 963886874261880904) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731273269289) (lf 101165002719252) (lf 57731273269289) (lf 57731273269289)) (lf 3375481)) (node (node (lf 14966595743) (lf 8486529180390187106332) (lf 14966595743) (lf 14966595743)) (node (lf 128657491845258) (lf 8486529214475047567450) (lf 128657491845258) (lf 128657491845258)) (node (lf 1859795) (lf 972878685319921696) (lf 1859795) (lf 1859795)) (lf 9060286504))) (node (node (node (lf 7158066364012550996100) (lf 1053958868151468043) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 8486367059599694495788) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972287513) (lf 8781442887394336833544) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195163) (lf 104465953521726) (lf 3195163) (lf 3195163))) (node (node (lf 647179) (lf 981884780365135896) (lf 647179) (lf 647179)) (node (lf 105015777091735) (lf 8486466144289054965814) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789603) (lf 7453232280287582666764) (lf 15369789603) (lf 15369789603)) (lf 3457357)) (node (node (lf 10330573015638421454856) (lf 8486276978811053899804) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 14161633475) (lf 1117018059967332424) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962027) (lf 6125057705276382412822) (lf 131407411962027) (lf 131407411962027)) (lf 3359103)) (node (node (lf 10805829789) (lf 1116987273641295912) (lf 10805829789) (lf 10805829789)) (node (lf 6107603027) (lf 5903588682303826657288) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 828753601907441700) (lf 16712130775) (lf 16712130775)) (lf 819749693805658123))) (node (node (node (lf 13221666949) (lf 1053967664244621323) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 1053936877918847020) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12765561280206010400794) (lf 7453376393276635529224) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227943) (lf 972881980096708670) (lf 3227943) (lf 3227943))) (node (node (lf 1204243) (lf 125351037042712) (lf 1204243) (lf 1204243)) (node (lf 1556650) (lf 1026926274868248640) (lf 1556650) (lf 1556650)) (node (lf 130307497435301) (lf 882782499758440460) (lf 130307497435301) (lf 130307497435301)) (lf 3391835)) (node (node (lf 18143888187405) (lf 8412580074508629049372) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 1053962166686400588) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726117) (lf 8191237156723686408214) (lf 15906726117) (lf 15906726117)) (lf 105557411430411)) (node (node (lf 125905692565667) (lf 1053947873035026472) (lf 125905692565667) (lf 125905692565667)) (node (lf 102762974726248130400632852) (lf 7231790284410349322248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16711876792) (lf 8191246171619522560036) (lf 16711876792) (lf 16711876792)) (lf 100064618414134))) (node (node (node (lf 79790579942186610048679940) (lf 963856087935844376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452199) (lf 9150566939844758159404) (lf 11745452199) (lf 11745452199)) (node (lf 6241755165) (lf 6493920523659648335884) (lf 6241755165) (lf 6241755165)) (node (lf 3178801) (lf 8781650087062056714310) (lf 3178801) (lf 3178801))) (node (node (lf 14295408787) (lf 981902372551442456) (lf 14295408787) (lf 14295408787)) (node (lf 12819292335) (lf 8486484164185122619456) (lf 12819292335) (lf 12819292335)) (node (lf 127008828350631) (lf 7969687075554907602964) (lf 127008828350631) (lf 127008828350631)) (lf 3424615)) (node (node (lf 990878240020267148) (lf 1035913683047907356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259986953) (lf 9150566961834990714964) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960177) (lf 7305649331493499338784) (lf 16040960177) (lf 16040960177)) (lf 85764591550475)) (node (node (lf 1035923583015338118) (lf 136347495530536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232775720983) (lf 6051252706886319079432) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935)) (lf 9060319304)))) (node (node (node (node (lf 1204357) (lf 117656804573260) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 819749695013699628) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798002144061571222) (lf 7231871349203642138632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195157) (lf 972878686393663536) (lf 3195157) (lf 3195157))) (node (node (lf 81000833945388945089052676) (lf 94562832187416) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12349374612) (lf 1053942375476953142) (lf 12349374612) (lf 12349374612)) (node (lf 1810649) (lf 6051252709085342334988) (lf 1810649) (lf 1810649)) (lf 3260743)) (node (node (lf 18143619768341) (lf 981870486713860124) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 1053958868151468104) (lf 4765294659) (lf 4765294659)) (node (lf 66527500509225) (lf 8191246162823429537812) (lf 66527500509225) (lf 66527500509225)) (lf 3473785)) (node (node (lf 12819095703) (lf 9150620974244193681436) (lf 12819095703) (lf 12819095703)) (node (lf 51132458639373) (lf 9150639022727563657306) (lf 51132458639373) (lf 51132458639373)) (node (lf 958549) (lf 855771897110446112) (lf 958549) (lf 958549)) (lf 116557292929064))) (node (node (node (lf 2483101701) (lf 1035945571368353878) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 954857684640268332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12691900403601495359512) (lf 972878683709308936) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3375389) (lf 1071964475802632260) (lf 3375389) (lf 3375389))) (node (node (lf 1302667) (lf 105558217064472) (lf 1302667) (lf 1302667)) (node (lf 135802102669463) (lf 9150611981338590085174) (lf 135802102669463) (lf 135802102669463)) (node (lf 15772442819) (lf 7231889365801174908940) (lf 15772442819) (lf 15772442819)) (lf 3391829)) (node (node (lf 10404368998033136959498) (lf 819740898920677404) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530505183301) (lf 963886874261880908) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071986469458690218) (lf 7969741119849947774998) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3473791)) (node (node (lf 1335331) (lf 954863182198259752) (lf 1335331) (lf 1335331)) (node (lf 14295916739) (lf 6493884492663606050824) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 747687705076613156) (lf 16577650871) (lf 16577650871)) (lf 94567328710700))) (node (node (node (lf 188423) (lf 1117019160485757030) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 8412670155297269645356) (lf 4228259887) (lf 4228259887)) (node (lf 122610245066907) (lf 8781541966586139164680) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408169) (lf 891820485338775620) (lf 3408169) (lf 3408169))) (node (node (lf 10134659219) (lf 116553870311448) (lf 10134659219) (lf 10134659219)) (node (lf 12752076954) (lf 7896161332227578953792) (lf 12752076954) (lf 12752076954)) (node (lf 1062975421309026468) (lf 909804097522712588) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3539291)) (node (node (lf 85837127663781805736280084) (lf 85767007830044) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848774) (lf 1117018059967332428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 891795196571336726) (lf 15906676909) (lf 15906676909)) (lf 9060319256)) (node (node (lf 15369281669) (lf 117653516124200) (lf 15369281669) (lf 15369281669)) (node (lf 119311307530389) (lf 666607518621007880) (lf 119311307530389) (lf 119311307530389)) (node (lf 761917) (lf 8781623046772594769956) (lf 761917) (lf 761917)) (lf 105562176553024))) (node (node (node (lf 79791760605869320014209030) (lf 1053928081825431576) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040452263) (lf 8634112148975479734316) (lf 16040452263) (lf 16040452263)) (node (lf 1810645) (lf 7305577262904345001996) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 1071975465952804952) (lf 3359031) (lf 3359031))) (node (node (lf 954848892909928580) (lf 1117010363385823256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356260913) (lf 8634103152771341254720) (lf 35738356260913) (lf 35738356260913)) (node (lf 135805189808295) (lf 6493974571253223391252) (lf 135805189808295) (lf 135805189808295)) (lf 3391851)) (node (node (lf 2214846487) (lf 8043735265026314502172) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745161) (lf 8634112170965712289876) (lf 57730333745161) (lf 57730333745161)) (node (lf 974965) (lf 7305658338692754096160) (lf 974965) (lf 974965)) (lf 85770967253020)) (node (node (lf 26940786663461) (lf 1035944469373550632) (lf 26940786663461) (lf 26940786663461)) (node (lf 65426780905495) (lf 7010483398720960593928) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 7969849215037097885734) (lf 3211529) (lf 3211529)) (lf 116557292929096))))) (node (node (node (node (node (lf 155653) (lf 119856096297032) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 1117010363385823272) (lf 57727112241161) (lf 57727112241161)) (node (lf 122610110881943) (lf 6125057697579801018376) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 7969885243834116915238) (lf 3178765) (lf 3178765))) (node (node (lf 106507) (lf 4832165912) (lf 106507) (lf 106507)) (node (lf 26941055115281) (lf 7822284278442500816950) (lf 26941055115281) (lf 26941055115281)) (node (lf 6376087631) (lf 8781316788803793485836) (lf 6376087631) (lf 6376087631)) (lf 3309887)) (node (node (lf 84023517438318590189256710) (lf 1053967664244621336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1441187619047604256) (lf 116553870311496) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365720617126) (lf 6494001592850987663380) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244399)) (node (node (lf 6375596059) (lf 8412679153700431380508) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 9150566962934502342742) (lf 58829979639883) (lf 58829979639883)) (node (lf 974931) (lf 828759099197227040) (lf 974931) (lf 974931)) (lf 1026906486276390940))) (node (node (node (lf 1597575) (lf 128649974611979) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 8633895976193365557292) (lf 15772016811) (lf 15772016811)) (node (lf 48934106603593) (lf 8781397851398063046664) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 882802290967740464) (lf 3277079) (lf 3277079))) (node (node (lf 94568470126730) (lf 1026915279751708696) (lf 94568470126730) (lf 94568470126730)) (node (lf 34638307581975) (lf 1053942375476985910) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 7969714092754625363980) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 48929945346057) (lf 6715389547731715719196) (lf 48929945346057) (lf 48929945346057)) (node (lf 13356277955) (lf 1053959967663112264) (lf 13356277955) (lf 13356277955)) (node (lf 13355938164705535475754) (lf 6493974572352735019030) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3375485)) (node (node (lf 35736342749213) (lf 94563100622888) (lf 35736342749213) (lf 35736342749213)) (node (lf 6375989323) (lf 720650715021967368) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 7969885240535582031904) (lf 974951) (lf 974951)) (lf 119852807553035))) (node (node (node (lf 10000343173) (lf 1026940571136852058) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 1053936877918814252) (lf 130303739125925) (lf 130303739125925)) (node (lf 136354006221012) (lf 855758702970912776) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522845) (lf 118759604682840) (lf 3522845) (lf 3522845))) (node (node (lf 95668115947654) (lf 1035933474257109016) (lf 95668115947654) (lf 95668115947654)) (node (lf 1107989974220062870) (lf 1026926274868215872) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 57731139018789) (lf 7453277316283856453644) (lf 57731139018789) (lf 57731139018789)) (lf 3359063)) (node (node (lf 14698143899) (lf 8633895967397272535068) (lf 14698143899) (lf 14698143899)) (node (lf 125358554259650) (lf 1117009263874179148) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742821) (lf 882806692101259286) (lf 7315742821) (lf 7315742821)) (lf 126452897726475)) (node (node (lf 15235063971) (lf 105557948629032) (lf 15235063971) (lf 15235063971)) (node (lf 14698569923) (lf 630578721601978376) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 7969786163542802956324) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 981879282806915083))) (node (node (node (lf 1368199) (lf 85764591550488) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 8412679162496524402732) (lf 4228243495) (lf 4228243495)) (node (lf 990912328639266970) (lf 1071931485487693832) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244331) (lf 999906876395864132) (lf 3244331) (lf 3244331))) (node (node (lf 14161240211) (lf 128649974611992) (lf 14161240211) (lf 14161240211)) (node (lf 4362592311) (lf 9150539929242110165056) (lf 4362592311) (lf 4362592311)) (node (lf 57731273252903) (lf 828744804740546580) (lf 57731273252903) (lf 57731273252903)) (lf 3391845)) (node (node (lf 121506840682651) (lf 1035913683047874588) (lf 121506840682651) (lf 121506840682651)) (node (lf 126458200121478) (lf 8412679184486756958292) (lf 126458200121478) (lf 126458200121478)) (node (lf 13503516619794991923246) (lf 6125039693076896153626) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 119856096296984)) (node (node (lf 88859811084653856798556166) (lf 136347495497768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510330671253) (lf 7010438362724686807048) (lf 121510330671253) (lf 121510330671253)) (node (lf 7449862207) (lf 7969786164642314584102) (lf 7449862207) (lf 7449862207)) (lf 963875879145439243)))) (node (node (node (node (lf 286731) (lf 126450682888203) (lf 286731) (lf 286731)) (node (lf 57727649128457) (lf 1117012562409111592) (lf 57727649128457) (lf 57727649128457)) (node (lf 122609976631495) (lf 7305649318299359805448) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 999890383721447462) (lf 3162383) (lf 3162383))) (node (node (lf 1155211) (lf 119852807553048) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 8633941017687197483062) (lf 11879702701) (lf 11879702701)) (node (lf 14967070879) (lf 6272586616372495335436) (lf 14967070879) (lf 14967070879)) (lf 3473729)) (node (node (lf 118209782145171) (lf 774704900767809564) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691323553) (lf 126450682921032) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498665) (lf 7969786154746709934100) (lf 57731273498665) (lf 57731273498665)) (lf 3482023)) (node (node (lf 10805829787) (lf 8486484144393913319452) (lf 10805829787) (lf 10805829787)) (node (lf 129207314768067) (lf 8634112172065223917654) (lf 129207314768067) (lf 129207314768067)) (node (lf 13651122103079349665842) (lf 855785095008075808) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 94560953106443))) (node (node (node (lf 1335443) (lf 1026937269984591883) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 7896071249239915102252) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106505241) (lf 7969786148149640167432) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490073) (lf 1071953475720249392) (lf 3490073) (lf 3490073))) (node (node (lf 647185) (lf 100060390408216) (lf 647185) (lf 647185)) (node (lf 11437512784544503578646) (lf 8412670160794827784246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 738667311682322444) (lf 15504023779) (lf 15504023779)) (lf 3375437)) (node (node (lf 48930482233353) (lf 7895981168451274506268) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624729795) (lf 1117012562409111624) (lf 13624729795) (lf 13624729795)) (node (lf 131407546245323) (lf 7305631311597431685142) (lf 131407546245323) (lf 131407546245323)) (lf 3473789)) (node (node (lf 35736342700049) (lf 1026915279751708712) (lf 35736342700049) (lf 35736342700049)) (node (lf 7449862223) (lf 101164465954828) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 972865487422292000) (lf 7986798647) (lf 7986798647)) (lf 126450682626059))) (node (node (node (lf 11074117765) (lf 1117012562409111563) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 981879282807177260) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12765570287955625001034) (lf 8191237149027105013768) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277089) (lf 7969876249829001691198) (lf 3277089) (lf 3277089))) (node (node (lf 2214731785) (lf 116553870278680) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 954868679756578880) (lf 16711688377) (lf 16711688377)) (node (lf 107598678076773038304034852) (lf 7969849200743446724620) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3178841)) (node (node (lf 18143888236565) (lf 7822284264148849655836) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276495052932) (lf 1117010363385823308) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 7969849206241004863510) (lf 7315693613) (lf 7315693613)) (lf 94560952975371)) (node (node (lf 1351717) (lf 981890277923356712) (lf 1351717) (lf 1351717)) (node (lf 51133264076869) (lf 6124985639985762959368) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712122552) (lf 7969849213937586257956) (lf 16712122552) (lf 16712122552)) (lf 1053936880133685292))) (node (node (node (lf 40133852209157) (lf 85766739034136) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879702695) (lf 8412697176895033917484) (lf 11879702695) (lf 11879702695)) (node (lf 6241869853) (lf 6051198665889813790732) (lf 6241869853) (lf 6241869853)) (node (lf 3391789) (lf 8191327255104513048646) (lf 3391789) (lf 3391789))) (node (node (lf 83418980732527781374738436) (lf 1026937269984591896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575599) (lf 8634040102376557953088) (lf 12953575599) (lf 12953575599)) (node (lf 108203214755541699262988326) (lf 6125012668180596998164) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539301)) (node (node (lf 121506572181645) (lf 963856087936237596) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 8412697198885266473044) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994799) (lf 720660609754202138) (lf 131407411994799) (lf 131407411994799)) (lf 126450682494987)) (node (node (lf 127005875298467) (lf 125351037075496) (lf 127005875298467) (lf 127005875298467)) (node (lf 990910679573102740) (lf 675614717875765256) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3187075) (lf 882806693175001126) (lf 3187075) (lf 3187075)) (lf 1035933474257109003)))) (node (node (node (node (lf 548899) (lf 136348502523976) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 1117019159478976552) (lf 1400875) (lf 1400875)) (node (lf 135804116066455) (lf 8781388844198808289288) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293455) (lf 909820590197129258) (lf 3293455) (lf 3293455))) (node (node (lf 1155085) (lf 136347495235608) (lf 1155085) (lf 1155085)) (node (lf 12416491669) (lf 963870381587365942) (lf 12416491669) (lf 12416491669)) (node (lf 1827033) (lf 7305604284502109274124) (lf 1827033) (lf 1827033)) (lf 3162439)) (node (node (lf 963870385950048390) (lf 85767007567900) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115624272032) (lf 981901273039798344) (lf 106115624272032) (lf 106115624272032)) (node (lf 66527500738633) (lf 7305793440084505690132) (lf 66527500738633) (lf 66527500738633)) (lf 3408249)) (node (node (lf 10671579287) (lf 8634103132980131954716) (lf 10671579287) (lf 10671579287)) (node (lf 1053962173196812426) (lf 8634103167064992415834) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16510632146) (lf 101165808025632) (lf 16510632146) (lf 16510632146)) (lf 9328721960))) (node (node (node (lf 1089541) (lf 1117009263874179083) (lf 1089541) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 8633941012189639344172) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 66526426865689) (lf 855785093397463048) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 891820490707484740) (lf 3244315) (lf 3244315))) (node (node (lf 647199) (lf 1026920777309929496) (lf 647199) (lf 647199)) (node (lf 135802505339063) (lf 8412697182392592056374) (lf 135802505339063) (lf 135802505339063)) (node (lf 15772475619) (lf 7969741114352389636108) (lf 15772475619) (lf 15772475619)) (lf 3490125)) (node (node (lf 10330573015638421438472) (lf 8633850931400998748188) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15235375299) (lf 1053968763756265544) (lf 15235375299) (lf 15235375299)) (node (lf 131407411765419) (lf 7969732112650693017622) (lf 131407411765419) (lf 131407411765419)) (lf 3383707)) (node (node (lf 12953329823) (lf 864791188308672552) (lf 12953329823) (lf 12953329823)) (node (lf 6107619411) (lf 6051162634893771505672) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 7305658340891777351716) (lf 16712130743) (lf 16712130743)) (lf 864785690750451723))) (node (node (node (lf 13221798021) (lf 1117018059967332363) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1116987273641558060) (lf 1433647) (lf 1433647)) (node (lf 12765570287405265141786) (lf 7969885227341442498568) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 999903577860980798) (lf 3260711) (lf 3260711))) (node (node (lf 1543675923) (lf 126450682888216) (lf 1543675923) (lf 1543675923)) (node (lf 1556634) (lf 1035933474257207360) (lf 1556634) (lf 1556634)) (node (lf 129757741859012) (lf 7969885229540465754124) (lf 129757741859012) (lf 129757741859012)) (lf 3440987)) (node (node (lf 51129505521677) (lf 8486367050803601473564) (lf 51129505521677) (lf 51129505521677)) (node (lf 98530627489893313900199942) (lf 1117012562409111628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726061) (lf 882787997316579350) (lf 15906726061) (lf 15906726061)) (lf 9060286488)) (node (node (lf 15369281699) (lf 1116998268757737512) (lf 15369281699) (lf 15369281699)) (node (lf 102762974726246480931749908) (lf 7305577260705321746440) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958573) (lf 891802893152731172) (lf 958573) (lf 958573)) (lf 954863182198259723))) (node (node (node (lf 79791760533807327459983364) (lf 981870486713761816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 8486529189186280128556) (lf 12819226795) (lf 12819226795)) (node (lf 1810651) (lf 828743704692031500) (lf 1810651) (lf 1810651)) (node (lf 3244337) (lf 1071965570348154950) (lf 3244337) (lf 3244337))) (node (node (lf 10537312389) (lf 1026938369496236056) (lf 10537312389) (lf 10537312389)) (node (lf 12819292319) (lf 8634058116775067467840) (lf 12819292319) (lf 12819292319)) (node (lf 135805726941383) (lf 693635713455046676) (lf 135805726941383) (lf 135805726941383)) (lf 3457383)) (node (node (lf 990879889489035404) (lf 1053928081825824796) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57730333745221) (lf 8486529211176512684116) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958065) (lf 7969732118148251156512) (lf 1958065) (lf 1958065)) (lf 774704900767711243)) (node (node (lf 1035927981061849222) (lf 963886874261880872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106488855) (lf 6125039683181291503624) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795)) (lf 5100863499)))) (node (node (node (node (lf 1335429) (lf 119852807847947) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 819749695282135084) (lf 11745468587) (lf 11745468587)) (node (lf 9076770979996205891734) (lf 7305658325498614562824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227925) (lf 101166881767472) (lf 3227925) (lf 3227925))) (node (node (lf 81000834017446539126980612) (lf 94563100622872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1343636) (lf 1116992771199664182) (lf 1343636) (lf 1343636)) (node (lf 14832836769) (lf 6125039685380314759180) (lf 14832836769) (lf 14832836769)) (lf 3293511)) (node (node (lf 13745439023113) (lf 1026906483658653724) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 1117009263874179144) (lf 5033730115) (lf 5033730115)) (node (lf 13282196222757233557544) (lf 891794097059708948) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3506553)) (node (node (lf 14966579351) (lf 9150638988642703196188) (lf 14966579351) (lf 14966579351)) (node (lf 12249124504285601153092) (lf 8634112179761805312100) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 991351) (lf 7305793446681575456800) (lf 991351) (lf 991351)) (lf 116553870016523))) (node (node (node (lf 4630585349) (lf 1053959967663112203) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 963864884029227052) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564384981) (lf 101164197412872) (lf 14564384981) (lf 14564384981)) (node (lf 3391773) (lf 972886383511928902) (lf 3391773) (lf 3391773))) (node (node (lf 1433739) (lf 954868679756480536) (lf 1433739) (lf 1433739)) (node (lf 855785096552431766) (lf 9150639002936354357302) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15772442787) (lf 7453250294686092181516) (lf 15772442787) (lf 15772442787)) (lf 3424597)) (node (node (lf 10671595675) (lf 819740899189112860) (lf 10671595675) (lf 10671595675)) (node (lf 55531042054213) (lf 981901273039798348) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071986469458493610) (lf 747680008495218710) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3506559)) (node (node (lf 2617548835) (lf 981884780365135912) (lf 2617548835) (lf 2617548835)) (node (lf 14295916691) (lf 7231754255613330292744) (lf 14295916691) (lf 14295916691)) (node (lf 1117028512710705334) (lf 8781397866791225835556) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 94563100622859))) (node (node (node (lf 319495) (lf 1117019159478976523) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 8486457131592242069548) (lf 7449485359) (lf 7449485359)) (node (lf 122610245001371) (lf 8191327221019652587528) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 909834883848290372) (lf 3457321) (lf 3457321))) (node (node (lf 10403094675) (lf 117653516156952) (lf 10403094675) (lf 10403094675)) (node (lf 4362575917) (lf 8043735284817523802176) (lf 4362575917) (lf 4362575917)) (node (lf 129757741613220) (lf 972854492306014220) (lf 129757741613220) (lf 129757741613220)) (lf 3277151)) (node (node (lf 85837127663781805736280076) (lf 954848888547246108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 1053968763756265548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 8781541974282720559126) (lf 1957999) (lf 1957999)) (lf 5100470283)) (node (node (lf 1026915284114751620) (lf 119852807815208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117112149942421) (lf 5903633718300100444168) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711431637323710524) (lf 1071946878650482724) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 105557948629003))) (node (node (node (lf 9195012228) (lf 1116978477548142616) (lf 9195012228) (lf 9195012228)) (node (lf 16040583343) (lf 9150620983040286703660) (lf 16040583343) (lf 16040583343)) (node (lf 1810589) (lf 7453151215494289850380) (lf 1810589) (lf 1810589)) (node (lf 3408183) (lf 1071978764487688286) (lf 3408183) (lf 3408183))) (node (node (lf 1237015) (lf 1026940568519524376) (lf 1237015) (lf 1237015)) (node (lf 35738356260897) (lf 9150611986836148224064) (lf 35738356260897) (lf 35738356260897)) (node (lf 1108016365720846534) (lf 828750302298767380) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441003)) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 12101460469257547055112) (lf 9150621005030519259220) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 958563) (lf 7969741125347505913888) (lf 958563) (lf 958563)) (lf 954848888546885643)) (node (node (lf 22542605918217) (lf 1053958868151468072) (lf 22542605918217) (lf 22542605918217)) (node (lf 103367511432038939215151126) (lf 7231844327605877866504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 855775195645329446) (lf 3227913) (lf 3227913)) (lf 116553870278667))))) (node (node (node (node (node (lf 286725) (lf 125353386082376) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 1026940568519524392) (lf 26940786647049) (lf 26940786647049)) (node (lf 135804250415303) (lf 6493992579054663139336) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 8191246172719034187814) (lf 3195149) (lf 3195149))) (node (node (lf 221195) (lf 5100601368) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 7896071254737473241142) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376054863) (lf 7969669056758351577100) (lf 6376054863) (lf 6376054863)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 1117018059967332376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1441187618913386528) (lf 117653516157000) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 9076870067985174806694) (lf 828753600833699860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 4228112407) (lf 8486466129995403804700) (lf 4228112407) (lf 4228112407)) (node (lf 99739700883462732043010058) (lf 8486529212276024311894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 7305703374689027883040) (lf 974899) (lf 974899)) (lf 1035913683047514123))) (node (node (node (lf 1204363) (lf 963886877550231636) (lf 1204363) (lf 1204363)) (node (lf 15771984035) (lf 864785691287486508) (lf 15771984035) (lf 15771984035)) (node (lf 66526426882133) (lf 7305676339897124077576) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 7969885249331675054128) (lf 3293463) (lf 3293463))) (node (node (lf 139275) (lf 1053936877918584856) (lf 139275) (lf 139275)) (node (lf 65424633159703) (lf 1116992771199696950) (lf 65424633159703) (lf 65424633159703)) (node (lf 6913040483) (lf 720652913172807692) (lf 6913040483) (lf 6913040483)) (lf 3490121)) (node (node (lf 18143619751945) (lf 774704902646890524) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624713411) (lf 1117010363385823304) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164705535279146) (lf 828750302432985110) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3391869)) (node (node (lf 35736342749209) (lf 954857684640038952) (lf 35736342749209) (lf 35736342749209)) (node (lf 7449731147) (lf 74774643277832) (lf 7449731147) (lf 7449731147)) (node (lf 974935) (lf 891800694129475616) (lf 974935) (lf 974935)) (lf 125351036780551))) (node (node (node (lf 11074084997) (lf 1035947767908483083) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 1116987273641525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 7305793433487435923464) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 130854232637544) (lf 3178785) (lf 3178785))) (node (node (lf 1140957193) (lf 1053947873035026456) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 1035933474257174592) (lf 12953526455) (lf 12953526455)) (node (lf 107598678076773038304280644) (lf 7969786150348663422988) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408215)) (node (node (lf 14698111123) (lf 9150404801462079504412) (lf 14698111123) (lf 14698111123)) (node (lf 116561454579844) (lf 981902372551442508) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742797) (lf 891813891356016662) (lf 7315742797) (lf 7315742797)) (lf 85770966892568)) (node (node (lf 11476983971) (lf 105558217064488) (lf 11476983971) (lf 11476983971)) (node (lf 14698569875) (lf 5534689829625983565832) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988130267224) (lf 792723701350400036) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1026915279751708683))) (node (node (node (lf 1630343) (lf 774704900767711256) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 8486466138791496826924) (lf 7449468967) (lf 7449468967)) (node (lf 1810525) (lf 5534689831825006821388) (lf 1810525) (lf 1810525)) (node (lf 3309867) (lf 1071964470836527172) (lf 3309867) (lf 3309867))) (node (node (lf 945840594210685075) (lf 136347495530520) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4362592303) (lf 8043744292016778559552) (lf 4362592303) (lf 4362592303)) (node (lf 61029808136231) (lf 7969669061156398088212) (lf 61029808136231) (lf 61029808136231)) (lf 3424613)) (node (node (lf 86322065875085) (lf 1053928081825792028) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575395639430) (lf 8486466160781729382484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943847) (lf 828750302701420570) (lf 16040943847) (lf 16040943847)) (lf 125353386082328)) (node (node (lf 88859811120682653817520134) (lf 116553870311464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990910679573217476) (lf 7231799291609604079624) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 210014640652382) (lf 8191147093527231856678) (lf 210014640652382) (lf 210014640652382)) (lf 981890277923356683)))) (node (node (node (node (lf 548875) (lf 128651921014856) (lf 548875) (lf 548875)) (node (lf 10920940892388331929636) (lf 1035953265466703912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 118211661586583) (lf 7969732104954111623176) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 1071947978162110502) (lf 3211535) (lf 3211535))) (node (node (lf 1269899) (lf 125351036780568) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 9150449851752004452406) (lf 12953460911) (lf 12953460911)) (node (lf 14967038111) (lf 6493947545257412608012) (lf 14967038111) (lf 14967038111)) (lf 3506497)) (node (node (lf 118209782210711) (lf 819740897712603164) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288670369) (lf 128649974612040) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755017) (lf 792714905257377812) (lf 66527500755017) (lf 66527500755017)) (lf 3359091)) (node (node (lf 10805829783) (lf 8634058096983858167836) (lf 10805829783) (lf 10805829783)) (node (lf 119860392116362) (lf 9150621006130030886998) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023651) (lf 882806692772347936) (lf 2023651) (lf 2023651)) (lf 100059182333963))) (node (node (node (lf 1597587) (lf 1035944469373550603) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882073) (lf 8191147077034557440008) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522841) (lf 882809992917844030) (lf 3522841) (lf 3522841))) (node (node (lf 253963) (lf 100060658843672) (lf 253963) (lf 253963)) (node (lf 11437512784544503480342) (lf 8634031089679745056822) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15772459235) (lf 6494001588452941152268) (lf 15772459235) (lf 15772459235)) (lf 3391821)) (node (node (lf 10330573015638421454868) (lf 8043555121041219354652) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14161600707) (lf 1035953265466703944) (lf 14161600707) (lf 14161600707)) (node (lf 130307900137643) (lf 7969714098252183502870) (lf 130307900137643) (lf 130307900137643)) (lf 3506557)) (node (node (lf 10625473221738958618640) (lf 1035922479140667432) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 999887085186564128) (lf 7986667575) (lf 7986667575)) (lf 128649974317067))) (node (node (node (lf 13221601413) (lf 1035953267681312868) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 1026915279751970860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12765570287955625000986) (lf 882780300735184904) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162407) (lf 882809987549134910) (lf 3162407) (lf 3162407))) (node (node (lf 3288473609) (lf 117653516124184) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 963875879145537600) (lf 136352328261814) (lf 136352328261814)) (node (lf 130307497681093) (lf 7305793435686459179020) (lf 130307497681093) (lf 130307497681093)) (lf 3277145)) (node (node (lf 18143888236557) (lf 7896071240443822080028) (lf 18143888236557) (lf 18143888236557)) (node (lf 125358554259588) (lf 1026940568519524428) (lf 125358554259588) (lf 125358554259588)) (node (lf 7315497005) (lf 7305793441184017317910) (lf 7315497005) (lf 7315497005)) (lf 100064618266648)) (node (node (lf 55528357437477) (lf 1026926274868150312) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933972254741) (lf 6493920521460625080328) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708208312) (lf 7453367401470543560740) (lf 136905708208312) (lf 136905708208312)) (lf 1116987273641295883))) (node (node (node (lf 40133852274697) (lf 85767007469592) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819243183) (lf 8486484153190006341676) (lf 12819243183) (lf 12819243183)) (node (lf 6241820749) (lf 6124985642184786214924) (lf 6241820749) (lf 6241820749)) (node (lf 3457325) (lf 972886378143219782) (lf 3457325) (lf 3457325))) (node (node (lf 10537312403) (lf 1053958868151468056) (lf 10537312403) (lf 10537312403)) (node (lf 12953575583) (lf 9150548936441364922432) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 828747003763834900) (lf 131407143526599) (lf 131407143526599)) (lf 3359079)) (node (node (lf 990879889489084564) (lf 981870486714155036) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57730333745223) (lf 8486484175180238897236) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407344877742) (lf 828753601236353050) (lf 131407344877742) (lf 131407344877742)) (lf 136348502523928)) (node (node (lf 127005875364007) (lf 126450682921000) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761367) (lf 5903651732698609958920) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 891813892429758502) (lf 3252619) (lf 3252619)) (lf 1053947873035026443)))) (node (node (node (node (lf 1106053) (lf 116557292929100) (lf 1106053) (lf 1106053)) (node (lf 10994466657705893576714) (lf 1117021358502264872) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 9076798002144061571270) (lf 6494001586253917896712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326223) (lf 855785096081817648) (lf 3326223) (lf 3326223))) (node (node (lf 42334217805837) (lf 819749693805658136) (lf 42334217805837) (lf 42334217805837)) (node (lf 1507492) (lf 1026920777310076982) (lf 1507492) (lf 1507492)) (node (lf 14967054497) (lf 7453178237092054122508) (lf 14967054497) (lf 14967054497)) (lf 3211591)) (node (node (lf 963870386419851398) (lf 954848888546983964) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115624206496) (lf 1026937269984591944) (lf 106115624206496) (lf 106115624206496)) (node (lf 66527500738601) (lf 7969876226739257507860) (lf 66527500738601) (lf 66527500738601)) (lf 3424633)) (node (node (lf 12819095707) (lf 9150611967044938924060) (lf 12819095707) (lf 12819095707)) (node (lf 51132458688581) (lf 9150612001129799385178) (lf 51132458688581) (lf 51132458688581)) (node (lf 991349) (lf 7305766425083811184672) (lf 991349) (lf 991349)) (lf 9060319272))) (node (node (node (lf 872488965) (lf 1035945571099918422) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 9150449846254446313516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 66526426767385) (lf 882806691161735176) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277083) (lf 909834889216999492) (lf 3277083) (lf 3277083))) (node (node (lf 647215) (lf 1053942375476805656) (lf 647215) (lf 647215)) (node (lf 101717107859607) (lf 8634058111277509328950) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 747674510937079820) (lf 15504007363) (lf 15504007363)) (lf 3539277)) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1117019159478976584) (lf 1613893) (lf 1613893)) (node (lf 129207851638955) (lf 828753600967917590) (lf 129207851638955) (lf 129207851638955)) (lf 3408255)) (node (node (lf 12953329821) (lf 100060390408232) (lf 12953329821) (lf 12953329821)) (node (lf 14430150867) (lf 6124949611188743929864) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 7969741127546529169444) (lf 16577781975) (lf 16577781975)) (lf 94567060275244))) (node (node (node (lf 1105927) (lf 1117018061242564708) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 7896161321232462676012) (lf 3288719403) (lf 3288719403)) (node (lf 122610379350171) (lf 8191246156226359771144) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309863) (lf 7969885260326791331908) (lf 3309863) (lf 3309863))) (node (node (lf 1812127763) (lf 128649974579224) (lf 1812127763) (lf 1812127763)) (node (lf 12752076954) (lf 1053947873035124800) (lf 12752076954) (lf 12752076954)) (node (lf 129757741858980) (lf 891789699013197836) (lf 129757741858980) (lf 129757741858980)) (lf 3473755)) (node (node (lf 85835946946058649289785356) (lf 8633941003393546321948) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217785703672605851654) (lf 1035953265466703948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 7969885235038023893014) (lf 1941733) (lf 1941733)) (lf 4832034827)) (node (node (lf 11611185285) (lf 5100863528) (lf 11611185285) (lf 11611185285)) (node (lf 102762974726248130400518164) (lf 7969660047360073564168) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 893021) (lf 8191327236412815376420) (lf 893021) (lf 893021)) (lf 1035927976698888203))) (node (node (node (lf 79791760605864921497911300) (lf 1026906483658555416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452267) (lf 8634103141776224976940) (lf 16040452267) (lf 16040452267)) (node (lf 14832853205) (lf 7010429357724455305228) (lf 14832853205) (lf 14832853205)) (node (lf 3309873) (lf 972888577166475338) (lf 3309873) (lf 3309873))) (node (node (lf 14295474325) (lf 1035945568885194776) (lf 14295474325) (lf 14295474325)) (node (lf 864796144030826654) (lf 9150566950839874437184) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805726941351) (lf 6051252713483388846100) (lf 135805726941351) (lf 135805726941351)) (lf 3342697)) (node (node (lf 1302559) (lf 1116978477548535836) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 8634103163766457532500) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941681) (lf 6494001599448057430048) (lf 1941681) (lf 1941681)) (lf 819740897712504843)) (node (node (lf 1035927981531652230) (lf 981901273039798312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 52232641372183) (lf 6493974564656153624584) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 101166210678822) (lf 3383707) (lf 3383707)) (lf 9328754760)))) (node (node (node (node (lf 1597573) (lf 125353386082380) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 7822239236948668891180) (lf 11611234467) (lf 11611234467)) (node (lf 9076798002144061472918) (lf 7969741112153366380552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162391) (lf 7969849220534656024624) (lf 3162391) (lf 3162391))) (node (node (lf 774704907278172292) (lf 954857684640038936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12349374612) (lf 954863182198439990) (lf 12349374612) (lf 12349374612)) (node (lf 1810593) (lf 828750301761896460) (lf 1810593) (lf 1810593)) (lf 3342663)) (node (node (lf 48929945346069) (lf 1035913683047612444) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 981902372551442504) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 972858890352525332) (lf 1925227) (lf 1925227)) (lf 3539321)) (node (node (lf 14966841503) (lf 819749693805658152) (lf 14966841503) (lf 14966841503)) (node (lf 100344827939107644646129676) (lf 9150621013826612281444) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147495) (lf 7969876233336327274528) (lf 8121147495) (lf 8121147495)) (lf 117656804573224))) (node (node (node (lf 1409392645) (lf 1117010364392734806) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 981879282807144492) (lf 97318390292645) (lf 97318390292645)) (node (lf 136903762043093) (lf 7231979435594699227144) (lf 136903762043093) (lf 136903762043093)) (node (lf 3440925) (lf 999907981276201030) (lf 3440925) (lf 3440925))) (node (node (lf 1302663) (lf 963875879145439256) (lf 1302663) (lf 1302663)) (node (lf 1107989974287311014) (lf 105558217130048) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8634112179769926238370) (lf 7969759128750899150860) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473749)) (node (node (lf 10537361555) (lf 7822239228152575868956) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 1026937269984591948) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062978719843958954) (lf 828759098526138390) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3539327)) (node (node (lf 2886000675) (lf 1026920777309929512) (lf 2886000675) (lf 2886000675)) (node (lf 14698602707) (lf 7305541231908302716936) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 7969759141945038684196) (lf 2039929) (lf 2039929)) (lf 954857688062918700))) (node (node (node (lf 581639) (lf 1117021359509012586) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 8634031084182186917932) (lf 3154468903) (lf 3154468903)) (node (lf 999920078253867210) (lf 972852293282758664) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522857) (lf 8191327254005001420868) (lf 3522857) (lf 3522857))) (node (node (lf 14161191059) (lf 119852807847960) (lf 14161191059) (lf 14161191059)) (node (lf 4362575901) (lf 8412670166292385923136) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 5903633724897170210836) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 85837127663780156267462668) (lf 963856087936204828) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023044291) (lf 1117019159478976588) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449960551) (lf 972859989864153110) (lf 7449960551) (lf 7449960551)) (lf 116557292929048)) (node (node (lf 1368103) (lf 125351037042728) (lf 1368103) (lf 1368103)) (node (lf 121510599237829) (lf 6124994647185017716744) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 828755801064947750) (lf 1941725) (lf 1941725)) (lf 105562444988480))) (node (node (node (lf 9195012228) (lf 94560953106456) (lf 9195012228) (lf 9195012228)) (node (lf 8781505959783715651750) (lf 9150638997438796218412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832803997) (lf 7969660049559096819724) (lf 14832803997) (lf 14832803997)) (lf 3424567)) (node (node (lf 30238650343447) (lf 1053962166686400536) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356162593) (lf 8634112159970596012096) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 7305631310497920057364) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387)) (node (node (lf 6375612447) (lf 8486457122796149047324) (lf 6375612447) (lf 6375612447)) (node (lf 12101532535098123517960) (lf 9150639019429028773972) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 958547) (lf 747685506053357600) (lf 958547) (lf 958547)) (lf 963856087935844363)) (node (node (lf 57727112241189) (lf 1117009263874179112) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311441748167) (lf 7305631303900850290696) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260681) (lf 7305793449980110340134) (lf 3260681) (lf 3260681)) (lf 117656804573256))))) (node (node (node (node (node (lf 548869) (lf 125353654517832) (lf 548869) (lf 548869)) (node (lf 57727649128485) (lf 1035947767908483112) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311441649815) (lf 828752500516749320) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 891803992664358950) (lf 3244301) (lf 3244301))) (node (node (lf 352267) (lf 116553870016536) (lf 352267) (lf 352267)) (node (lf 11215841098488869093392) (lf 8043645207327418089526) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12913148743045081579550) (lf 6051225687487578062860) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408193)) (node (node (lf 84023517546408279848181766) (lf 1117019159478976536) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691389105) (lf 119852807848008) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755045) (lf 7969741118750436147220) (lf 66527500755045) (lf 66527500755045)) (lf 3309935)) (node (node (lf 6375596055) (lf 9150548916650155622428) (lf 6375596055) (lf 6375596055)) (node (lf 99740291179273090748661770) (lf 8634103164865969160278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 7969786161343779700768) (lf 811091) (lf 811091)) (lf 1053928081825431563))) (node (node (node (lf 1335435) (lf 981901273039798283) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 864785691555921964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106603545) (lf 828759097586614280) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326231) (lf 891809490222497840) (lf 3326231) (lf 3326231))) (node (node (lf 253969) (lf 1116987273641295896) (lf 253969) (lf 253969)) (node (lf 11437260579116744491030) (lf 7896161326730020814902) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7181475939) (lf 6125057699778824273932) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 48930482233365) (lf 774704902915325980) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161584323) (lf 1026940568519524424) (lf 14161584323) (lf 14161584323)) (node (lf 13355929156955920744490) (lf 7010483406417541988374) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3416479)) (node (node (lf 35736342732825) (lf 963864884028997672) (lf 35736342732825) (lf 35736342732825)) (node (lf 6375989319) (lf 720652914045222924) (lf 6375989319) (lf 6375989319)) (node (lf 974903) (lf 7969903254934091546656) (lf 974903) (lf 974903)) (lf 125351036780555))) (node (node (node (lf 13221568645) (lf 1053962166686400523) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577765) (lf 954857684640301100) (lf 130304007577765) (lf 130304007577765)) (node (lf 52233044189259) (lf 7453367386077380771848) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211553) (lf 7305793463174249873470) (lf 3211553) (lf 3211553))) (node (node (lf 2214731789) (lf 1116998268757737496) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 1053947873035092032) (lf 16711622839) (lf 16711622839)) (node (lf 107598678076773038304280612) (lf 792710507210866700) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424599)) (node (node (lf 8043492070650799079562) (lf 864776895194464284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125357547602052) (lf 1026938369496236108) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742765) (lf 972878684648833046) (lf 7315742765) (lf 7315742765)) (lf 9060024344)) (node (node (lf 15235080355) (lf 954868679756480552) (lf 15235080355) (lf 15235080355)) (node (lf 8043744303020015894674) (lf 5682263782215928414216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775325369) (lf 8781442902787499622436) (lf 136905775325369) (lf 136905775325369)) (lf 1026915282369413164))) (node (node (node (lf 1122313) (lf 819740897712504856) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 8634040091381441675308) (lf 7449600047) (lf 7449600047)) (node (lf 6241869909) (lf 5682263784414951669772) (lf 6241869909) (lf 6241869909)) (node (lf 3326251) (lf 7969903275824812474438) (lf 3326251) (lf 3326251))) (node (node (lf 1220629) (lf 963886874261880856) (lf 1220629) (lf 1220629)) (node (lf 11732417495893667069982) (lf 8412679173491640680512) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 108203214782563847118798918) (lf 675621314945531924) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381)) (node (node (lf 121506572230805) (lf 1116978477548503068) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964805) (lf 8634040113371674230868) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943791) (lf 7305631313796454940698) (lf 16040943791) (lf 16040943791)) (lf 125351036649483)) (node (node (lf 88859811120685952419553286) (lf 117653516156968) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 990910679573217428) (lf 7305586267904576503816) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 210014640652350) (lf 792724800862027814) (lf 210014640652350) (lf 210014640652350)) (lf 1026926274868150283)))) (node (node (node (node (lf 286739) (lf 128649974579211) (lf 286739) (lf 286739)) (node (lf 10920940888539839889416) (lf 1053967664244621352) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 135804653068487) (lf 8191093033839028895752) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244303) (lf 7969786166841337839658) (lf 3244303) (lf 3244303))) (node (node (lf 1400971) (lf 126450682626072) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 100060658991158) (lf 12953460909) (lf 12953460909)) (node (lf 122610177982622) (lf 828747003226963980) (lf 122610177982622) (lf 122610177982622)) (lf 3522881)) (node (node (lf 819742003734659206) (lf 864776894657396764) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 869299194036617376) (lf 136347495530568) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500754985) (lf 972878684514615316) (lf 66527500754985) (lf 66527500754985)) (lf 3252619)) (node (node (lf 12819112095) (lf 9150566931048665137180) (lf 12819112095) (lf 12819112095)) (node (lf 128656485138570) (lf 9150639020528540401750) (lf 128656485138570) (lf 128656485138570)) (node (lf 2023635) (lf 891813892027105312) (lf 2023635) (lf 2023635)) (lf 105557411561483))) (node (node (node (lf 1597603) (lf 1053958870097805396) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 8412580083304722071596) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865737) (lf 792708308187611144) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162395) (lf 891817192172601406) (lf 3162395) (lf 3162395))) (node (node (lf 385035) (lf 954863182198259736) (lf 385035) (lf 385035)) (node (lf 105015777091751) (lf 9150539923744552026166) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789635) (lf 828753600296828940) (lf 15369789635) (lf 15369789635)) (lf 3440973)) (node (node (lf 10330573011789929414664) (lf 8412490002516081475612) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15235342531) (lf 1053967664244621384) (lf 15235342531) (lf 15235342531)) (node (lf 131407411962059) (lf 720658410730946582) (lf 131407411962059) (lf 131407411962059)) (lf 3539325)) (node (node (lf 10625612834976808763408) (lf 1053936877918584872) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5839167571) (lf 5682227753418909384712) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791)) (lf 136347495235595))) (node (node (node (lf 11074183301) (lf 1035953265466703883) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 1035922479140929580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12765570287955624935450) (lf 8781532959386884407304) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211559) (lf 891817186803892286) (lf 3211559) (lf 3211559))) (node (node (lf 3288604689) (lf 119852807815192) (lf 3288604689) (lf 3288604689)) (node (lf 12819194011) (lf 981890277923455040) (lf 12819194011) (lf 12819194011)) (node (lf 125909316706469) (lf 7453367388276404027404) (lf 125909316706469) (lf 125909316706469)) (lf 3359067)) (node (node (lf 15944730714125) (lf 8043645193033766928412) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 1035947767908483148) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 7969876227838769135638) (lf 1941739) (lf 1941739)) (lf 100059182202891)) (node (node (lf 11611185315) (lf 1035933474257109032) (lf 11611185315) (lf 11611185315)) (node (lf 102762974726248130400632900) (lf 828743704423596040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708208312) (lf 882795693897973796) (lf 136905708208312) (lf 136905708208312)) (lf 1116987274916986924))) (node (node (node (lf 40134926082057) (lf 954848888546885656) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468655) (lf 8634058105779951190060) (lf 16040468655) (lf 16040468655)) (node (lf 6241820701) (lf 6272559594774731063308) (lf 6241820701) (lf 6241820701)) (node (lf 3522861) (lf 999907975907491910) (lf 3522861) (lf 3522861))) (node (node (lf 117108525670547) (lf 1117009263874179096) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691372703) (lf 8412697187890150195264) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143526567) (lf 7305604288900155785236) (lf 131407143526567) (lf 131407143526567)) (lf 3408231)) (node (node (lf 990879889489084556) (lf 1026906483658948636) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166964745) (lf 8634058127770183745620) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958125) (lf 6125057710773940551712) (lf 1958125) (lf 1958125)) (lf 136347495104523)) (node (node (lf 819750800901554310) (lf 128649974612008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 52232775721031) (lf 7305604282303086018568) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163)) (lf 1116998268757737483)))) (node (node (node (node (lf 1138821) (lf 116553870311435) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 7084369473998944649260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8191327264458147414166) (lf 828753600028393480) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178773) (lf 891813893100847152) (lf 3178773) (lf 3178773))) (node (node (lf 80999653353768227677749252) (lf 864785690750451736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1507476) (lf 1035927976699035702) (lf 1507476) (lf 1507476)) (node (lf 1826977) (lf 7969687071156861091852) (lf 1826977) (lf 1826977)) (lf 3227975)) (node (node (lf 7896026205551422750854) (lf 963856087935942684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115221553312) (lf 1035944469373550664) (lf 106115221553312) (lf 106115221553312)) (node (lf 57731139051561) (lf 7969885233938512265236) (lf 57731139051561) (lf 57731139051561)) (lf 3449251)) (node (node (lf 14966579355) (lf 8634112140179386712092) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 9150621008329054142554) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 7969849211738563002400) (lf 958565) (lf 958565)) (lf 5100601355))) (node (node (node (lf 1409359877) (lf 1035945568885194763) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 94563100852268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12691760790363645214744) (lf 891813890416492552) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293467) (lf 972885284000301124) (lf 3293467) (lf 3293467))) (node (node (lf 81605370723245044590002182) (lf 105557948629016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669479) (lf 8634103147273783115830) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007331) (lf 6494019602851450667020) (lf 15504007331) (lf 15504007331)) (lf 3375445)) (node (node (lf 85232590831888008332066826) (lf 7084369465202851627036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 1117021358502264904) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071986469458690250) (lf 7305658333195195957270) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3441023)) (node (node (lf 105563922088092) (lf 100060658843688) (lf 105563922088092) (lf 105563922088092)) (node (lf 14698586323) (lf 6272523563778688778248) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 8191102056431446442020) (lf 16577781943) (lf 16577781943)) (lf 94562832187403))) (node (node (node (lf 73735) (lf 1053968763756265483) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 8043735273822407524396) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066955) (lf 891787499989942280) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 8191246189211708604484) (lf 3326247) (lf 3326247))) (node (node (lf 5570224147) (lf 136347495497752) (lf 5570224147) (lf 5570224147)) (node (lf 1392794) (lf 1116998268757835840) (lf 1392794) (lf 1392794)) (node (lf 125909249589412) (lf 7969903243938975268876) (lf 125909249589412) (lf 125909249589412)) (lf 3490139)) (node (node (lf 85837127537679366701088780) (lf 9150449837458353291292) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821732469624815622) (lf 1053967664244621388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941677) (lf 8191246163922941165590) (lf 1941677) (lf 1941677)) (lf 9328721944)) (node (node (lf 15369347237) (lf 116553870278696) (lf 15369347237) (lf 15369347237)) (node (lf 119311307530437) (lf 8191020976244990836744) (lf 119311307530437) (lf 119311307530437)) (node (lf 892989) (lf 972867686445547556) (lf 892989) (lf 892989)) (lf 1053942377691824182))) (node (node (node (lf 79791760605869319544422404) (lf 1035913683047514136) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 14832853149) (lf 7231790286609372577804) (lf 14832853149) (lf 14832853149)) (node (lf 3326257) (lf 999917871512141912) (lf 3326257) (lf 3326257))) (node (node (lf 14295408773) (lf 1053959967663112216) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 8486529200181396406336) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 6125039689778361270292) (lf 131407143297191) (lf 131407143297191)) (lf 3359083)) (node (node (lf 2214846491) (lf 7896161312436369653788) (lf 2214846491) (lf 2214846491)) (node (lf 57729259970569) (lf 9150611997831264501844) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973843120) (lf 828753601639006240) (lf 15973843120) (lf 15973843120)) (lf 864776894657298443)) (node (node (lf 8486322024707295297670) (lf 1026937269984591912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 65427317907479) (lf 828750301493461000) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178761) (lf 1071957877524906022) (lf 3178761) (lf 3178761)) (lf 116553870278663)))) (node (node (node (node (lf 1204359) (lf 125351037075467) (lf 1204359) (lf 1204359)) (node (lf 129204227498147) (lf 8043600165833586163756) (lf 129204227498147) (lf 129204227498147)) (node (lf 9076798001593970114710) (lf 8191102041038283653128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211543) (lf 7305793455477668479024) (lf 3211543) (lf 3211543))) (node (node (lf 85771370446980) (lf 963864884028997656) (lf 85771370446980) (lf 85771370446980)) (node (lf 1499191) (lf 981884780365316150) (lf 1499191) (lf 1499191)) (node (lf 1777825) (lf 7305631306099873546252) (lf 1777825) (lf 1777825)) (lf 3375433)) (node (node (lf 18143619768329) (lf 1053928081825529884) (lf 18143619768329) (lf 18143619768329)) (node (lf 5570617411) (lf 1026938369496236104) (lf 5570617411) (lf 5570617411)) (node (lf 61030076604459) (lf 999880488116797460) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 864785690750451752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12249124504285601103884) (lf 9150639028225121796196) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8121147479) (lf 8191237162221244547104) (lf 8121147479) (lf 8121147479)) (lf 119852807553031))) (node (node (node (lf 4630618117) (lf 1117010363385823243) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 1026915279751938092) (lf 130304007577771) (lf 130304007577771)) (node (lf 16711885015) (lf 7305766411889671651336) (lf 16711885015) (lf 16711885015)) (node (lf 3473693) (lf 108864000032838) (lf 3473693) (lf 3473693))) (node (node (lf 1433735) (lf 981890277923356696) (lf 1433735) (lf 1433735)) (node (lf 1107989974287310998) (lf 954868679756546112) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1876069) (lf 7231916387398939181068) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 14698127515) (lf 8043600157037493141532) (lf 14698127515) (lf 14698127515)) (node (lf 125908377182403) (lf 1035944469373550668) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071985919098699946) (lf 7969786155846221561878) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9059893259)) (node (node (lf 11208532131) (lf 1035927976698888232) (lf 11208532131) (lf 11208532131)) (node (lf 14430134467) (lf 7453115184498247565320) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164312) (lf 828759099465662500) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 954857684640038923))) (node (node (node (lf 1122439) (lf 1117021358502264843) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 9150539918246993887276) (lf 4228243499) (lf 4228243499)) (node (lf 999920078253867162) (lf 8781623031379431981064) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162411) (lf 972885278631592004) (lf 3162411) (lf 3162411))) (node (node (lf 10403111059) (lf 125351037075480) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 8486457142587358347328) (lf 4094009373) (lf 4094009373)) (node (lf 61029942616135) (lf 6124994653782087483412) (lf 61029942616135) (lf 61029942616135)) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 981870486714122268) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117661100425350) (lf 1117021358502264908) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449960527) (lf 1071939182069088278) (lf 7449960527) (lf 7449960527)) (lf 116553869885451)) (node (node (lf 56628540153895) (lf 126450682888232) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510599237781) (lf 6493929528659879837704) (lf 121510599237781) (lf 121510599237781)) (node (lf 1933532) (lf 828759099599880230) (lf 1933532) (lf 1933532)) (lf 105558217064459))) (node (node (node (lf 1122438) (lf 100059182333976) (lf 1122438) (lf 1122438)) (node (lf 1450033) (lf 864791188845625398) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 8191020978444014092300) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 47832447000599) (lf 1117012562409111576) (lf 47832447000599) (lf 47832447000599)) (node (lf 1441187619047702576) (lf 9150620994035402981440) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1071983720075411622) (lf 7969714097152671875092) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506539)) (node (node (lf 2080595991) (lf 8634031075386093895708) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 8486484176279750525014) (lf 1663051) (lf 1663051)) (node (lf 958515) (lf 7305676353091263610912) (lf 958515) (lf 958515)) (lf 981870486713761803)) (node (node (lf 26940786663433) (lf 1026938369496236072) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311441748119) (lf 7969714090555602108424) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 7969876236634862157862) (lf 3293449) (lf 3293449)) (lf 117657073008712))))))
set_option maxRecDepth 524288 in
private def p30170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2237ac6850de91b7636e87068db71c1436d46cd8e0a1b32325c7050c95176e39785da8e571cb42ed47258e4a176a391c7230bb51ca639585da8e1b1ca42ed458b8e1a162a7d4c18104be0b9a789c05b1e253c9e06a80591e4d3d7e0318f5e9de711f47794f038b623c0a76ec08f1db93b660478ed88143022c0504e9380c63a4a0f7c06303dd0e3e048838e83ef018c0fb41f380c607ca0f8c06303e107d603181f4844f023c113436180ca0d82087c061021d04560308114822f018408b407f80be01fa04fc08b013d0276045809c8147022c051411380c2044a088c06102213a1e0468e86828f02340a3436380ca0d8a7d3c5af0b913e961958eba9cff018c73f4fa384f6030a7d0c12b03593e7e0c68f2380c23c8a7cec4b9006119b6385866c9e8b03347a24f9b80c206340874f998b6217227b4c18100b60a8c7b444838902120c7a44f978936177a1b2c06506c917860c8848e8b8717842e14f6d8aa60932341c6dd0d0519567b686548c5f1c7c3174f95805a0d2a7c9c08d032e030a7c8c1bf03b5184613a856c816f184405b4f7f808201f2310c04500f9183e02b80b700ae183c38786211efe04027c7c38113b53e360438f489f171a4c2fb46958c621a527c0c31d1f013a462ca8e909e5b3cb405b4f1384ba3c4a390c6950d531c843544f89811e09a4061439181220e42305c057016e182c38f85f700ea00147bc4f33816e3ccc0814697816e182c307871f0e1e17dc34b8073000e0d4a1c9c09107253e1e031826b01853e161f68f489e430a8c7904f8385463d2204dc03501353df606683a709c63df230ac615016d3e0628f83889eff0a7c0f74f7d84160dc42f6c0570bd93dee30580b69ef33c540f14f7780ae07ec01c80708ce717ec3394f75823e032c0ff82571e413ce602b803b06ee01ca790c0570bfe1b7432a81e1001e001479045ff80ae17fc3128f389e5b3cb40f346818e0a1a027b9c2290521199636e86649ee301840cd840302213dbe06c8f168d3b1a1434e4f6d8dba18da794c1bf1e513dae2fd86069ed303540804f0b80c63c2a10ac08704293d9e7ac820d0cb61c627acc5951eb13d9616d828106093cc604582451e613d8e38a86889ec3072c14d4f5f84d607ba7aec5c11eb7176c38987270e49196e385865a9dff16541d8843308ce3bfa2f9c5f30d7d3c2e1358f0a9eb3166c2e04f578e6a1b4639386d09eab3cd433147158e2e1c52309c613016d1b2636486df0e751ae639386b89ea706d418a4f518a0e3a7a30cc6190e4217e27a7ca71090229a278bc06103323c5a32fc71f0cbd3d36249841a8ca31c3c3284f4b8c9217ee38785fa9e8b016c0ff8f449e93016405b8f3302113d1e021807c9e8b00dc03846058e421812788cf11050d3cf639885e89d47165477e87318bb63a8c3984f3180960272330c7210cc13cb679886508c9b06d418b45f180b63cf22f7c69d016e17c430a45eb8c9a19542f585ef0bee1a6c7964f438c1e02da2f6c0b70c16183c2f585ed0bee1a5c796cf2d00e93d0638786969e7f195436e869a9e7b06f40f14f3b863a0fd41ad4f3980e2000c080407b808601ea79bc09101853cbe79780b69e6b1c3c3104f338c423cc6387860e9e5f184476281008ceb17bc33a4f2d800e0d5230ec71f0c393cae02c80390196047c787c071016e3c3c2fb4f2984ee018c15781ee8c6b1c1431a4f1d9e3a1932793c17f02013c9638f864c8c631c8431846938e3e1a4a306c0b70c621c843064f2381b2043a311c6230e0a194a790c10100e23c7e30e8f1d8e3e17da78dc5ef0ca93c6639a86f98e4e1be278bc2b1021d3c5632a80b70bde184a789c1bd03c13c4605b86711e1f1c7c3054f0d80c609dc785c1bf03dd3c2616385ca9e0f018c13b81bf03e1011e023807c9e0b0b842f34e918b363a42781c43d0b993c060e385929dff0f4435f85c30be717cc38d45f58e2217d43988efd8b3617a277dc5b3058e173277cc0e71dd13bde75e80309deb070402581da9de70ed421e8eec9de3169c2f44eef876a11f4776c0f507cd19e639986789dd716542e14ee9858e0a5a773c63d0d771c5c35d46cf8d9e1ccc31c462b8be618aa772c6b71dc71ccc3674ee18d6e1b0e39986c29dbf0a340614edd839209d41134edb81fe0fea76cc271044d3b5e22085c88553169c17182a89dab166421183af079d3b4e00c802d06893b46028834c9d9f070416b4ecd85a60b5c04781c104e6089a765c32b07193b26048832b07250d7e03283610b6a0d7a763c6991d8b1c143114ec3811e0b5a760c59709963afe2ed86e50e2e1ca275ec1c30b253aee032835e9d7303741e34eb78b1a164420c45cf8b5e173a20ec0d901f10e36048838c882f10742c784169d6b12742ef4eb38922177a758c419082e16d47564eaf81220c941c64ead80ca0c8c1b04eab80be0d8203ec05f00f93aa61df83c11d4a0a52753c5db05fe1c9439386869d4b07640e980309d471ccc3914ea18a8a0e042924e9f8b2a17042638e9d8e261b8e39386e29d3711a42a682351d33176c336870b0e553a5e234838108a13a5607982969d2713dc73f4e918b823a3e2f38e8d8e223a2e39987309d1316542cf842d0b853a1e07181469d0b16442c7850109f609e40f74e838b2a16842e14e8187720eec0184e7f838a09c40fb4e7d83be08322dfc5950b7d) (ReplayFast.packedGroup 6 0x408442b909d0f92154c2ef509d81ce0214041909ca143423c1a683e300a2427e8408346a13b427416f9054a13b057482a4ed187c640ca1a6d08f101620b4768903121010d0e1a1801d0699426e1928344a12f17242c684d4a11f202c847882d2062425c2ef50998d7e1caa84bc80b211e20b40449067010615044108337073a1aac37b901aa1231554848509588621daa818c465206211cc23d86d3104221143c286bb066e0ec41e9909381d21daa848c4d30b1a1722847c47920a221141f383ad076a420c41b86d30b4a1204363908f07f6163c81a885b0b9a40d442d876b01fe0b1c3ea508f88561daa828c475076e0f9a81ad0350e264142846c543204140d636890310df240d2845c221211304fc16b50878d721b8c2628587079d4216236833d0739420e0428089075a0edc1da8845106e114e2408452a10315542ef507f876e0fa283ed0310bbd41ee0eb829aa0f30b6c16f87eb0f0a04fc14b816d20ef0c241695075827e05c2839c55b0bc941c62dc841ea0a3166c40590511dd541be39486fd0a4d41b62c884d509a6014c1938344a0a34144210842f085220b441b847920cb0ed41f35051a0a24194835c82d20cf11b44105065a0a203d4830c78508e22082828c0e7010a020c82885d720c2057483350618c724144771903120654146830884501ce41942ef847920a1419e3c29061108a039c07a9051905a1dac2199050a0cb41844228595010a022480d85570dfe1bf43e486d70e520b7c80b9064a0c31654044808320c2417c2aa901b0aae213c37f86fd10421f2435990670e5141a611082d6a0cf0e7416f833d20cb1e14831c0f5105941862a0905f88e6177a29bc4ad0a6d4176170905b827e0b4a82cc1b50625415e25784d2a0ab03d43c250538d7e1c6c7755051810a022480b83b10da6413e35d83d0a09b0b84169504b8b363baa824c477208f04fc22f5045866a1312821c4b1095e00c2820c3b708b940fe19e882ca07b0a2c061501788ce405a81dcf63060140e60d880c2a06f03d414d50358bbe406e2a0901aa06715042ef5031810a0224232847308f2211480b882ca05f0b84180502d844214e2815c4650bbd40a616f87c9204f088416850258382089a811c857109e4086044808720311eae11c81cd0f55407e38a86faa03b1c54775501b8112021c2aa854f109e215c80cc4a70a4d405e1d884508c7f1ac431f469b80b61a6c7a08f1b1e86002c0f1501581120e94353501386463aea808c04d013d403e18e8371201b0d547c58074a0170644061500980b20fd43858ec70211401e30e8602a00b096417e82e6a00700ec066820b06ee01d2800c4b30a6d3ffe12c82fd0c261a0c1734ffd88f605ca710cf8b00e5387e7108e2506ea387a710c36b06de388222cc4591d0d3f0e04b8fc303593fee1ff845c9ff3064c0874ff7830a0a8c0804ff5877a11cc244845c8e5f09740de82a30e5d3fae20381131fd63aea7cec4bb1f393fce27684f30b253fc6222848e9fdf12f42c94fed88fa177a7f5c2b91fd30cbc19685929e3b3c740f14f6985463da431181e09eab3cec1a24f3f9eaa08620f2cf3f03c93f9e030819901853f960398f6b9ed602627f1c19b021d3eee2a78fba9fc3006403e4fdf895a134a7eec0c1036d3f6e2ba85de9fb315d475a4fd785da030a7eac26d033a030a7e9c19d1f453f4618c83529f9f0fb40884fcd8ac61a1432b4fcb81b2045a7e4c05306893f1e0cc80611f453f16088802d1d753f0e30286469f833cec1a44fbf88da176a7dec25709c2158a7ddc4ad0a793cfe79f83589f73153c29e4fb79e9606b2124c2490bbd05ae0b5809e9f6b00bc1a34fb39d7a076a7d8c1030c3a185a7d7c3f502113eb620181149f570c8c1b24f8187da13741b24f7d8d1e176a7bdcebf09913de619183469eeb176c34783009e770ca419385929e5b01c478f8f269e5709ec17a47338e66044233ac67505113b0e08f8f268e6716e415e472f9e26193c33082188e5b079c79f83548c1f018c30744838312120a393c05b1ef11c9602d8f2c8e3f095c7be45eb80ba17aa38bc1791e55170e2ca85c28e1f02247c0470b87463cea384c08d1d851c1e03280c28e0b05e47ba409b8106026a03ac05700e901c602b807080ef015c03b407380ae01ca03cc05700f113262cb84c883c3016c0f04217810e085a09bc085026d04e6042813886af01741ab435580ba0d5204bc083012d0e1e044838686a701741a9435b80ba0d6a1acc05d06b1079602d81e483d3016c0f441e380b6078a0f3c05b03cd042602c810882070164081410580b20412083c059020d040602c8100870b02241c24099810602621eac59907a90f4e2cc83d287a316641e84219810e08621c4c089071117062ca85c08b8b16542e243cf8b320f3a265c597099513162cb84c4898f165c263407b80c201ea378c7170de11b1e38b86c68d431c5c350467d8e2e19f2314c7170c511b9638b86e48dbf1c9c39246ad8e4e1ab2335c7270cd518ee393863a8c371c3c30d46a78e3e3dea348c71f0d4d1a3e348868e8cdf1a44337465d8d221972321c6910c8518b6348862c8daf1b7c36b46bf8dbe1afa359c6df0d651a9636f86a48c831b7c32046fd8e161bf2379c70b0de51ac638586b08d471c2c35146e78e161b9a2c5c7330b151bde39986f68ddb1ccc37646858d0a)) (q (ReplayFast.packedGroup 6 0xf3a6f0c5b3058e45226d9cdb3040a37826b9c1f903f630aa699cd33181a047c6b94d7b9a72047c6bd516580ca01848b1c3b50835458661c812117c1457e08c8be0a2bb457408f812519c5457667d811b1a49456e0f48623021139ee73d8e6f09c239c273dc4e309ca39ea8acc2e31de21cf617f868f0e7930be0fc8c2ea2af11dc09f816c9b330a8c6cc515597e608045fa4d758406082c6ba5153847a0a428a8c4770bbd453e6868bcd0406340a8a6c7690ea60d443b04dbf83fe07ec6df514b83ae0a528a4c06300c20b028a3c4ab0a0114d6299853509f540160bd9004a28b095c39345eb8bd6078a8a1c31906ce0d4a8a0c26503c536266c481ff1af944fe78081eea27b112409c513b82fe0354084513980b2061c309513786120b4289ac3330b253f3622d8eca8ccf09740f44283830a042210bc0890a3e06f410b8fcd03c5085e14182170cce1a142b14283850643968728562a26740ec2e251318d761a22897c7290dfa1482896c6fd0da944ae03181f1004e030a894c7130dc61312367c6cf02b5449e2a6839aa24b0ed4891c5b90b25446e2a4911aa2430ee41a3511f8676447625384c4a2370ce428984c4a233063c830511185be444288bc5dd02de05b402480a0a22b12ac26951138d661ba284dc4d509a6014c84d51118a9a0254887c7290d620e7a886c5b90829442e078829a9f2b00647ca51098a960b6c0e682810475441e026809ca20b305c6f5836b1bd9440e2ae84e8a20337746f7851f1bed43fe2d785ca9e3b3c7403a4e159a7a377c1518e14a1af11bc07490d6a1fb073426550fb81ce0f4287cc091011a11dc23050cb887e432a87bc0f9052d43d635f83cea1e7156c2f350f18a9e43be2b28576a1db1b7c676c7130b891f2e67d8ced029a31ca3e3c091011e15242a287c71f761f2a867c08b011e156486750eb8116023423e80f502e14376045808d21b943a60738170a1cf11e421d9064a1cb1b7430950e399ea053463550e1a03a1c3286fc4a7098d437623d81b502dd436e3868715209543661d883d0a1a70244046847521a5435e1d7842707a13b8623785ad01fe109c07483fb1dc20f4286ac3810a4d434e1db8462a1a31ca437384c4a01f0e8480750cf83ae093a398c7310bcd43362f983d0a19716c42e6504fa09e1c3284cd099079d43260a78ca2a18f09c40e281f0a18b0ddc10484c313b9430e79c90c19e3e040285fc26b0e4142f64fb89e50672275a85dc5470aba1b7c39a90a6a17307242c950b78b26072416b50b5810e09543094721837e07c21c4c3a1063a0d6c3908388a1670c3414850b1874a0c74272835aa15f13941ac50ad81120e8c35350ab84c606247a150a98246041a853c5a30bcd42960c780c2a14700b48118e8101f1428674e85c0a13b0b6c180458580c2161284ac3bd208d3bb623d843b076a3bb2849c4a70991423e0298fc0a1074184061808d05ad207683e87f10676207283ec33d066e201283ccd3705993d6e2ca8e8305b63d6a710ce2106a53d5e63e812318c9356e7ab844c8a7f0e3429f4d378b6210fc2e4458580ca105a156cd591ab6138469b42a7854e1614156506b88920e12833c43d0689418e1368290a0c3023c13980c2a0ab3abc63d503f84ee07ba30cc375079a1864039503581a6035463346198c3203aa799c0591e6540a60298030a04712d4810c5b70b25045e0c980df022d18fe23882df012a0e7c31f815c9da3148c42dc2e110af084c168484f85d20b42422cfd5062d20de0ef8de8905b129426347eb8dda1b823e4c4790bbd1e1623c83e48ed716cc2e547438b363bfa1a6c3bd08bd055e0418085206a216c3b58785106e1d0c3808643069a0b7416f87eb0f920b2c14b80e702ae0684410c28f062d0d363a1834d0dfd1d0e410876b0f0a175c16f87430f9215542a99022904320841a6c34d106e1904041876b0f0a02140ae876b0f0a40d442d8441212620b2410c837104221144168599109e1d0c395484f908a20b441085d7106e1dac3c28085010641f436c864321260572422d03510b611041a647438ed61e1481a885b05ba0b7c3a187eb0f92215c1659021052a075c42748378ed641823a1c76b0f0a40d442d874301020b7416f87eb0f920b2c8148221052e0a5417682d7009e073c06d8031028e12e41c5853c90431dac3c285410aaa213c4108597204211c442b872b0aa60b7c3e4476b8ed60d323eac47b0bbd1dae7688845084240d442d8085011210fc220876b106e20b42d283af0902405c36986d70d8e1cec1fd85e901f603fc17087d50b660b1c15f501b84e60bd2768d01b08ee3b44410846d20c5406e80d903510b640c4835501b88ee177c2a085570aaa406c3e4884f0dfa41e42cb8728a06311048284ed18112020c2ef85410aae155480d87c9109e1c0437f88210c861acc84e903f0739202e2a785de8f570cac1b0434d901640d442d874301021eac76887c9069a0b7c16d87850fd606d416584a1062e3f541894ed190161eac355c5570bbd0d3640587ab069a423c0738ed1109e1aac818882c8d570f9484186d50cda1aaa818c54b0b2e419c19d9099212a0f52768c80b21021eae23c903110591ad684c83d48d57152c04180870f550d368478821069a1aac23890548d57423c410834d1da20f8c19a808901060e7435586b50dee190c850833f109e) (ReplayFast.packedGroup 6 0x359c0a3847302a2177c8b78ccd06ee33521e6c149002a027a01ec06500be0a840308c3717ce034c1ef803d18a60f345fe811902f2040c79a86490932185c06385c28c2f126402f806500c22f9c0bc8119035a05442e1cd1f17790f3602f8065007a127c629403d80be01940118015007a0f241e68345188903ae2c28760807b017c032806117ce0474073869f007a2ef400a809f00be01940308be7023a1084073875d0ec211f4832403d80be01940308be701a600f45f7817f1f62170a01ec03d00be01940308be701a6018c60d80bf017a007c0a3814901d6185c30d861d0c0e3fdc0818c3f014e05e4167809717fa3094114822d216630a234fc42100ca018482888250912105a2e1c03d029e03aa1fbc023002a11e41a243df80be01940308be70542039c1ef8bfd02321cfc2498c5507ee017c032849318aa10842e1876d08821d74032805f004600543ac8345066e31122e1c06500be315c03187650a1a0cd43b4837b09fe1a7c351855b1d161c642e185e68e7f017c032806117ce314c1f88429084631543b6875d092217242c783e687bf017c032806117ce125c24f8c5507e2314a150c73f1a2a1d04032805f05420a9424f8bfc854b017c152849f17f50a9602f849f06d23002150c73f1a2a019402f82a110b230da150cc190e7e1d04152806500be12641508c5702fa177c05f806500be015401085750a9e155c2b78bed1852089c62c8c5104ae30941d584e1042d0a863a08d150e7e12641528c1900ca018c2ef83df08760a8461084e307ea20d42b784fe85431d0439f8499054a347c0be806100be2fac5e180c705410f7e68a873f00be0f7c5e8836917b10f7e60c873f1a2a1d04152847f00c2017c14983df09c60da45f28c0907ea07f43ce84431a2e135c426806500c616d4280479d887e1e721efcd150e7e017c62687410932177c2aa88148543020c3a08d150e7e0a941fa8819074e3064210805f00aa2e945ec83df0bbe353421d883d054215bc6314d4d80be313423f84431a2e0a4c26b88149033017c21f8441189a209419b88189843018402f8be506d22faa60cc73f1a2a0194031805f183630641b48c208e7f0194031873f1a9a0ddc70387411ab2395e24c85de9c670a8c3824dfd823e3edc03843df803e00541ef847b01f135666a683770e7e1d0403280611ab2127c6d2811f00ca1d1c0ff85751c4d35360328d150e7e1d040318dfd00c2353424f8d9b023e38cc10187468ecb143428987690eca39562aa91149c67345439f80651cb11cfe1b8836b054a0e9c68a874100c6018402a8d531c02061c1fa849f0932368408f873f1caa3f6c7114d518376078268bc06500c216442c6841e9a2b1d0424c917097a72f4c61b83751c652f4e1b7836718691d063a08023003e005423d8479068a2f4c07c8d149a27167c7754bd3803e005407c806500be345c5e983751a25345e1b7836717a13456032805f17aa345c1b58d148e8301846a88e5706e20dbc6ae82a51fb6354472b836b06e20dbc799847f0b0a397c714916f0e823ad408f8daa9e67018c7044d559aaa0de46ac4e259c4a0de47134e579aa201942ef916f06411d061d38055030e0fd43a08e55819a07fc12b86a71e6617dc00180709aa30a94032805f1aa2314c0308be907ea018c60e8fdb185611fc2c28c5d04021e726a8d17100ca017c6cf8bd786da0dcc6224321864239541bc8e5886430dd4190482986d60dc41b78e5e854b0a944148bd71cae0dac1b78f771aa2124472e4f7797ae395c4148f76a1b306f43934f7786de0dc41b585df22de397a72bc82917ae395c03284911eee39b41bb91711ca917c612e85f09eef2f5c1bc83751052395c248806522e2396272bc0651cd60de47374e3d8bea3d626a8c023002a0f8c1a24bd790522f5c032805f1aa238f41b683731c0a311271ecd511b3e38168b78eb29ba308c47884d9f80ca017c6abcc5706ce31326a8c49100be019462985df18ba45bc1b48c489a3f005435580a09a3307e48a24bd780be019462a8c5b06da3182414c2a500ca017c011801517ae124c62a8c6106d234646254815903a205419c88289a37119c86c4bd797ae0dac1bb8065092639ba5ebc2a50926008c00a8bd71a32127c6cf4bd797ae01940318061003e00540658d1f1cae38f47028d5707c205e407c82930292346c6e84d1f86e2347c1f08e629a3f398c01180150689346e7db8f7697af008c00a8bd71a330f841a24bd780c2124c24f8d51023e367a42ccc3b06d230d22c5cc4906d23172190c3771cd90c7e2dc82c2854b0a9402f806517a6346468d83790926345a152c2a506e20dbc68e84931a3d0a9602f8bd700be0a941b68bd8854b017c2498bd4854313941328f431e820d6c0088321063e3d2415282a10b7e162c388484d909a21628bdc4a70a86131a8bcc4ab09a921362868513109945de2c8858d083530be6178c20a2cb098c79045038b6a459227fc5030b1a13fa6c6cd43023e36326b3d1771ace053c64f517782a2052c649517580ca0184695811b19f945ce2cd85e4a2e3177c8b7c023002a15541a34bed804645b21c2c31d07092f1e23a85de97632ec45e48bad029a2f1a5d8d16f1762053c5f6516f82a2052c5d7516d8a9e0e3a806c013000a40328b5c55509a543f62a590fc859316cc16485caa2d315642ef5167875e))) (q (q (ReplayFast.packedGroup 6 0x1a243148132a21b0ef488651a99fba0a4284cc5992131469e1759082a34b1a8c15e51a38d8218b40995113834e3d92264c39d222613228b7c59d22dd4686025809c9b670cf42a285990e561c346d986b30dca0e741178828a26b0cc489a519f8e521bf48ce51958a8646528cec4a90aba14828cdc6e51051466617482d2a32f465c2a5854914a1465e53a854d16ad46562a385451499464e74c8238a323025439586b30739463e025809ea31b26042388b42a3172b2c238894aa3130b8c18051878a8a150c5ac518586da460e74e85c4a3031afc1ea517fa10e33b28bec333097945d61e2814508bd45c60498250a2df141c2e0514d8a920a928a2c5b509f54506195838ea27b0bcc168512f8b36168c5ce512985a206540a3511f894e150c88acebf098d44462538543225d432621488d0a15f14642868a0c9ce3157473850ab8902112a84ac5a509023cf2409c03d10251f6601e87d8a1270b8c76e480d807a203283cc55d172141ce09a816ea033150c80c50478b4e0b8c2f3500d8b6a1052804c3d31ff31afc3744c5198a215ec2be8527225a1142628c72320de3b8c6284ff786660c942694ed99db21cda7e1c5910b1a10527dbc2bf1f63064c06f81469f4304d41694e7189020d447384d55890235527bbc0311ee70f042c94ee58762405c77283ce9ed31a3c17f4f45a10e1c4a799c0e91dfd17d62fa8eea9e570d442734529895215742944ee18dfa1ce42f34edda0763a0a76cc7151eb139a60c580c29ccf1b7c3898f589cbf166c74f4e258e2616fa710c03d0ef1381601e87f89bfb165c6d94dc184ea15da6d9c543094e41ba6d1c0cb1bf9367e23891109b13031c7e143f7874e0fda152c507054935d66ba8d889b2b016c8554d8581963e8231fc54d0c7d35fe0c39008907b098c7b448298a8620f20b1c18b02c50c8641483209af3060c89e4d718a86447a6b4c3a9215d356613690a49aab0ebc77044538766114a6a6c25f04291c3e1d0870e8e1701743854c4d88ee31323a6c4750e9934ae0cb86169a3f06340884d198a86424a68bc2e31de134560ce8f2a99a311dc84a4ccd81be3fe204dc0c5013514de2a885368f8f15343e34459832e11620b5c04902d5327e2988edc98b331640504c9787220e3c198904698b300741c74c5589ca17aa628c58708a1313609f8460988b100480945f38be63a223a6c13f0e9930960df81ee984311042e64c19876e1e12604c66b046d2fbe28581cd0a9620b232cc26b03e9083e28581cd0a96083c41686e30cb11a5e34b8001001a38825f6c1bf03e52f46256855109a92e9608f916490b303342f54309861241e2426c30d0bdd17ae80685ea8ccf06f4333483588ce20d241ec33d212520d6237846d12d92096437886b085e21ea2e1c5c3219235a240cc47907cd1e76474846b10dd1db62dc85b706c91da619e833b13a91d965bd833d16b91d8631181068ebb010c20e47598382076a3a6c3b708bd1d162c98f3b0e8312dc01846a3838a3b621efcdb303fe0f7a0b1c16308e6051a2f7c1b70522162e23d86aa87f309ac0f843f7810a01741f781830bde450a1b6c54909890a962ce84a522521702150c5491d3d03ae2729140807b018401e80eb05420a941b783711ab90a96030805f17d20d9c1fb8be4854303ac01e82a106d60dc424c80610bbe45bc6a942a181d600f472b916f184103ae075849f05420a9408d803d06e20dac1fb80eb01a6124c6d080cb0b160db2152c2a1007a03ac1fb83f902320a921fcc3f701d600f402f83f90eda10fc3b0849307ea312c1b48c6087f30fdc0758421007a0a84073806500c616f43b286a30ec2453422183f507f211e41f485bf0b1e164438885051d1641ca351c0eb08420fdc3b285c50e321a8c15080e721ce1d741be83370eb11cfe23383b1079d1a7e2f28e8d1dd5186e0dd8d188c2f116c0a34607860e0bd21b6c17901a60db479a8649035a0544668458b82f2032c00a83f706da3cd432481ad0292027a1b6c3cd1cc503ae1b6803d06e20dac1b78e5f007a0a841b6811b01d638142c545c382a2052c64b458b807a0dc41b78e7681d711fc1fa80ea86db162c01e83f706da367a2c5c05f007a162c1fbd16f07ee177a1e6c18700ab0fd4081403d879a00f40328fd90c0e389430385c3079a0a8401e861702360334073806500c6015434f873f06f2381c73482571e8a17dc24b861b1cdd1cfe08d80cd00ca018c02a8e031cce095c7a285f7092e186c735469f8046005475790510689186e0c390ac8c2f01940308d548c0f127c1e64287a13a0a1a2e1c3cd007a019424f8320879b00f41508065079a363c30b8d850c0e369403283790b86368a303c06501ce45d401b8c9f018a1a7c30d8607012e08a403280611a56018c6bc80bf05220b14183874d0546365230dc065193e03140318d7901ce45d401b861a8d3f019464f80c500c234ac06980631af2039c8ba8037017e359c39f8d95030a098c1518ff71e4218940fd86831ae20b9c17b8291045208f434f8d7e8e7f02fc0328307059e35fc7b9869f80c601946bc81bd04ba031410a86630c3717ec03882031b49185e150803d079a019407380631af207fc8ba874687bf07ec6e043cd807a0a841ef83cd024a1d1423d8d1e8b87126468f43df807a0a8409280e71ffa1d1405e8149003e0194150803d079a) (ReplayFast.packedGroup 6 0x119c77286d28d930ecc2408b1308d22a7446c86c915952c4e1d98481089a1b5c39d8b131a2e4ba450e4b13876649d4541437d8b2e0df45b08a6115ca49045a2846d23721afc95c437d962643d423688dd14962c1c6a9837d13d143d61d790f51496473451e8517135143d687a82db1aa64262589c3431625492623d85df1d9a492416950fb827647fa362c90915760fee23383af0b5a03fc95283fb026a1b140b686b921f54bbe23392dea4f32d9c55688ed09020ecc95252478762165c93c833b237e0f3c16d86b7248e2baa93ccac716460b6c96f4d5b85b649e22f2c5a509020ecc6ad85e4a5db4bb4233846916854bb65b8846d16a54bae19d8b0e8da7113436986bb0e7e0cec54792a511914b9e19c851721f9354e19e92e696272d845548b3b162623a44fa833901fe145c6a951c396fa2c045af82db23854ba622686d723722a0c56c92758b5a49d407f88baa4cf2e0c9338b52a43f0b6c90f52e786762c1a972c3b107662da296fc48125bd4b8e16d828123b544b68968e96a41711a490552e18b6a164c3a0c4b50e814b7e1d9872b212a1b5c1708fa108994b768fa8030a09b12048264efd8b3604fc23b82d305ae0b841098efca5b716848dd52d980a60d1c96bc02f03b51b262d280ff1a2e1b241fd52d58762413638987110da23a2c826844ca1bf150c0e690dea377129c2a191baa5a7166c2fa5183a306131a77eceeb0e261c4437c8e8b20323bf41bf847f08c14b4607f8d24a2b30b6c8ac52cf80a63eca966caf505b629c2961c59b027e0b4c76682e10536039c77587130e221ae474583d125863bf28ddc51523754b2e17a827b04ee13fa93bc1cd050249dc17f52c98cd61a1a954c13f2551486e909921aa58f0efc25a91e6a58b0cf48c08828a52f152c2a18a7ca437213c17482c50d464a5c2dc921aa58711fc1d69048a5831a4430152bf9dca289a95ec1cb254d4aee19e9052a5730cf43528f6107a94ade85b82d70b221a8c27e52b5a19a1712959c1cd1d3b3a742e250df8a2a437a352c5970d494ac62a5854314b94abe1098234a1bf16fc74ece9d21bd4ab637186b921be3d841e852ab859a0a5a84ec2db1efa4272952c5ad25494aa676692a7859a0a52930d2611a314a9607f92749ff33fe44145275a4ea1132931cff91a3143d65678ae524c60cf41d790f510514a8e07a82cb052d4a86163928aa53f0b8c17f529d85c24a5294dc3b30902113294cc0b70db6121a94bd1f305794a562d283b30902356c2f45293870242aa948c2e32129484e0159212a51b0734946437d8a2e01bc1be90fca51f10f4832528d850208d2945c0f5052d3d860738f60a51316cc784528783960a52942c11b1a7d4a0e0c782d29dc33b84940c4a70a4542de85b91f0a4ff3afc88e527d8cde1baa93dc2c7052949e619d91bea4ef1a1c3358234a4eb1b1c1fd527395de0b6c5355271a26a0e4a937d12d0a4149761e98ff92239466e31486888dd30e041cd46a5a3361c321bec6e90d4a0df28d8c1cd24b93b961c0833d0e7e3b9435e81350dfa46c416b526d88fa03d41f5829b24d7014c934cf3b068d499e19e921ea4cb46548cb5263945a07344e552619dc61b8292fcfe906c9447e2cb911ea4bb0cf439f8ff90995473619e91cca4b70284805816ea4b344c41ea51b98a8e46e2747ce8f1dd5495e14085db1d4e19bc42bc2e110ae08d292ac3bf1d49494e0708112a4a3039c14d524f877e164a926c7130e22492e37c8e8b1da1492614a82c72479491e2408ee308994916079924383b20a6a920cae505b6298291fc2af05a148f680d818f222d406e16b901b05a548ee2d18b20a2b30a048ac5239837e140276ac3371da948de0e0920ea46b12ac26b52338aaa45e2918c55509b548be19b91bea0a7414c39f522d814205c2915c3b11d2d48a600d802f0689489e2559020a44b4894286850f13ad489658b851913f13ac67cf8eb0a4470a0417f5221855e47ca90fc3af21311d4e01e87529dcb119c772521d811a009c8f8521ba3320ba409d8111057548662ca90e0a42f47c40b8921580360282909c13d23e1484677585a10b3e2a12907c269044d48361688c9f0b25482e3918ee31d2d4826192838ea40f12c42c94ed18952157476890a6a40b48142a2854714a5481653e854d16bd1cf639e85e6a4070ed421e83e4a4033aec28051ff833a0b4a855c3b3215543a604990e8a34b213c17491a48d8f1b1c36951fd8ab615da8fdc2811ecd47e61098dfca3ef09ac2bb51f58b6e12dc2c951f38d460b428dbd1b701b60b5a8f8c2d705a609cc11351ef8a26270a8f6ce9d0b7d47ae0288346a3d3165486d51e78b6a164a8dac5432369479617882d0a3c7033c30d51e18b6e1d128efc475076e4776029804f07d1413677e81352099476e1718ea6a3b30a0475351d796da11a459f4f198aba467478c90a6a3ab15142a18b3ca3a741c422150a18a86428488e51d1867246128e7c54b0dbd473687a911ca3970cec6b890f5a1ea1ba28e4c46708da2d328e3c2db2125471619e833b1619470e19e9098a383014c1a451bf876242628dec33d210d46ee0e68e9ea3730b6c39551b785ae44f40a351b58a8e28ba8d9c3f518fd46c61099018a30346043744db388da0b6c6d951af88da1ca2817c1a1205d3d46252859d1ea13cae254855d1e5546b62db82c0a357)) (q (ReplayFast.packedGroup 6 0x135425784b10536309e0768030881310241ff859296d32da46134de59cf239442f18e76985b30b46f2820b183d30b6100820318593d1601e87909dfb09e40f84e8f8b363a3a10bc265042d1a7e2cd869e9de30f8414d4ee5868a12bc26a4b69840a07e460b4abb95762da270dcc3b1c3607fc6fa4edb8b723dca76cc47d1d0200c407783e6984f377c6df8c268d2f017434b4d5b80a23d526a9c0dd0b25316662c8ddf0406309a64bc48d021a107a62cc2010416305a626ced922e52e661758fd697072e645c18431084622f25cccad9157e10ac45d4b6996d22b8a55dcabb084a2aec21988bc955f2abc212843311e12e0e45b842715812e068248c4d07860e3a5b7c59b21412aee56c842d11752abe474842d16c12a9e55d8aae91f32a9c47c8431084e2c925b4caed084e231a5b3cb67085e10cc44c4b67947210d444e4b45968a10bc21988d4968b2c6421a88ec91cf10bc21a88e6913f2d142128433113d2d1652a842d11392ce619d927e95772aec47b842311a92c4e2da84fc957710c42138b22955f2d9c476842b16312a9e5b488ef08562c6a47cc8d7084623e2551d02505a12a7e52f8a69084e229a363c5ad07660e04234848109161b1c2254a5d88363f8c20a4a099516231407f8aea938b00f43da49b7827e118a417c3b70f2b04fc8f8802f0f291ef647f846911c91e869308e968f33168c5c6479588f61b4e1c7846286fb0df407a86c506fa03d414d849f08f605cc025847b014205ca362c8190b1e49b2357c22705a117d607a92aa86fb1abc362837d08f6486c81985f50da6166c3ca87a114462a8c3cc89c08f43119c3d085151d061c4c8e290868f434aec4f747998a2a46c23cacb51156a282419e846d0a2a3d1474146d3905e1b4a2fac37d0d5e166c0da847b027e0b4c0b782e118b2313423f85f48917120424546c5894e150c357837d243629743cc86c5138a3b9423383b1155d1b163628ee50f2a2a7c4db47958b42437c3ca86d28d8b1b142d090df0f421b4a3ccc7990f7a1b4a3ccd21b0f3226e454fc59b21bd1e662d090df0f321b4a52ecefd06f92126233846d153d1b2607f8d468d5f0df435786c9232e2124528859b067a11b4961905314dd212652e859705b62a9c2cd884905b62d4423690da954f297416d813f05ae084c2cd92c31dd611b438989ef0cd64a3252ecad50b360cf423692c320a62bca364c59725622b8452e82db154e04fc36490da954f2b8452e82db0b360b4c1708eeb13f61c741408f688d5f0df43578aba90bb11fc68b46af8a86217477e86af1626119c1d88ee50b362a9c7754b13894e2716525833d138a4612357c5430b2e0b6c357846721b51abe16d86af0b36437c4f446af8a86165c23686ae90bb3bf4589885d0b36437c4e54b13a57e28b242ecee50b36217255dc37d094e2aec77e8b131672291c2cd8eeb0e261b8c88d8a3896732ce4234859b21be279259cc2db0a86165c86d4b1394ae166c86f89f4957728a42cd90df138d2abe50d8e83154f1c4c95685151345299e8dd89e8938b14544d4485da3762712424c46721c120a62db84fc8d932d042348b6e8d8b166c86f89ba89170ecc76d43fb867a4baa1bec37d24ca34dc35b83fb091629f442e8b9907621b4c35b92ed2385122e1fd837d1a6e1b147728a53161e0cec364848a8d8b0fec1be8d370d6e4bb436288490da706d423d85df1fb6445c7a9813b234d1b1635b92650d8a3b945298ad71ab62c3a364c1cd13e11b162cb92cd16a61abe38686bb25710fee1be8d370d6e4bb49328a5f16fa2d0c5b8838116360ce489386af0dca0fec88e46b789123342245d2630e7d0fee28b89fc86fb11ec932837d091606d436486d325da0fec5c78b5f17320ebc19e8481079e1adc771844d026a466436243fba5da06d423d921b07f63b9419e8a7117060ebc1e786bd0dce20a40e68a0a87f72d4c5a588e5154a12041fd46d38d9249941be848b036a487423d813f05a647c416b9217233205bc17082eb0036008410980e701263164626846308fe0eb436983d114ce1adc5c78abb12121b0c2d28eda8da717642368a53154a27c477881cd0e6a19ac11c46c9a4ca0df42458b6916fa2d0c3648135027e4bb45b892e509020e0474b86d50dfa4064109884f155e4a9447746c9836a11ec8f8921502dd122e364848b25da1b4c9728597154e3b948e18a7c954f294c5a58ad705b64bba369d2cd24cd122e364813f1d9a0b4c245901b052a0acc85b83ad154e29f43698b5e954f04fc245901b0d9204fc16982d704e6084c8f8802100360b84766921d052a0acc85b83ad14ce17642368a5315ae49dc4f84a6788f604fc91680e704260f4435e86fd20320dfc92d8c4c8da711b48e1448b88f6122c64b8c4c8d93165c5b48a5f15c60b6c36492ed25be2dc2364cb7d16d2169409f82d305ae0b841098ee10ab615745bd847b05a63b3414a85df247a0acc95b437d86fa11ec0da82cb1fb60c5a156c0ff06a20ab21bec37d249204fc09a926525121b243698467238a1cfc35b8ee32536491c53346d3968211a493c46c995e62d445c08a6f16de354c236921e86fb492409f813b026a4994909811125120df436486d308ce3b945668a491ab62c12369c59716722b6452a8b11154e11a41c082db23720ce41718c511d4e1acc116839c8d93165c24083b30d92) (ReplayFast.packedGroup 6 0x359c67544c398d6130c63b537f829a06b2385c3e106911a5638586951af14df62a284710dbd47b6289859f23da44729bdc08f01223eea9bcc22126ef027c1275375852a0a5c0279360a6e73e1c27e53718d261b2a7c5cf8b06394dbe0da84a0a6db0884427536b8bee01c29b4c4a521a149fe2a1927ea6cf168481d5365886623ca9b1c5690aed4d86110822503b54d7e98d86590aed3fde7fb838e9c6337d46a482a31c614d7606d8d2aa6b707348bd535988023e929abc33108ae0e4a7dac01b1f694cee13b82af227d47fe0e58e9ea32f156426a4de79db600c26e2c33708da1524289917e9b73065c8ff4c2f877a465a608cdb9185e30426dccdb903fe07ec6e24db99b7208146f34be780ae016402e8be6850b4cec1028284a6ab11cc23d814680830104050534da1ce11e421d8f7380a20f926b2c4b31ee5323e9a68d65191d4d4e23e83e8a6a31594800534f811e09d4061534d82a2323a717c1510296322267fce2f09c637a20f3c26303cd1cb627182630e5931561d48c5499fb031403a4cf786720db2678c59908de1b7a675cceb18f1327664e8c6c99df31f4678814d19fd33ae67e814d19dd3276675814d19ed323e64e814b191d35960a78d649ad705440a78d6aa69707fc65a534985260c5a99dc03926754d1e1058078a2c34584095811f1a8d34fe9a3812b023e34fa9a3cbdf024230aa95bc1ff256d4d160148346812f00d404b534381aa040a9a0c0d5026d4cfe87384790926066c1f383bb02214cf62228146850b19cc142533b840a01c299cc3f3086d4cde01a8072a66b16842cf8a92a6670064999525b9f120b42670c19b02292f36670925b17994cce01683468e5f31d46328c6d0e5e31ba998c55909a54cbe0e2827103dd4cb6060810ea65716bc2d881f501820452994c18d02d9484e06f9212a64f3f8408953259f224c8e162804f052d4c8634d8355001b00340098726a6031544980531f8aae092a98ec0d902254c6e13c81f4a0cf066408a4f098866268e23792188e6f1a3c18146a188de03a41ea437b93464c6c1bd90ff26390dee98e89a306f616bc98d437b93464c6c98e89a31e120dec5268517146d0dee7d3842111360b2c51389a3143612ac9198e550aaa076419a8a3700de419c2bb855b0ad230942d382e30bce140439b834f0d420dea833cf0b0a020c8c8338ebaa63b268c5278511146d3c26784928914a53c264d1850f149e16dc4d18f092637294c28c8a36a63312ac8b99232a62f12d41ae8500a56b0ebc21292b4a347468c1ea518985ba4622828c0f520a12a7e44f8a9ea62b12cc27e53138de61ce2988c38b08b90b5616a8e6906294c3e1628296a61b0b1414a530b851e0c52876c59508e20b748765167884a459c825530989ca138471f485984ae2162983cb9f0a922d7a982cf0103e5450e1d39142863b0e8418e83529fcb0dd41cb8fe49b0b05f46c2461981be34aa01bc0370c314c0e0bf81029f5f061c7d74ce1824a047c6705301895a14e297fc0cd00e94bf6259902ca5f70b0c97cc2e125a5035e06b80d307a14bde2ad869ea5eb3afc1b652f3823604646004d3180c601842c682c09a431fac2754cdf80c6018402f8bdd1a76348410481251a620a4c66f50cd875e43342df52f18a861b8c37c882d2502072c109824aa5df155c1478576a5d7164c1ec829aa2cf1c4c35c9166a5d30b44972c21325014b7e0318061258716dc16151498b6e452295fc2e1204d40b62a9902ca57713dc77e4f738a9e3dca4dbc477136d4a062a19280a23b150c88e522388e6488a0e8c55903a14ae606c8d1ea14700bc8514f2f80b23cba7ffc17b1ffd4ade32985fd00e200140f152ad8aca0e3a8e7c597239d4aae2cb86dea54b11a4386529b80a23b4c07c528d8b3e10b42df4ed588da3b5293cc051068949de0e584caa07740ec2e052759a1e30e408d8d4698a70c846248c5318b939de08582c09cd739dc735837118b549b62c780e4a4cf12bc19f84d2a2bf457c567846d15b53b9677284daa4c7119c8df5261958a1574563525b824a04645ef47998b361e6292ac4f50b25493e0da8ffc9bb311fc2504dd58b6e14026e5cdcb1baa37620e8c4b103a21352924c5b9249d491e6eb8c5d03f63822920c2d3031e406a91ec2b90b25488e244834ca2bf119c2348acaa2bb45745fb915f179d487e19f83b907d13dce2b285389c9716d47b94e0f83b22f426dece5d1c952fa60488be8995332a47078cc5045e370a654cca9045608c465e4ca9995208b46de4dd58bc63752730c0bb0521397672e85e31cc1487627f8b131f49486e1de9122a42f09a41378538a42b426c29b5213832604428e2c2b305a543be2aa90eea387030414851b180a6134a672c55509a92fa6192803097ab2fa467f8bd5023e3392696c28f04a12fa65ff8be9024a34b25ffc11902362ffa8d3d0f50aed465e198838ca30b0b0415e8199022145ce8918edb24a9449e16d92228f3316943cc511b84ee07c287ac27b0ad943866d58c5d1c5235743828e089fbf16548764e1d8aaa3f7a6fccdf91c3a31046cb87051a951cce39982ba98a70da462950db878203925b4c03d16d21e42843c5550fa9414e1058de293f7143c52049f993f215744fd4fd79fae3a927f1c55503ae45e27ebc0ed052d36fe2a6823a96d32da46038dbf1b613da6140820c9cf3)))) (q (q (q (ReplayFast.packedGroup 6 0x1c8415a82af053e0adc63280a918d2062c8598c67206a08f47938d650c3e18c46bc813918f611149384107818207c464092bb18f207bc14f84dd02ea130c5d683710cbe31fc1d393a518ca0fd41308ec7020d197e0cd819d032231940548c688987320403e8047008a48d4261888c8c1f2eb40ba81bf18d600e42ff860f18ea063c0cc8195033a31a4632903518fe032c1f880711e3e040a307c1c505c2183c634818b05b1183e0e28c6f04be0b845d681bf0bfe021c635803900ae05d40658f0f0c1e31fc640819b01523192307c3a7262a31e22ffcc6b0412320227acc7d1eae04ac0c68c68850b0a1408f8c65033231d40cd939088af11e41f4440f87520eac1d28c7918fe4d6463d428598d2063c63a8191272109861fa835884b30a7c0e3c0c1275607ba05ccc8101532eb40658c7502ea030405e80b90152320c12c8285041231ac63981bf184a42fc13082b7053e13742778c790b260dc40e38c7f032e319c81a8ec32186189c7628c770d3a17f48148073078a001c1aa83a120a90a1612c80a919062eb40658c7502ea030402b8285053e3c2c6358039263607bc997807109ba13d427b81b918de17dc2fd8f0118f2097c9d9865f201e0e9c63d8c7f26ae0bf628e8218850b02a46418bad019605d41428c6b00723cb40388c670bee065c30e8c7f1b620fb41fa8c7909ee0d8a142c0a919062eb40658c7504c231e41b881c700f231fc2fb81970c3a3b0c63342598152320c5d680cb18ea05d40608c7104b20bf41058285053e19d42ff4285975a082c63a82fd04b2032c6128c6b00720a14114822b18de07147498e7f044e31e426e8533201e31ea054cbad019631d40548c67032e4e42130c0c109ee1c820e3c0cb02ea0dc41fa83a70d2e099c12c8c8301f715cc63840a9815205d45d6808501f631e426f83a906e217b41308209037e31aa07dc1a101f604d40cf80850152156c5d6860f005e071c0df81c5081e31ac1b2820909f21c5c78083a508ae31ea307c0d5015203045d68261074a31ec9e5832b02ea030405e8bad184a0a7c8618c7700a63ab45f484f11db63aea130c0d5010a05d4060860e8153030405e8bad01520984133825b18de31d463881c5223206640ca8c6918ca319c08f8fbd279731ac01c82091e5a402e14f81ee9f7b0bcc7854fa380ae099427087270d4e00149b5453f80ca1c24061906104a609dc1368c6f18da31c40de8fa303c6195c3428fbd0a3e402c63d445788ae14fc9ab51b380fa2eb2013c02700424f2c27b91b2a7970fb4017802700420d948d9d1b318f14f2612a8f8718e10e1e18d8386a78f178c64153c586ee4f0e1b0832318ed3e8e38484e11f46320a322c27118de021c1358c7104f2320c02c82530d4e19142f18c7f092e124c6348c7d05fa04840d7515b830a0164151915b1e863d24328800f03d1456e004800b22b54f06129826b04da31b463a81bd05464efe0f4862322754ef664183a907560e9463c8c7f18f635942448ec8842f0e9410b53bb835e4ee608f810f18c94ede1b793b5892631f29d9c08704be3d0a9d8c25704ba31c47c48c6e9fd33fa475d50299e7640a29d7c19b02214eb62718c80a75706fc14d51b39fa646ca9d4c18f0bdd4e9e13a85330ad94e9615a8c72a7470abc63950d9810e43629d0c20119014e7e27283a91e8219441aa801301d54e763848fd2a737116c7645399859e319a9cbc25700b61c9c3098f11037206f436e822918de158c167851d23e1182e2708f1d0c15402e03284e10402095c8308c6f0be2195c34285630a3a450278ec00100163c727cdc0650e1215a48054f2198ca3d5c790430998e605d49cb8c691f36037c08a8c6703020c2463a539782ee333463353958c4231aa9c9c4112723178c63f538f89ca0c641d4835aa71b0a5414b804f01f14e2e45193898a9a237a647c54911351f2e64787caa62b44f498a534b841608146eb4405880a0ff42c9440f8816103c780531589ee4c6a8aace8f10f5453e6c88e1b97ee048c6924cdd824604a40958cdc8827104c2c94dc9821a36362dc8418986b363461a4db1823e041a069c0d31e5d182e13282030c1536665c68515140135d60a182d29adf16bc6b3c565262900460088352980f301c6e48df503f630ea603cd67040607f46034d679b62082460b46598cb24cbc6b24cc785ae06541684cad998e32b45dc8201176932b6101820b1959331e663934b178533d662c8e1a982b35d48aa8c009823153436f4c0580fe300a5f9c1fd0406304a5f8cc0517e635bc1018bf0980b34bc6cc8d7c97e708240fe8bf29797453c5e58bd903fe34225e5ccf504022f2a601cc11182a359c6018c11182a359c6024977a71225dc218895ca71310ac213895a982b3044103820903fa3052601c20118054e1e2a68238a70b153c90b85670aed4e0e0a99108a477169491d53818a9228da937c2db05ba2492905c19705a5479e84d8342a22311bc2388b3ea1c715149054daf876a479a6c5c5951d4d358633682369a070ebc21283d099fb0ec407483d099df15543e445c38b8633ba3fac4690fe9112e1c0854524de112a67ac2030416340a37ac2cb21fd18062cb91108a3700d428d8cfd0dea18021cfc095073d33a66c5811f1a8132668718ce8829f32646b0814f19e9359e101820b041236ba226c3b30899326e0a78c9a99d7) (ReplayFast.packedGroup 6 0xa7c0f9418184f213dc0c041f781c200b40fb84f721b60d920fbcc83074a3b2c63d41e181c231940c28213010e0164013802d0c6618d42fd80b701d631b419581e11d5a3aac63b8bad200632020f0c279005a06e69de8eba830307dc1b2829f07da44ea075c6370d0619943198651037a0a8c6a681e105023ea2070c02701a200b406f80e118ce0214195818101d6320c137827918e231b40e2805b05b206e463c83fd18fe0a1463d8d79074618320dcc32b01d6320c13c8c6d037209d463781bd004e00641378c7105fa4eb40f142fd83fe46ca0dcc32b01d6320c13c8c6d00b6037c633827518de06f41378c71038a0604042802701a200b432786510cc218c47a1821902720e8428e81b885b30cac0758c8304f231b413a8c6f037a09bc63881c504f631d406f8c6701c2009c26e8ff318f2320410082fd0caa078a075c32b01d631c406f825f84da09a416c41b9888a0e4c63d40eb81c200b401580eb18da06e463c82b706ca042c0f941b981d631b40e28fe1175a06e463980df18ce0384013802b056a097c0f941b984163202075d3a1038a13bc63f83ab01d606e212cc1c509ca186c9ca40eb8302016c06f8c67010a009c7a18f410c263c6c000825918f21394075872500260a7c1ad83ed022909660c0800104b23f14640840709eb0de463e425984b23202277c02d09ea0ea42778c7889eb07140dc818100b6037c6338085004e3d0c016800109de31e4272939f0e4a0dbc14f8fad18f913be2088eba83030cac06f8c67004e007c01280a70166060c0bb818118fe31a463a8fd300fe356413b8c83175a31c463681ff082631e49db8c548827000429f8c8085fb060401380d1005a06f486c85f102720e84327844518f6198417e8392850b0d94142841287fb10441b2432b803e0094184c00101850ade27884f90b25097e2618c83075213740428c8106e20c242f6402784a600ac19581ef04be320c0138c7907fa0cac068802500020a7c27a84dd09de130c76d80e1078a31942478c7f1afe31ec29982b718dd13d6195825304cf00ac0f8425f8656094c01581ef04ce14bc63a4027865613d401383fd065600b4133825f190631bc27b85311db60d92297d3a3065513d61958253005607ba1fec32b04a600ac0f7832b07fa320c133802687fb094c195802b07fa07c4261c4ef24a90ff6016832b04a6034400080e1078a038c1e08c650726319c63d856d09ba13dc63c8695091e31fa195cc6d003e00049d842b7a792097463642858a5e0e3a130c26507ea13949df41e783fe4bfa0f2c0e12479071e0008606832309bc0614175819604ac03940b98cae3c9434e85f706aa001c03b40b585461d840f340a99e36199a007c1c1047a089a000c1b9190200046368203001e032c634818d0316063c6328c6718ea0a8c05a80a9107a189476280051e3617f405c84dd03cd02d600780cd18e20a142b98c8280ab0a8c10184e306e20fd4396801303c9003e05a800118da080c0ba800f18f2138c1b8932104c631d415b80551e3e01e2007c00118da080c0c88c7f016a05d40e38c7b0112098427a82b718ea3654328800f18ca101c75d802d1fd631ca007c26305461c940f084dd001e3e141b142b7831e0664634811f18c909860e38c7b011200046368203032231fc05a81751f46320c15b8c7d04c23ce463b90131d5a16d41fe84ed0b2509860008c6d00b605d42fb826121590ade0008c6d0406064463f837900f217dc2fd861d1b2a31d40cc819518ca319c1f890352605098612b80fa84b3080c132860a838f0cac0008c6d04061eac1af84dd038e31dc01d837700ea17dc79285f118de0e3c259853309f9071e7d287ab06564504873916d0966479a05ac00118da080c05580b51906064463f83a7074631e463d832b255a1eaa0c8c00118da05d40cd819d032231940e38c74816b02ac05a800118da05d41d5840f18fe066c0ce8f2118e9071e5d28c68838b03340dcc07f175901560ba8199032a0674632903500aa31fa083c25b051102e603b837706e231dc7568c78815306340c58c651e4e319a000c001274a071a000c07f04b20002013d3a318e900060138c8318ca02a40ba8bad050a02e4065800118fa0adc8548ec50bfa01e41bc8c80804f319405480c1004e07bc08392bb053e31e403f8bad023e31a4639818b0322063c81a8c7f18ea06e47d74027803601f40138bad18ca047c000860f18f906e630f86270cc21a7413081b9037e07146358c6f1a9a08a411590b318e109860f892bb09ba31e464083a706e2098205ccc69031e31d40c88c7f0152009c08393c6804f31a40c7818b038a0b62000cbad0152032c08f80011906041c0df8c6b007201c42fb861d017205d40ca8027206a040a000cbad023e032c0ba840f04b2130c000800300723cbc635825b01723ef463844c3823e02a412c80cb02ea130c03880092181130e1428057015205d406582591e5a3c3c6338267032a31d215bcbad18fa13d41f88c7f0cbe3202054c0a918ca030415b8bad00fa006c9d281ee856f02a463280c118e617fc15a8c248153030415b829f00fe2eb40548285023e01bc6418c690bfe062c0c881bf0e4240d463f92bb09ba31e47d783f5074e189c34e8358856f03040f7801b037e01f42ff8bac815332045d681750182197c104820b18fe31ac6398c71184a)) (q (ReplayFast.packedGroup 6 0x31e41b880cb18d2125c24f8c7f082e0fd446640a78196029c6344003975a032c63481c518e202ac009800104de09ac1348c8318da31bc27082030be2195c34e800318f20dc46b480b907da04440534003975a0714638826f190609b463a80030153004c00093930221000e0658c6918ca000c053c49f1ead000e0e28c7104d631b41368c750546080c1378c8309c209a463785f11e4a17dc3298ec5014e02d408083ed000601dc1bb901318ed009e6348bad004e02a407d40278e1200040c880268153047c05580b3002600040318c6d0e0a38cc0ff803d053e31d403c8d150bfa0bdc32593ba804f31a45d68c71061209e413d8c6d1c6631d2009c02d016e31e40098c67004e0e9c1d08c7f18f6116c1c640278656060409c8c6d016e31e40708c65004e03f405481b9190613948ad8c7504da09cc6388c6f274217c432b869d21624e3c63d8eaf18ed02a60c0813918da039463f80b718f2038463280d1014e071463882e704de09a40848c8318de189427280a88373060409c8c6d01c2319401380d104f609d463a8c6f030a0a8c7c640fd830204e463680e518fe004c63380e118ca009c068845b18f6022407e81b9190609ec63a81851f0506e607e801318ce039463f845b18f611140c0813918da02dc63c80e118ca009c272915b071231d428f827318dd03f60c080e518fe038463280d1014e071463882e704de09a40848c8318de187c35480fc8303039463f80b718f2038463283f3276904e6195826b18e207140708c6504ee31d40c2864481fb004c63380b718f2111422d870f18f5039607e8c6d01ca09dc19540e581fa31b407281c518e209ac19540e598ea02dc63c80d101c2319409c818707ea009c7a480e5278d04e607e8c6d03c231c40e2829f01c231940c3802b0c8a07ba07ec13918e202dc63c80fd1906139419580b718f2038463280d104d209b46378c75054606047d740e58026319c0168087011231bc0728c7a81fb04e407e8c708273006409c91b2801b13949d0800c827307140708c65030e02dc63c83f5004e07fc082d3ad0019039629981450725003634d800d06b5004e0728013190603f600f802501d700040c840e598e20cac0e280131906039463680e1026a49b4632817f016e31e401380d1000209ec13a8c7518de0a8c07580fd02720e9c2228c7f091e0f047a6401381ca31b40708c6502fe021405b8c79004e13941d4832b020a31c40e2825900262eb415183fd18e9041619580b718f2039463684e501c23194134826d18de31d40de93c1054609841f98059a76a31fa009c0b718f20ea40708c6502fe009c04280590c2a1a743098f1b01ca31b427280d11e5e1c940f4801303760d54635806f0c422eb2072c02b01ca04140e283f918e104160728105005606e413b826b18ea31c414280fc837303941334105816e31e400f802500020ea46418279018503f605b8c7901c23194042817f01a2009c7a483f318fa0fd463f80591ffe125463440e581c202dc09a80e504f20caa072d26d09f6164407240b79fc22eb40fb84dd020a03846328027005a007c01280b718da0a8c63a81b9014e061c0bc817f01fa31fc6348c67059e35646378c71037a07fc0f18f250bee01e475d840109ea32020dcc0e118ca041405b8c6d18e60a8c63a8fe1175a06e40fb84dd053e009c00083fd0906181c638448383ee120c27684f3005a006400f802500563ddc75d4483804e07140dc81f709ba3f845d681ff21b231bc0708c65020a0a8c63a8c83272e02149cc43fd84da09cc6388c6f038a07fc86c40b7820a0a7c0158f5f265e07bc6388c6f04ee071405b8c74837306e41fe8c74837307dc082829f01c2319401682a318da13dc99781b887fb07dc016801f004a0004061906104f606e21c1c3ed1d750b9e0708c65003e00940008fd518ea3e1c1518c6c8433047c6344105803246cc10c8c71005a3aec1e083ed06c2038463280d1020a100463f818702123b14173811f05fb127c63442e7838a137401392b705cd041610c8c71038a00b475d83c106be038463e84191eae041476285fd19020de49a342e7856e31b2082c0e118ca03441f684011eae041216cc2031e3a1c9210cc0e118ca0344016832b04d609b41348c6d18ea31bc75d836107da137414181818c46199a05bc025000202dc6388181042f3e1c63641e184d600ac805418181c2319415181bd016e31c40c2808700b2009c068802d003e009400081810cc63d0c10c855f0322320a05bc0e118ca06140438059004e034401681e118f602dc63682a3030219fc7a1900507460856634849718fd02de05b8c6701c60adc0fbc02d06c1078605b8c6701c600b40f08c6d056e0d820f0c0b718ce03846328185010e016401380d1005a06f415181810cc619fc7a18219042a0b9c28e828127363c4c63f8653090a3b1414141819e6a19440848f810ccd02de0708c65030a0b8410980d103c204e422280b718da060463d8ec90a3a4e84397418181a20384632818503c204e40138087088a02dc63682a3090631fc0de8059005a06041b283ed1e9244ec1c18f3e8303137410b86671906194c7cd8681200a31a205bc087004e0384632818500b204d40fb80b71d8a42d436e802d0056060464182d909ba3b2c63d851f0ac50b660708c65030a009c068802d00560d941f68f49050b) (ReplayFast.packedGroup 6 0x28fc2cc8a3901e215443dc87b50abd02ae3da87b90b2e28fc2cc8a390a4202ac2568595148a164c14b85c71031157e9338ea4815715441dc83bb1d4a02ac1ed829a8a4328dc2e9857d0af6290c2f585ed147a0e042bc8521026a157a2f6c599147211d42cb9081147d15e61c085788bd7156c2cb8a3f0b2a29142ae8a41246612ac2d784fd0aaa4a2478585768abf1be439a855e8af344b4290455f8af23c14169453f887a3e62299c3b520ca0f940288347005a0ca419184150836066c892810e8a634a3c901805124d114be2a880aa89eb128c2c090f30a7113be00284fc89db3e747dc44858806484a241c11f02422f020bcc179035911562a18b3887fb166435a43a5874a0ff44f54413803600ac07c440f82f2368a1fed0bd074a0cdc4ee43f981e603b43a043cf80a23f021d2c76921790e261d383ef06a64dc421b436d86ea36147a5817486b70e8c8354171809e012c0b84355867a4972195c61121ea0b42188d02325b90c26821933085fb036c0a342e781b6062c0a3409f8092027a16cc3c507863a92142c54d0a9229aa138c557222d09ae015801903b5099e2a98221049d099683c8b9284c309847068ddb03f6318a130cbf3184608246dd42599b6e080c60742198a9e4d446b28ecb0a69085e2b380c2842b16b428a8425219907de19e836c83d34c8c98641e783aa0786079829a838f069c180868f08e2176a0e2c1a7226504b62e2812d0c561c6a0dec515039a152c14084c723061bac347865d1eca04ac10841bb896a0d7427d41b988de03a48274191a4ea0644671812917c10646091811d179d062677e8538830303040f84139851e0c42084cc5b18be178c62040b980c602e2083d161229d041616f854d2321040616f854d012a11c48c940fd8ab21362075c3b32099039616b82d1026a4a72070c0cf1e2102de1719126816b109401940a98b1e03d49a9829b066a49da03cc2e11d1d01661108d6480670ebc19e846d079d009e16d91ce8027154c110853c801b03dc8ef829a800f075407b829a800b163415e400384f64292000c007000a31e4032800300f231b412b807f175a07fc0e28057000200346408709018609d4637808700263d0c86c85fb09ba400c9e14013801a001463c806500021c24061827b00250036640800d18f60224641800518f2001c001807918da095c03f8bad03fe071402b800109c214fc63a8013202a1c941718671020d004e63a818902f60852006c00518f21eac26e8079000a31e40018c83001a31d40038c6d04ae01fc5d681ff038a3e941f6915b18ca101c2088c7d18fe062464083790c1500360028c79000e01fc5d6800300f231b40ff8412800f001463c8065000601e4636825700fe2eb40ff81c50002001c00680b51eae31d48308c6f0026009c6418ead18ee00ec03885f719023c9427085f0804f00040028c7900ca004c64183a518f6000c03c8c6d04ae071403f8bad03fe001c00680b518ea41849de8fa48027004c63f800300f231b412b81c500fe2eb40ff8007001a02d463a800518f201949ce4013800601e46368257038a01fc5d681ff000e003405a8c75000a31e4032800107560e8c6418c7b04f63cda006c00518f20194000840f1906003463f83a318f63cdc2b487aa801b103c641800718ca001463c807f0802009c7cd8362800f001463c806500fe2eb4001807918da07fc0098001021e044414f840d080e104463e8c7f07560e8c6418c7b19021c2479b837904ea31bc7898f250bee079c801803318ee478475640058026000400380b30009001e03f8bad0006071403c8c6d04ae07fc9d680eb190100160028fcf000a018400683a1074e31ec0038c7e801b000c03c8c6d04ae01fc5d681ff038a0412003c07f175a000479b93b7000601e4636825700fe2eb40ff81c518aa320c640827509c631bc2f886571e4a1a742fb8357000e079a002c00300f231b412b807f175a07fc0e28c65000a13740068c83190203ac1d380a8801b01fc5d6800300f231b4632825703fe071462a83a9001a0dbc1fa8058800b3194001807918da095c03f8bad03fe071402b80b7190613941d4800d02ae1c9c39286a7000a03fc9b540b798ca000c03c8c6d00fe2eb40ff8c8109c60dc40ab88590e3e02a663f8497004d029e22a814680f301e413b827105a101e603180010e12030a001cc710006320203ac26922a5000e38480fd00061c2400084e109c6320c63c826f0e0d000e03f8bad0006018c63682030f5201fc5d6800300c631b4101806100ea16dc160806118ca02fc03f8bad000203843a3407598e6000c03a80bf038d01d603f8bad00c631b41018061014e3194009800118ea4b7c13180b5030a45949dc82fc80071c2403f8bad0002000c101821680070394641870900fe2eb40008075016e31b427f82651f12030c637800304da021c2f88c750ca23c942fb810100f202a46328f57030a0a8c20782d8820301fc5d6837706f231dc63e8c45081e365463f40b78e1202da03ac70900ea03f605b8c6c81f73c040f8407581ca320c384807f175a00041328f89018631bc00185f11e4a17dc03a8c79075203aa03ac07f175a4f1403f8bad00ea00ec9e140eb86e217aa072c70901d503864268218817306fc81440b780023e1a05acc65030a3c82055c4ad09b1029e0538c650e12000403380030e0e))) (q (q (ReplayFast.packedGroup 6 0x20740c88503017a06dc94585ec8c1f12548e945ed817a1f6440e81910a0634c403080630cae00f405f80650c1e448c3fe84430bde31c2281c5851a620184031865700be1d4c083850307c2448c221450380c2017c61a4191807a018402f8503100a17b40c881070ea5064640e8813007a1f443ec80bd00c2017c0d08753036e064407a80610ea616840318e050866183c7758d471be21c7415187368c1f09fc01e8791102a0a040eb87b48bdb17b440e8813007a1f442d084211dd61c4c35c80bd036e12543078e0508861cfc66888008c1f1d4c01e87d100c210ec3fe80ff1a860f8414b45ed807a1f443ec80bf017a018402f875305ea0b8c307458580c2017c2c24503804612fc5b485030bda0a5a2c2d15d0ea5140e01e84bf19d2381428187fd0fa2161407f87528b0b207440980611a8e10b43a94503807a1f4440e88130fb202fc05e806500c60bd4171843b0a061614404847f19fe38f25b4c03d0fa202fc05e806300c22da2674c03d0fa202fc05e806300c2008c00a83c906922da66f58d4305460bd4716481d9bc233a240ac06300be2da23fcc81d102a1fe267ec01f002a1f5407c4ce9817e02f417a87d900ca018c01e87d105c633a42e585af19fe202267bd36105a133a603180611c61338e1028c1c99330f1411282d6992f0edc7434511992e14445ce851716691446288850b1661325e4f18a110a12284a64ac50b1cf9321e23780e91a05320e9038f76837f12c40df84d48297052c64c414f811a39a20a5c14f02a2052c6434c819c3a4d8263fc0830112325263ec98f0902261a63dd17718e931e62cb859916ed31de23c83ea98eb49246f34c7198e23862639c593078b0f141e1803086630cc48114c719c2e0fcc69e4c6f85c60b747ba441988e60ef42d884890e5e1062636c3db1d7131ae2a48ec098d30d44675421f8aa612ec10f853898cf08847b64c658b2a3d7262fceb7162531561f88660988b2c2c59f833b16a930ce7418e8d208d308e0be81871a5d303e238846d12b52ffe584847112c12fce1de841897e311c446c4be99c8a4c246fa4bcfa31a11bc2368974978b39ec7054bad876e0f1407c47ab88b63e943d591410b6a1064259840484ab021c12a8f42974b08849804b3988da0cf48c081f696232c445ac854d14ed2c462a5854914a5297694b8a770a8e2e7a51ec509094a33da47cc59724fd239e436854910e9216601884bb2249005e00b9344909b167428785c081fb12ac07e484592c6143c488483d891a37223dcc12117891ea618087699ec63d623b0c7610a2a14645614761a3de27323a3c36122ed1cbe250818d0e3d1c9e39386488e5b021422483a325311c9e79a86608e4b0ed43c2471f836e128238bc1a11bb11c3e07487428e173a2c85341779a024bcc69740c782ee031a31bc5490c6d1c1e2338cfc8c17168c305436d80760db21bec4bf06f90e161d08384837716d40dd46b584823bd2354c0c5266d1a9e147931e8d4b16d498b469d87de450a34dc5571a591a5e23a904082d305a404f42e782c20b9a34ac54f26a11a0e1da934c8d0300a4851467f8a863b8233ac5490d4913262a484c8891716942454671823a2ffa333c5b9192d17c62f888f88ccb144c8574663809e3bda063c0c726fd19860bf9342812f08b404b40c98192374232fc19520c1029e0cb80db02ce029a32bc58f058116b62ab8fec89d7145c2d68351094a077c275465581d2468a299c4790a65194e2cc904e8c9f1b8c25184c48c8b211482c463788da46f20dcc599037118d62ca8e668c6711ec9b745d38ba61e12313c5970a1212942a48ebf19ed17ce23780e90be6340a312c2df0e19188e252850909cd186e28881df1c0d184e2178dc48c230edc8ef8fb28c1f33a4619410f8e66043a306c5430a9628ca305c4a92205181e16f809508e23a6411d45ff8b2e166458a45f18be210a447345f18be210b42198b108be3232c21288cc8bdb014438545eba4123fd22e9ceb1094109de20d80d914b907d60fa827705a102ae93d80aa81f70afc160827701f502ae0558a3913420a5444c8f470ba617ac2c685b10b5e171c6728a3b148228fc213850b248d17ae14a82cb015628644d08f470ba6300c8e18f23113228942e484210bd616446728a3f0bda290c9c28d6f05ea290417181df0a1637ea2f5c0ab0bd6164c2aa84db095e49e22f5ca3f052a0b2c0558a191342174c51c83cf0b2617ac52081df0a16380419e8a368bd726847a38c0323863c8c44c8a2514321ee43da83f9124a069c1488c0304da3f745f845d381ce02ac14a82cb144a28e42e985c70bd648cc2f8931d07fe0364996913e8be30b2c7a3932f01ce28e451285d30b8e17ac6b28a43084222644d08a190bda4cec16845ed947e28e407383ad079e28dc2a1846d067a4b148e6820917ca03fc69b8a3a8bd72684520935f0a8215542a79305147e28dc52183ad0a1611b41aa45d3913228647d385c903ea16c4995827714760b8c21380ff1a9515f66bb8d35023e305a2bdd32f05a20b5c13b819505e902ae055855f144902ae22080aa8af34c7496840ab8f92268477d8a1901ea49bc2a08899124a15547d38a3f0a7e29042858a3b263a077c07f80ab18323ed40f98d3a8157286451b847101564a4451e455f85960a52290c4410ba102ae2cb8a3f0a4202ac5e885210b2e) (ReplayFast.packedGroup 6 0x1441e838f068601fc0618d6909de31641d28e111c6a147c71c4f2d96d223a423488d896d310bc5b44f279182144c45b4f258d0610ec790c3470e493c7e23f841125f53c762c8840d1ba93c6e466851311e53c4e43788ed26fa2362788cae70a262b023d5c02b057a1eac1604f0fa05e455a260c59f243213048b34f0585d23edc8cc4f0189124432303c54d0c0d3bde07880309deb0ebc0dc4ee185d20c4a76fc42d084a23aa76ec59109f913be2db826d04de13ba639c2d324260b0a3fac1eb1ba91eae17781108d2f036416041438fea11944af8ed90286251c2388abc828700341db880b208e345c2ad847f0ba645d422f86970226050c3d5838f005e0ccc63985bb243a4b2c8f94ed9927211c45474ec985ba33c21dfc3bf1bcd399e06d80f889eb0b8427a4e2d98ba491c9a58f5f1c51257e7338e2d12bd207640e8c0f16053b1e4b182df14813b0e4d08ea912213afe221840522893866586847112c91d366d78e1883cf079c834813d18e10196032874c9d6304fc82d8247033a406a38bcf750e2e3cf22e9c3b508f2174a755c43b0e49174e873843b0ba53aa616f91ce97e712245f94ea58bba15da019c9d90066275274ed32f24393a6658a843311a1365e4ad8433104919160da90dd0c8a18ca6a5cd4b1882047c6cb45058a0a4002749cfb105853a362cb90d09d0b07347a84e219c4233a2740c465101539f664a8ecc9007143c59646cf8d9e11423fad0d30fea200a73dcac316622c7c51f859f05b6486273cc6e10dee4a02734c3b51bcd399e2358471160d38c69438e9c9c5b11a44ac4e2587d20a6c1dd83b903aa073c0184e2188421b1607a86c49c37014c8904e19966223442168b1e9c2f10b45824b1d9656233c2168b1c9a7f34fc6c34e0d99be2752702c413053532560a382fd04d60a6a0a7c1cd17de0a04375865d1929005600a814e98f7005463d4c73802a31ca63ac01518e9320e00a8c8290b3005442c4663802a198a001c0150005197e00a865e8c8b005432244ed802a13b26fdc01526310b6600a82d8861300541844741802a1d026f3c01525c10fe600a83f8862300541884217802a085a6f0c0151e6d376600a90289ba300548214dc9802a3dda6e2c01524b536ee00a934e85ab005416a4db7802a39e26d8c0151fad368e00a9172973300545cc4d95802a3b626bfc01521051d1600a87449af300547c44681802a1a026b4c01520c1356600a903c9a9b005481c4d47802a3f4a6a1c0151fa934c600a8f929a5b005476f4d15802a3a92685c0151d51030e00a80c2806300540184cff802a3a0267ec0151d0933b637c86ee99d311ec2c5880b06f90c1616e81a70609337e7c789e0995b0cf44644c99a4260afa0e3c2dd038d31c6307902c986b167c212901c984f49bc4a382df14492da6233846d160d2ce619e89588a0b3e9428249c58a964e02414c5490a862c3240ec46f08da256240ac2b120cd204e31b8e248ffb10cc3fe480d8b424862404c54b0a86290a402c5a118c9200628a850713bd1ff631b8cec8fe302540ae409d813a441c02483e88fa311dc3e84065a0a203d403247d1802a04fc3e8904901e632621fdcb1b07f62cc21e2c015078a4c4401847d1853604fc0b8906924591d4e2c9860f802a3e72123c1e7048d0c2e19e8abe848f00548449049043a0f120c5c18b02c206da031c2af265d00f618593a8804700540798c26804307ac414401f81b2044200ac03d00460b2c14a8023007a0b2c00a803d0882018a00ac023003e005401081b521ed018e2e8803c80430a5c01085dd08f233f2030c3af0ca500f67a288130ea600f403087d100c638142198e830e261ae4702803d0fe211b4123860f1c4203a438383d5100241f433fc4732101091e236801f002a039c07c83d508f6420483e406388f2177c355803d00c21f444e2803d0aaa153c40292db10190186011806300c20b1417482ba8043008c00a80210bbe0c5c123867e8ff303e498747d9886603a459c47b5876206e23c8c59b0ef311c4632473781f20a6a33fd08103b5183e0118015249e17be2c580a08bdb0b2c2e8449588e6202a05fc55d0cfd02f623a907e80bf4a1468540239e8a02fc05e806300be005401084950522300c0ed8023210e06da011c05f017e3d1424a829100c6008c601829317961d4c0308c15179a04642f6820119bd12562ab87d50c1e155c3e48737017e02f42f7875300c2017c00f801501f2125472b8bd48e6f1f643a981a70aae1f54710460f8aae1d4c7a2803d0fb2018c02f8eb5182a069c3ea87788bdb018402f8119024a2faa2cecc1502a232b22c2c54b2139140e23f869e80ab0e9c02a449580c2017c66e82a397b604745e441918a92129497a4065892a455a011c81d0fb2018c030805f007a204c0118191251638843a982dd034e15f46928e1b00ca1f441518edc832338142c280e7102600f4030805f003e00543a980f9020e10cc221904b0e261ae468d86b71001008e011881d10261f6405e8753036e4a2c0d0803d1c0a10cc03287d10322471c4e24191a2961fe2032c03d00c6018415d8d3105c201942eb82db0f6a452414a81d71012072c7a8880480cb00f4032806306021a2438a8dd51dd6167440440238bda20740c8850300c2018c32b8813017a019401180150ea606dc9458e05069210cc3078e368bdb)) (q (ReplayFast.packedGroup 6 0x11c448a468188da244a1bdc4af1e1d0d063848d1481bf12ac1a08680800b00142aa870901be499c1bd81d105f241ea34fc46b08e22d3a1bdc005210e155406f926708f21c241bd869f066a134c2c884b105f20fa234fc59503d221143338d9f13f62682333c9d50a1e2c2a1bdc55524ce1c242db8e55246612ac0298f3701863b7c1aec3b5087620f21a2c81d0a1a44420dfc6df26fa151c1bd40df81be00140eb80df000a1554084c4db1dca014483d40df800a421c2aa859506ba042433380df003a12bc772916b2136072c19a81bf1f76084c91281e91e3e143c8b38b20837f00142aa8109037e0cac2bb41bf800a037c00e85551dca421c01681bf0ff21a7a0f4c5950a3214344d6891d1b3e27b20dfc26d05d20a4206fc005021215543848f2d037e037c2bb8c9f1f8e0b4206fc00506ba042479681bf01be3b4c1a281e92386044206fc00502123cb40df84ad09621c249188d1501be47c2333c81d0a321434888891c837f155425881f1095a16340df82c3234e0c1c83141099caa04242558f2c86bb00142aa870906ba00742578da31dc90d76002835d0cce0d1493c92428ccf1c24002810b0aaa134c91884af1a290d76002835d0b7215548368f2f092641c41b08ead20ad0d762558f370aaa1c248368f2d01860d743334189a18e062277eca2d05be253a0f8c1f11dfa47da79fd0c705a13cde2db856903da13f2797c55520da1d1c20d916b06463cb62aa916b1f9213521ebc3d70b253c868c7824c9e3f2684488810113a93a3e170830723fa3a3a687cc391a1e04946c84f1d9a2a12bc6d14f0f89620be209cc8210e124bbc0018138837f0b040df82be8e8f12bc3a341bf837e446a76fd20103d61a025abd26516aa3b445ab4b639dbe4d945b14ef785b60b744974ec388da25c275fc5450702467a75bc5490a862d6a6d3c3811b4d3a56787905a9c6b039c3a14005800a19926bacaf70a1e2732401c02f003a076a400c47116791eae95c82ba8ccb1994400866510062772177ca3b1646276486f8b1e800b001417785b7058a4c340f4932503b635d43d54e11858a4c3499282bc9b0f0b1409c4d758b6e1c24162930d03d209ac9928741058213f46ea8f1d1fe50bbe38492ef0ad2030c17781b3261535a6233846d13d12fce28985151d852da61db85928d3f01d4168468199fe4082261cdd909850bc61788bf28987014414d42518aae094225ac01d0d010bee90982d282130c9c8114005800a042425a82fb08fe156c384869f0842195c2618b68905310a421a888885f712d423c80050b6e1c2403c81eb05f512d6084847f000a107c97b8109000a16dc03c81ed03d6124420f847f10161aac1138d688213001408484b50aca20a4210855b1d1e0b8423c82d324264b0c64cc6ab23e520a623c84a10ade3ad225ac5b7000a01e40f5810908f21c2417dcfe909f6164425a82f907d20a6c99980b885f303dc77b4109800a16f42218005083e1d841a181090ad21c2406185650ab616dc2ca807f20963a3c3898fe918a613bc17082d31aea005409d895f0dbe15cc17c82fb1b0d04260028343083e16dc03f8fe909f612cc03c81ed0e12030c179913d19320424351823d1d4913be2778829165d35a697c82d0993316dc03c81ed0d563fa427d84b30d4644f46e544c389860edc2478d4724152da62db92011baa0ee419187848caf11e42c884b518b20d1c3c244f799320b4a20fc51f083e145458f84251629107e4ec842513ad01e67f484fe800b35a42ad8079076a00142db869f1d1e11fc1708b691c2213dc32b841e9c230ed42db87090586042c8918311000e327c1684d6980f206ec79241bd9d2a4e3203cc1bd00f215bc72b465787fe130a281c2950cc60a5a03cc1bd0ab60014281865700f20ad427b841680f315a42ad85b70e12030c0868079058506f60de84931ad138369c6826b0529365e01181729ad306f42db85bd1ad207b46cb810d1b971c240614d9784be3afa6b4c1bd0b6e13fc20382c31acf0bc43848bf385e6030a589d37d254a25e212fc59109e2107a0dec0050e1206f424680c30b6e07b478f84fe837b1c241a1800500fe097c061810d107a3adc62f83c1004231d40de847b1d4a4e3414882af03aa04266de8109218a372a0dec709037a030a12fc1bb000a03040f68c5f1626042c25b8bf31d4a4d5412f4bf380fe1c2438f8023052e3f6c15883431b7a04241d2820320a52da61da85b71fe61052002c0050ad21c245b4848d01852da621080050ad216dc38480c3021a105c27b82f3058513be41485451611001621081bb09de0014246870916d207b40614b69884206ec2778005091a16dc38484ff08220b0c17880c289df1a0c79040058a3e10843b085b70b7a1c2400281ed0186043441e8bf3075a0f0410c8b6908ca11ec24e938d055e067c09a913d042613bc16e8d9696d310840dec4a1002a4a0a002c51f084206ec3b085b70e12359c0028c5f16260e3c158810b021a128c7fa80c3037a4d5416941bd968a10842ca84a10d5606847ec8b6724ca09f416d8213037a1b7c83786871eca38320decb691e5a275c0de8b1498b33dcc1f346578ad21c24061810d107a105c27b86568a3f1464289842f13ed13be2778b2f0a2a2782277c59509de14547068dfc89df2c9c8718b08800b06ec21085b70e12359c5898b450b22) (ReplayFast.packedGroup 6 0x11c45a84abb806618d244fc5bd113e0b6c55d4d0395ce340c56e4ab7999a2ada775c13f20353b9612280a08d4b00bc1968cfc8777044c98e83bb1031189635284710c493b76236886c9d8f11ac59d4ec39d86244c23489189d8711c423589e89d333a644bf846d12e53a662378471168107be0f7891a9d1f25ec68189829cfb21d423888de9cf70be414d4e2f834e31ba6e4c2d1198e0bd26bad32f05a1358e2de8c9d859a452a0a0c2d105a6086c0a080c2993732747178c9b1ac524ee8e48b3d08d22daa400c93b100225ea33fcef70cfe2542487cd750a0e14544e745618ac2243c16d890a990f321c49882db12a5321e16e82df1461320e0a291f097e739f414a4737805e00b400e81db0e6d2ade8a08416954713fc8a08aa2833b06740cc8416954711742c78edc953b462c237846d129127be457846f10cd25f649b846f150524ee237846d12dd21164228a210a86288a422c5470a962ada3fccaa30529183630691b515f11abe18386ae8d03030411385188ccf48e467e451985da0b42177d2b114b2151c5ba41e983d22a74238893c83d311bc236893a83a31fe42378680837f2b44238895081c327bc238891e806700cc64181bf0a1e07a401981d10cae2fcc2aa800501c214620dfc1e9190e00cc5f982ef108a199c0e88ec708e216840df855511a610cc28cc7c9244907a601981d1190607a20e8c7090aae19940eb81d1232e48c4257907b00a20be4772450d923a11c44f64345932211c45aa41e983d211e48408bf283d3143401981e9068a3b0c4be41e98a1a14640198595244a26b448e89ed03d2372419b854d020a498c84c837f140e0ebc7fa8a009b9326b416f891c9a2712242e94c87806627842878b3283d30dcc0f441bf8b2a3bac0df87129907421c332424b9e42092a5f9c0330cc920365cc83148e9b0cdc1fe42ef800a26d42878a96806700cc4d182ee8d8711f407a921f206e0f9c1dd8d1485df00cc67782ee8caf130451b8545148513062a3854d16190bbe01984c10b7a0bbc21086570e9a36bc28a848b93b210b444142ef80660014260880d06fa2a54468859b1d061c443618eed105e0bbc2458b26901b130461a8c830b423bac40687130bb22fcc796480d898230d464185a10b2a2034775871317fe14544ea891126fa2782641c005143224e476c82df23d130d64048a3f0a8e2cba392c4ab0b6a0ed421d86830e4a0cfc64144c18066268c2604c33891a174a4d1c4790d55267e2de92a689e738ec1b88c38898300cc6778005006613cc26087618b7a17d2352c98908d225ba33fc2df145d18962358b4c89e7144c28c8033098203d423e8eed036a27fc7a2888d02da10a468987110d8604fc2458a048983144c28c89ab1e8a283c48d888d0a8e168416f8435243207be23889ea8377166c2f340e1934226d448888830b423cba019c0331fc603820cacaa908d22a72070c005006607bc070923303a639542aa81bb09823b7c2b484f3204a0b4476681952595158616f82dd133d13062bb8f0b083f404c27f41ef80663f8c01992331caa421c0e991f103de3b4c0a382d581820bb455141ef8cfe00ca0ddcf0b26c607ba070d2331caa16d402984ab0e12074c79d8dc88067038420f8032816b155c125824d0b16463a019c00501c2166c0dd8557006602d458f8a951d1e2b0c77582e30e3a4b4c34784811e962c9c16e915112c102d607081bb0066146474785571e8a1d844ff82e325a6120482f8a048067145428989d701c206ec019859b0b16144c77587130d720b542b080b512b20b7423784c08ac3144c78d8b2312ba150c16e8f0885ab3c444a38c871e4d00ce28981bb0aae03842cd8709051e4bbc09c855b0ad23bac38986f900660b5458c40338b363bac38986b90a2a144c01941bb81c2166c2de87090376158458a8a3f165e151c31289610d4a39ec3d2c46d16111a962de84430c66147c87d8d2c8c4b0b7c4d145618a3206ec070859b13ee27fc77587130d723b544f5451f97323d4a0ddc0e10a261454404837d0b3616544d089d705de24442378c350c49038607081bb0a3e3a620ddc5130a2a20f2070c6a5000a3d340708a951d1e155c7418ac30e3a1a3c7a582dd0b162582070cf4d1e8a14643528229000a16f438487a50f4e283c82587111d163a3c3b082cd1866345c14b82950ab615840e781bb01c2008c16e891a9e9b00142de85130d4a3a3c82587130e1214544da89d713c21d84166854318663b2414a82970ab624440e781bb00453a3e2ab92ef027215a474782d3002a4c2a7a5cc330ab64a7c7a4c27f0aed0386741871d0d1e30cc1d59093253e05f407042d59d1e4a0410982d49e8b00144de851915293cbe16f8f089b8b10d421788ea8d4b1a942de85b5000a1c246e28295052e09ac7868ecd009e06549aa87410bbe15bc27e4f2d92c20b7c51f4dc5859a0bae17682eb1afd1a962de80050d4a0b44169932f0eb24094666804f0ad209a414b82cd062a127c24b8c5e8d4b16f400286a5254d20f641e88828d4b16d400282d105a60a6c99786a51b8a0c5417383bd241a15dc8b68ff49b8b0a346e282270276104a78fc0d9275d0f5e26783d69e1f11b42348a569e03354c07c41738096013c0b94edf8956451c1919200993f069c48a49fb9fea450478043138626350c250483d886610d44eb47f993ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10b40968f4b038a16544c1937d168d04b62de8c9d025907a621085bd0a864284632833508d6306458e842911e104b62d080330be6170438981e90b2a04b416e937d038a237a096c1e90b16168401985bd025a21d22f9c1e90b7f23040e2c4a70a86168401981c483d3358c019809b03d216842e0871d0d1e268c219858b1cde00cc2de812d12f507a64d1809b086616840198add0a8607a22c4c4650d550aae3928ed115890a0e46d842911910856438842910d504b62a1812c83d3129c0e2ce9f0396267a096c4a7257a3a7a06bc5450c69026e01985bd059a026c06b89c1151622d42e287130e3a1ae4347812d14460a04893830505c2250c9458aad052e416c0738d1b156904b6019809b01ae22d454585bd059a04b44a18f9905c20a5414b82d303aa268c733412d8066026c06b85c50e261ae43eb85bd059a0a5c94580e7155a346c7588ab481af026c2de82cd006616842df871d0d1e035c4628891025a2294140912705c20a546ba87f905a20b4c1348ccd1c2904b604d80d70b7a0b34448812d10f200cc2d085bf0e261ae44d188ed08de0a5414b81d703aa039c07c89031a36085406d88fd244623da096c0330b4216fc389928b11da0a540eb89030c6e238a06bc09b006616842df871d0d1e035c0968955038a07a417085bd059a3c6c2de82cd052a0a5c168804f0eb107a60198f9905fe247c1408932838b035c09685bd059a3c6c04d89d101ae04b401985a10b7e1c4c2de82cd052e0a540278ecd01b603e40e58a330e2219e43718af90c1a1d6487e84c705a20cd42c482e11d562824155412d825a035c2d0809b0b7a0b340198295052e075c0ea89a301f2036c16982e11f3239ca096c09b006616842df87130b7a0b3414a81d715f2268c570863715a9035e84380330b7a0b3404d85a10b7e1c4c38e868f01ae162c096866b24ca0df45078a750502449c170862a825b0b6c1be8a7481af168404d85bd059a162c14a82971d9a039c07a813f15c23bfc579409b80661654383809b1152171438980d7112a0b6c096886726fa22b2096c707013621fc45480d70b7a0b342f940d780661c1c04d88a90b7a0b342c5886705ba035c8a588b281af155c2a18fdf0f9227ba04dc2830e0e026c0f485bd059a3c6c01985c50e3a1a3c42280d7038a0a040968305128107167c185c50e3a1a3c389863b0b2a248c51081a7060a07149be84a723060b84793428380661c1c04d81e91eae26cc50b8547025a2a247ef85550f9225f20f4c09b0e0e16f4166803303d217cc141462b852a0b440e592ae8be717cc84388448be7421c019928b0be60b6c0968fdf155611b455045f386fa2882141d087133a151c06b41e981361c1c4d98a17006604b48438a88825b151c959409b8b7a0b348a5809a81af38c44de409b806616f416687070b161f6449b85c50e3618ac38986b90c7608a44d181e91fbe150c2a289411556069c0e280e90be604b4099815f01ae0a0c803809a926f175c16e8e3112811f6638380330b1624dc2de82cd0aae452c54484a70f922a0c3ec8a809f1b03fc4d347f19e8e0a6a383c5bd059a1c1c3f8914b1e3715543e48f0c8c17077c3054f0d852a0a5c76681d91ccd1fc684387078b7a0b347c68f8f0e0e19fc01985a10b7e1c7434787130c760a5414b8ecd009e039c8ca81350eb20b4417087f1100a3c6c89381ee8fe319fc4a88a2f037e1fc456847079f1e00cc2d085bd1f1a16fc38986b9059a155c38387c90b2a0a5414b86ab03aa039c23980f901b60b4c1708f0d1a36262447d8f9985ba0712786c8eb12f647540e38b3c9aeb3c346ba47078aae16842df87130d72254446087c915ba1c1c5778f9388e61aaa7c7c5bd1f1a0b347c7858b251600cc2d085bd0b7e1c4c35c92a7052e1f5476680e70a8204fc49d8f5b14b2346c5354f8f806616842de8f8d0b7e1c4c35c82cd0b164a2c56e92a7052e3b34073813f1a362bba7c6c0330b7a16842df87130dc63e2695e917a9f0f1adc49d485d90ba174a739ce73132536de86785591b6d3b762378edc822f0b7416d8928822b045408b931d26513e166ae8115263a4c9c0c68d1d18ba04946d54db7a48a36da7c1c2dd05b6248a793c1cb05360b4c7938a1a8287050c36f4309a216001c1844f81818a3e020a0c02502811d1e255874683cf1c240f3425f8b1a097a3e8d0f90fa1091e87c82468a2319942884419887e106204bc0c5012d30ce1ae8c328d8743ac3614021896e0082636c47720e90c9e1938c6c98ff021463f4c798b2a31e2298c5b10a610d562a48354820b11c40824f81807e3f92225c46908953dde2a993789ee710a48f64037825200da33ac46d0ce90c2686783089b6336c414a4f6d9eda10cc21788b69edb22ec21a8abe9ec7296416d8adc9e973d2c7a6842d1ebb21a416f88969eaf24dc16f8a169e9b28ac16f894c9e970b6c16e8865085a24aa4a5ca2905be252a4a4cf4b12920b7c5134f4b85b60b7449349559e9628cc16f89549e970b6c16e89329e8b10d421488f69ce700cc4b9881312fd39be0d391889c9f3994739836b18c531867318e6f06d63182621ce4f18860dac7264f2f80a20d2a796c33b06722362064c08301913c9e11880e7026a0552790c11b1ab93c6e45181c5125d24f649e846f08ce24fa49ecaa908d624f2788cf11131a11a44b94f1188d6) (ReplayFast.packedGroup 6 0x2f4422185f100f23a942b2931b06c614446018c5d1bae3824714803904ae01c4424880502d6107c62980cc80f3058c2af800f17a24c344058465051e38147af85f10886217414d807901ce144471680cc82c7003c405816310fe0c347528567002a41da0b1c00f10160a340b183171d4a4d2418a84430be20b142b288151e520d8c2dd8bd5113638746298511110631743fc8e089137014c7aa428d801e0a3c146889b058a0b2c1838573184a01e41698d310b7622740ec8f551c3922762f884430a22379244dc573051e003c2a7889b113a4dd414b8ee11aea01e42dd84ad0936387244ed3011c19226e72b85d0912f208404787590c1e4852424c84918b921fe0078297009e03e406d929b19020b5a17dc81505f5210e6aa89da904314e429d80910c1d058e1658316801f003c3f8800f1c0a157c22185f102c60a5414d9137061a039c0b582270d46300c3ec8275246221fc42184ff103a1444066469b933a3e3443e4163801e157c22185f11c0a4c344108295053605ac8f886af112e036c18a8c0301f20b3c0248ca9134226c4019816282d71a6c0b586aa912f003c2aa84db19ca12bc93c829a912b36ac62e811f1ab921761a1884390fe314a0b1c16310f91abe14686ae90433d7c81f83148e0f1c1c6b98c0d03fe370a383cde319c636d224dc0511e01107e02887370691058e4d589af12161c1c4d2400f8c42003c434800f1042126c2f685f110ba210c43f8c5305260b141358d7505aa3b3489b8c9502c636ec24b8aa30a22347462e8805083d21fe75d83631caa1cda421c053108621a62aa8eb490bb208442e85551c19217675a800e8937110c165849b21023832410c00f0aae3ad220fc5f111ae234446588c9266a204a02fc41f03fe017a20fcd07023634e2007c709101a2084183828d001e0b4203cc57309fe01e420f8ebb0b1a45ac39b4821852e0a4c41086739e1a383203cc57300f10a262ba8e56819b27644eb92b513c501c606681ff051219cc0384849900a3472422c8f7090223f2421d2d70691201608d8f848ff307fc71447dd805a007407c47d9853647c40288e668faf387c0ff8dff06d6380a3c8c23d246d1e0e24f8316835f032c0d747798642355a3b0c8930856280a333c5910b1e199a392cb8909022e5214ecf470c420a7238dc2f9052d1a7e34f8e368e0f11bc074833b230235c222ac59708a9107614a8297009e1072369c3371b3d1a7e61c836b1c7513162cc87290dce0cec26285872131195e34f8970845717641158ec712d118ae4948471148d183621a842911e516fe2df847108d224b22dfc92708d6292a260c91908ce24521ded0d30f0611ac42140d7876e035c192846283d312247fa83bd03d106564248194884b051416b43cb8dc61ae4262858707a50c2e212881285df023c045824e845715145894215a4463fd42448ab683d3450480641c586720c2a0a1cacb0e7e2b3a096c2d7198e0bf206bc3b70da5026e04d80d7025a22d421a8a98825b035c04d8b450286168406b8033025a23142e087111d1621720a1c0d7025a026c7a288d4825b04b404d843501ae168401981430b821c743478e6f12c9050e06b8ac6825b026c219843501ae1d8458c40d7813604b406b8143115e10bc4554143825a035c4548033115a15143b0886705ba1e4206bc143013610d4096803314fe24e476c8a8f05ba035a0a1c09b08661d84843812d0b362aac2c58a1d237626e2096c0330b2a1684096814303d208540e285f30b821c4c115854718ca3b74789422b8b4200cc2e087130be61654432937d11350856843809b025a07a40e282150b4200cc2e087130dc608ac17782db0a8e20141e58467223a1adc47d42ef8066228c25381f7113508ae096814303d207142d080330b821c7434787130df21b8c44e88eb05b6009c850917b0456236210ac033028604b404d85bd153e227c2a38805042a119c9548aae842b050c04d8033025a07a42de8a9f0a8e227c40288d908d24aa447441e9828604b42d0809b006610d421981e9038a045c5b38547103a31920f4d087013616840968143085a10cc0e2803303d20bbc2e087130dc6085463284c10b4200cc2e0871d0d1e1c4c37c86e31f0e46ec850917b13ca08ae1ca901904564a7a260c6b71e1e291a10ac143025a00cc2de8f891ec507a652a8b63237627ca0e2c09b1eda050e09685a1013610840198595028607140f485f30b821c4c38a8215076a0aac4028465098217ac1f242ab8a8e151444d42158b4200cc2e087130be6165410a937d050507a60e28143025a1684019889710d23d742a38779117107160e2809b08421b0a0e2c143025a026c21081c503d20aac2f985a1006649942df88048be70b7416d88648557108477741e9828604b42d0809b00661d847a5821503d20aaa2dfc5c10e2a1c4c2ca8e7d21420cd460c84c189824df423588dc898321cc952886c8557432447941c58b7e050e09685a1013600cc2de843502863aac32b85f5184e17ac4af8c648287026c096842d086a050c01985a10b821c4c2de859514760b6c2fa895d26fa2c120a1c143013610d4216812d0b4200cc5608a250fba13042e087130e221be474582aa8287026c21a812d0b4200cc2de85950b821c4c38886e31d1617d40e28eab066a447433f8c35028507162de809b0bea168401985c10e26)) (q (ReplayFast.packedGroup 6 0x14e629c853b09720e32491cd530061247e14d906902ca099a48acf770092099a08dcbcd19f22fd408d8d2284573a6441a87130e2a08aa485cca3198a2f046598c851c66332a47bc33f05f123ce251904491e3486c8be8ff4883f107c16948ed842e14e2276c337067625ba1c5c031071613b2475c34516ae3b44238899291b7475c233846d169d16062c0830e89d3129427448d995ba10cc4604159834e0562462c27f23f922e62a485da916b153495248af89ca478a456c095174d22ae1428b4c8d5f15242a58a2686270c4c3578a349153165c9b448a5a3e2226c17e46af86261aba44ec4790f0a31647bc489b8182089c6634897966e2c3c1c08b2a90ff0cf480481f690bb333480d884983320b4a053cdb9014e406a41ed0251b9120a6414812b02422f8a414cbf90246349a3b0c3e10ef10ee658082dd133508c61dc8d33046234fa0bbc1770ec22f62406c54d12dd1e763ce8c42900b376414c47ab92b62ce44b0479d8f3a30f41b88e468f3b0ddc1b48c3e8f07232c65688d08ef31f74797446386a210ac71d43c3827e11dc1e1838b08c51d1e25284e70fd6131a39bc5810e61188e3f586228e0f1cc479e855b08fe3a9425046af85ba24d2326c64d0a92152c52345f3938a2c242a68a3e8a6714cc2f98b768c9b29642a68b3c8be70cdc19d8b588a670ce419d8b4289af11cc8ba44b1822e252a18bc54b27110c4e16f82db12ad0c3e2cb9114860f17cc7ae42ed8256364a16ac79d08de119c43942698f560c3a0d9c13b0365047e61d8d93023e35220d9c2ed05a505ae1ff82c0801f003c0b582d50c9904e621d8532801f05ac0d9831710d204e40b58269001e4b647558e0c83671c2418381b31a590c1e189826903b2003c0b5828f0e120c1c14b80f92536036c16b8c811e190c4e147800f02d61c247068307887611e41894269852a05ae134816b05ab11ec7ed42899a3a3c8462e4277907a278a134c16b0e12147a11fc3e1253505ae0b5828904d208fc0b58709058a003c7ed85dd04ee0a4c0ec81d70ae6439c7698d2d112e0b5213bc4d522f209da134c00f0e120b1411f826903a60764258908122d6124425783611f8509a626b923504ed08fe0b582c5047e3c2c183800f05a20b4c11e8269199a34c4401857318be0d8420b423f853605ac18386af06863ed41f185df05a208fc405920e8d5f05ac18382c5001e1c1c755828f0aea177c702873708e60d841af82190d5d1c1e16882d304d2333469884168d3f0b7c04a8dbe8d371234696414b82962ec2340cd3303f635ea322d10b064303dc734417782ee049408f8ce682d705ac4348644842b314c1908bd70ef105ae32281b31d6a127424f816b001e0b142a786ab042a09ac0a390768c8b1c2440645ed89660efa2cec59d1795140620285008a3327f42188892896312ac1df4483896620a21dfce4b077e00c2175c9a10d3e15344ea416b853605ac00782eb08764a6c91842eb82d60b1400782eb1f3e120a175c00f02d60c547b7848282d705ac3848e570bba21fa0b5c29b09623814162800f02d60bac18a85191d6913e65b384f88a33153c10a868089f3297c21888a6896311e4405800f1d56439c1628d131f6a05ac34042778b221634257829b06c209da247c55509b1120e3a38ce4801f01fc00743b9990a120c6514163853612c42578022801f003c8438163001e0ee424792a30685123e0078443210e40dc2c592d887cf03d41a143b982c6003c1dc9087091e03d481b8e1b07cd123e00790870686058a1dcc163001e11f4138d0870685058e1388163001e0ee416582890c990ee6007844321d603d481b81b5249e38940b980a084e3003c3228163101609c4355800f05aa3b3409f848f0c6509c614d800f0bda40dc2f881631016421c16286ab0bbe0ee462980f3263a06d41b18fdb01423fa41388f530d3613e416780330e0e32a44d843b985360df40738b1516122cc458f846d00664ad20b1c47b001f01fc007851902c60f74840800f0a32058c1ee87830d564b620b1c5190f06014c0b18293001e21241f383b9213d1e0e00785190536058c23c880b0e120b2c1629013100a1f2417c856f1e7616ec5cc889a8a33058c384800f0a320a4c23c880b07d238943c14761a5e62faa28cc1630e120b2c007876110ba108423c87851016163c2c883b90bbe1aac2a0889d0a321a8c90085110d3e227e7ed8c02913b10842b78ebb09f614443bc489b993213fa42ec85d0e12212443fc49f1fb6203242ec163001e212440587090ec20b2c1f285df0d56163c2c883b90a82217428c86a324021444923869e90bb3aec629484988f2003a414c5650d2a3a746b2481580a60d1a3c1cecd05aa325a340d1f10d020bf228cc2d70a32325a3b0c7830ec120167da87f985360f8c84047838aaa12c426c47618aaa13642578e7a8d3f27544d089e3122211c416f86348d37336c7148dd718ba3574118934b0d35052e0a581fb1935159e2388ea88abf30f462585e3189d137e8cc82e9083f484c15d4163801e058c146c54f0f91058e14a81390e12003c146816325b10a36007847902720a3460c908105aa2fca186cb4b09022d4a146c2890f05058e0e9833f0e350336414876080f337c40918d3480e32f4c34f4039807213842718e40807337b426f8df6801f01fc00782f7101611940b1930d0abe) (ReplayFast.packedGroup 6 0x3c00c80bd02c616f41da87e921ce1a0c078860f22464a9a05ec00f02c600640df8add017a00cc46c85c50e260a6c35c80e707aa0cdc56140bd8032003c0b180bd150219fa05ec00f02c600642cd8add12a223047848f330a9a2bbc7c98a2e8033003c557800501c2175c2ec801912922f5c14d870901ce02f41ca82dd12e625ac95a8f5912d21c4c38880eb221603dc37c8e8b12da3b441db831112e10e564d185be817b2abc070800f00321c2414d8bd70bae001405e82dd12e63d6438987110df23a2c76889710c8a0064070800f155e00142eb8bd7017a0b741ca40bd85361c2456a8f590e261c4437c8e8b1da22b4c05e8645159502f62cd90a106762af200ccaaf01c2003c21a8583017a442c14d80f70032268c38482dd05b617642eb830712aa24ac74480eb0e261c4449686f91d160edc7688311190d00660708aaf053602f42c182dd05b610d42ec800f122a0c1c4958e8901d6006426e84b0817b038405e858381c2167c21a800f0b06268c4aa8c2716c63d322c1c70901c22abc14d859f01ee442c21a85d9000a003c48a860f060e12c47a6928d01d62c7477e4435955e10d42dc8163027112c66138c870672453221ac0e10c9e02f616e8aaf0536039c002800f09622a042c184a7017a21bc4ad843523a1160e4bf861312c902f619e80bd0b064282258c3070ffa12c2327caaf0b72058c09c859f955e03842ec85d7000a003c0e28f6d22fe12c4540859b21422b82026c48100990c2e2cf830a8b7f2b3495a8aca87a72b2c2178abc84573aac479912483530cf41e940e184560a6c07b910b0e1221b423c864f155e06a400286350d5600147ac87111d161c4c37c86e30b36238c23580e10b6e1d045b48f1114ce16fa070c0e1134a29447688a4e934b4d6c5f78b5a91c7166c4714913834e1ea2471c973122646ec493486d851a08aa3a1caab21cd193e1158479206518ae3559264845706a45578005001e193c3a183950b3618ac7c9822a872b25cc489859b23760e523a1c1630a8649945a089731f26166c5a88f3311c5193e5578005001e193c3a18a810c573d6431a871d153a07443158ba70d1e444a3a1c64f03522abc00289690c6a125441a464f955e00140b185410a960a6c54080e70c9a0c5c59c859b20be1d0c4d2439592d2249c7c9829b12da38d443642a5839a08e20d4caaf03522dbc32787090536442c07b846908e2166c1528f11123246ec2c4892c854b00147ac87130df211c42a483b7054a0c4419c83951c3246744b14b6f851a06a2498c095221106a64988aaf000a06a423281d11d32166c8dd86ab0c5524c655780051d0206a2327c549000a18d2152c2a5000a2dbc00289971eb216dc389864f16d1006600c892d126216dc2598b6897af2a044a44bd388e22442247c9b51222168490c84210b2a1b7c3438c6f05c61c1c94f41a98a9218d20d1c59518de0b8c75381a30352123c751825b075643925e6c54f018209cc4764bb186722c5a5d3cedd17e221ba3c1cf2d0f052036406892e8c5718ac236846f124d2d1e0eb8cf68b5712942d549fb887627ea06bc47501ad1cb60eb8db68d9f119c96a46c58e123ac2361c4271de9112e23586ce8307060c39643c58d861b1201ec26d00790d565a383c4817b11b41aa404d8766112a00cc2211eee013448a8019017a44a48344b87871a004a5b1c3391ee516062c08c6496af0cf42654b47811a02442304b398c9a10cc18bd38b062e323a58ec3b720412c6623689d681f7042c07d4b13a5724ebc2504b0586a2334a545c4ad0aa23abc29e422b8b2a17041158c6487bf0f7c5458c0a959f07ac16144db909e466486384da956f16e420f4ab585d2213c351841e89b73ec415d448f8b2a166c3984283850610d470b4267893e364a026cf77009a099a184c4710739058e24790cf02c6123c2ac830909b51f662a281c68613123c184929b05350c2614d8559219e001c18488f7043a4dda297ce9305a5123e247870902c7058c672448f891e2abc91882950536104c29787d88ff3431c91f452f80a214bc73391c4891f1fe414d80f701e22ad424740e18a1a3b440704ab58e123742557c5bd001e4a9a50dc5490a96286a531cbd1006529265a1809514bd26ae7ac87130d7217543268aaf256a161c4d58a4907a60cf45314707834209fc383425984b208240fe8c1e955f170495a871313561b8c53181f714912ab62b28d650d2a4cbc76584fe90f33cec51348659fbe21e42a388649557449425d82f88a5f12b424d852e9547154c307808f26ed2a8647f838111c92a7e49089f1012a26c2545c3df183607e46144a81922a0a6a282c4b30a0929d65ac8b9507022e7a11ac2db046a4b248934a599cf245ea523ca4723e129568f8889b1d0d291e44d8c9494670b5c6638c94944f3af47f74a2382e248b250ec04b1dc9285e5a18a0987022df24f9d187260d16ae2d581df0a1634845f749ef9e5e27968e0829a8517155c1458273049527164e2898f08d225d24e2c47108d62d4a4e0c1cd061d26ce5c390d7120526be5f6829483230cf40c8471b852a073c38d49ab8a9615345a349a59496204c52b44c1898211ac23789f48c370d4430d499f9c3a00ca4bec74125d5252e13f91708e8f0d443a343fb8a660fea4a1c5971ef524de1c08c509267104c452492986c6085229dc33d0f41))) (q (q (ReplayFast.packedGroup 6 0x300c8e1901b05fa1254907826c8fef0a6c3fb903707ae4c7442d886793ae220c4da89d9074a03fc2138d4e90b7216c0fad32f03e9216e3fb847b0fe2227a3fbc7f70535047608e89108fef0f5c00782cd0fee17fc40e85f30402003c1668f470fee38140f98c0323863f6c23982fd20351fde2e4858f0f0908064888883023b26d471789c280bf2f2c3fb805f023a04a45ef820117b9017e02f8c1d040230aa3fbc289023a04a45f5426d85a209b46e4461b90c611bc44345e58b2e16644fb459d84b2394a1ebc5550faa003c16687f70b3a171c11f83d7053607647aa43d787ae0a6a2cec00f059a15543fb85c9212e16340eb82930bbe21b46778465001e21749c2855526be3eac023800f20be441c8f382910a6e156c75a82a310b6046c30d888b111204d42f2411b8b3a046c433486d8aaa177c84b81d703a633bc769889b26aa47c242dc88310b3167408c886a905b226c0a391f0901b245c4f3863f134d1fde3fb88018aaa395a3fbc00f21220b32151cbd5170633744bb81a70545186e4418889111e31a4431411b90ee186c4384119823605dc5e58c150416080408c8bdc8fd316cc2e647c79bda0e9c6f947ab800a3a42385c297009e074c3858da28f332b243a38b0e819b278c5098a03153e0334582474792ce29143a1c2810c0d0afe2d98181052e03c415f82948e83431c88d82d08e17164425780fb8b7203ec01846b98b7239da357cb1b08da2c3a34bc5b3184119fe59a8b8d16f63b545ae464f8dd22e5a326cced0a45191650789dd141a27fc7388a048c4b274c16e8920864303c419044f58b6e13d229ac5110b6e359429a869489b70ba414cc4db0b6e3c120c0c299052e06040e782948a6b3e9429a46138b461694500429981da184c14c826b057f46147838721057e030408840ed852a0a5c07980ed1f224612309c4130303060488d86972309060615f82bd0302007a2f4c885067a221a2f3c55d0bae06fc2e2c85b14b116fe8d285b9156916a63cc85e88b3f3fe40d441918b2e11b40c844238a12108a2c1c5a90a1235c43f58f2a8adb14243a3456b82162162195c5570aee0bc4813832a88470ebc21191ca8a7b12fc622833d176113d68d680d92309023e047808b04990cc62a98331200113b678382c089632f347f3448f818215b221ac2e9057910a6241851087a711ec40543bd8aba29621cac54b13810c5e166937483df08846e44117897e045a0d1c22125fa15ac6e441438aa6409c11084f4822f045c0a185130a2a27520a1c1ef017a003c04d81171f26050c05e81cb0b36068c74f414381363e4c7ac83170e261ae42cd809b0aa61f240708abd07a62b2c19d8142862f07541708b4683df003c08b809b03de2524740863483df003c08b89490a961abc50d892705c64d9c0d38316838b25c44708f33167d045e2a4800f022e141c2898515038a026c241890f05ba24720e2c9c317a6123a08bc00f022e3e4c04d80bd0396166c15081a3894607ba08bc00f0136153c3e4800f0a9202f40e58f51013614747ac87130dc6132c19e8339038a1eac3fb81170ff6303c0d18a9083df08848348b87198e00b40a3412d852e4dd409641bf905a1c2c37041398442092a05ec00f02c6006405e8ad112de27ac55780051eb21c74347813908ca237c0d38f650d56293209cc00f02c6006405e8ad1155e00147ac871d0d1e1c4c31d896f05ba18d42a0813924ca0a6c073839511bd04e605e816300322abc002800f15a225bc16e86350a3a06fc59e8139086906fe05e81630032166c4b7849511be3ccc5a640bd837e003c0b18019096202f42ec867f0e120a6c540859b01ce026c01985c10e261c4435c86f91d160ef416e898313263a3c0758ed12216001c4c481ef13210ef6019859b0b821c4474587130df21ae404d829b01ce1c245738af91a0603ac768910b000e2bbc57b81ef975a0c420dfc00f02c6006425881bf09da026c01984290c4a11c47ac87130e221c7437c8e8b0d1e3e4c3128801076e07bc1de892f224e0b84169800d028a0c4447544ed82c60064214828d100110a62768aae837f003c0b18019096202f40df84290b2a1b7c3898ae7000a4a3446044298b2a1b7c3898ae7242210a456144ed800a18d4258caaf0a8a02f421ac019000a17542a081631eb21c4c35c829b01ce12c42768a81136610d2276c59b0a821f244d544b18f923a3a21ac7c916e90f561bf82130a7903862a085d70e221c74745868f0bce231417f40bd817a038421a83d502c60064007809b096200cc14d910b0c6a0b7438489931eb20c84389871124962642258c9fb0c490f5621a80e1017a0a6c073801902c6200401986351eb20b74389897b10ea1ae421983d509da1eaa21ac0e1006602f400c81630bae15042ea854524ca264c7ac829b0e261c7448180e70c761a3c1cac1a7060a252c0af40e18032003c0b180e1155e12c48928583086a0e522c1d12509720ef43a144b18032058c4008aaf001e2a041cac0050cfe18d2070c0e1076a2abc8918395086b001c8858aa2872b0ed489184b90f8e2aac14d41398b7204e2070c54d0032058c070849515021934535870f1145038600c816312f620344738f93053638d44c440bd8032003c0b187e9037e02f41da80e1013600cc57c85451eb218d438987110cfe1be4745910b000e3b441888af681c3) (ReplayFast.packedGroup 6 0xb1c05343ad909a2c921d3c7f918e50ab62d981f118e507760ee8b1f055a156c2b28b2307322c942cd80331d22170417087130df24ba21ccc5af25120e620eec3a70b6e003c4ec8ac11fc628ec1409289164a00140b181cb1ece077476f8e54874f3f8c1568565246615a4007883c866300cc72f42ad855a0e9c0078b250906026a156c3bb25122c9415680050759087e16384b30b6e0a5c10f833124f6013c49143bb96461ffc9448b2500663d6438986e3075a2c7c8bd81cb053602f42db83f91fd213ea1d6c5b7001e2b044ec84ab1fc6058c27e8a3b039607748fd43a78b5e0e6605385ca855b27645928b1f0a2a3d6438986e30e32196c1568a3b06cb4afc9778ac103ce257416e891311990ab628a935b039a2fbc5918b210a9e003c2db8505158207747b442a38b1e2b3a147c00f059909de59a855d166d09d6203811284b30b6c8ec4199897e388200fc199003d0936007809a846b00142c0404b843216dc55640458242048c6004015802a072c23d90810eb2014c022804f009605cc0b88135059e202c8128275092e127c63b924f18da11ec8408c79049a08d41fd8dbd04b20de42af42599cc639342f18e64849b31e41268235806608d46f2424d96562c6c1fd8b31161e2cdc1d887a0846b49947ac8b4516ce3db438982db0dc61b7c8bd893a846305c43ac4015a10e005208dc11b06d20ddc5fe40158eb2013c774804b1ffa127c7d382971a6e00520fac557051e09348c786a683e711a475f41d18b3246ba0b6c5970a9a1b8c33586df21fa0e6411d4107820e278c6c9803302da0014241416d820e278c0e889de820f041c86584410ed6276444189d7136a07d407f8cfb1a4a03a40f99213122217740b641f5936a220c2bc89d883e703a43ea891083a30014019851114c62fb470e8d771d5a07d2083cd910f2607cc23c81070462278c2508d93006614440e88217091a122a118c10703e611e46c890cb0fd2276425083631b1e0fcc6708d24820f173c4f18d91091607cc3418eab21ce0ed42da87931e8e220c08380d90e8907ce2e881f283eb138c6c741f384ee36420e8c5370373154470e905f1d5d004630e869307ea0e9c00883cc824f2f5466e81b90ce2049c5ed41b999ba1ee45e4413b9052352a055d2cb241a13fa053c00f059a00542d78fe9002a003c16685af014e02ac33385930966003c6ba84ff0ad220f408ec4990d550466140823481570a6c00782cd002a02ac00785af0af6046438483f88233164c352920081571c24149800f059a00542d780a7023202ac88580f712f9046e6cd837117f50466149823f246902ae3ee8e050b5e3aec24984991cae33f40f9855708ba202c52340a7801e0b347d3801480c30b9c9204015801e0b341eb80610526005405385ad08fa4b6422083ea814f0054030829307ae003c16680ab0b8e029a055c06107ae0d0c310892905f6018400a83d705260d0c433862117da072c00787d508f6162c2a78a2302761b1c553857500be234446980ab0a16179a053c7d508f6162c2a78a2304d6200c09f83c7144d005600782cd014e1104030800f059a029c2e3925f08420bec149862117da0f5c00a918f093e1264355880b1fb618ac4018a27075a046408d8ba7110e2224447888d0846224208cc1190ac207442f283a5037204747ba9099193d0476171811d121906e64e389cd1392273c21189d0823b0b8c0dc89b8802b0f5c03080a7001e0bec1498015023a21ac45b82dd01550476007918f103a17fc3108bed0932202c7ed862b10b20472053c06107ae029c0fa820193464b620fac061052631dc053c3d706860184310892900c20bec149862107ae003c4338015054621ac45b82dd014d00560078fdd002a49020f9d135071a12541c740ab9106029e46888d30a161a02030c0a7206e1fc414d83d700c2029c00782cd08820d8c10a8fb503e60cd423c86ab01460eec07387c910163f6c2b78c0323e204d40c5880d015610ac118899d055a26b2055c87d110a18fc43140a787ae029c1a187f100c21f5449483630842153c24985750ade33a45c0864503ea3012053c29b001e0b3403083d70ef2029c20981f30fba3d1c07380ab0842171c24984991cae15d4405854122da300c25e856103a20e942c98eb908c204d4406820104b20b8c1fe89b884031794309820084b3271c4e689cf0b062742100c3fd13f21cc2055c06107ae1de43ee83651e8e0852053c7dd06ca3d1c35584990429018614d80610b1602ac0308f93014e24444eb8883136a210c4ec40a781561f740308f93001e0d9470281f31e8e1aac24c820105c2409c16980a705fa123c13085e324c209641718bc5152d0806030800f1e8e02ac70281f3180609fc7c9931d07ae17fc35584651502029c277820121ea09849308ea705ba258c2ae896484033d1c00782d30b3a0bf40c5848f04020984469855d10891a0646888cb11a60644464420190521a0462040ab9346018614d806107ae0f9c03083d7001e1de41f18fb50be607cc05589dd1222220c4da89c313aa165c17181c68157011c44f40618536003c16687f70b8e10841eb80e71e8e02ac10090370be61f5442d89d7138627644ea82db08da018242dc1f50a9e003c60191c30d8f33a47758a9511a22c7c5938b090d8e2cba100c00f1dae17fc40e85f30402104c0f9800f1e8e)) (q (ReplayFast.packedGroup 6 0x35dc046803f0292000c12a80990c061824348864b035a02cc0be817b1be637a47e6865f1a8e37bc880838681ab00fc0a48003045a0fb41f983f11bda37cc06a81611aee05e4323860501320e5c7e68dee81ab35b406a817f007e052400182450132180c304862f0c9604dc0bc84450bc235da122c3971f4a37ba116c03f0292091434c8609045a02646f68255872e37bc8a084951d9509160a480031d8a192c33081791ada05846bb422d86320d9c01f80030d3a0d5c1a9831d1be6137405983a91bde125c6fb8d771b1215cc6ef822d274e37720c6c6a9018a3daa0c5cae90a162b9a03bcc17000601dc3548cf5180e3cc4657412987da04a20b4c5fb1e7237d2094c3ef07e637cc78f8d34821f3d1c60b4079a75e37ca033c36f006b3e2c354400380ce35dc03f8c17048a01e40c68df10252341406c8f9f031635b495c85b902d232bc01a80c5092e37cc911810f0292095414a8733007a1c246ef8f1d0006423c6fb8deb04b60c6c1fb8def1d9637b212ac49d092e0ed420a90811139062e17d818a848b019c24f8d7682d3019c6bb8f7f182e127c6f8812902d23412087c00f036d019e033807f182d022e03d8c1680cf06840338125025615f46828df101b2022c203827509ea0d8a045c067034215f40878849021e019c0d0812b1be20f1c3e38df302fa0494682857d01b2032c02b83ad022216e41f683ff08120ccc657808b009237440458ded052a3af435a8fb3048a37646ee8ddf1bd644141fa825486670364088840907fe16e46b68df3019600d40a68d6d052a1c2475e86631bb20ccc6f5831b1bdd043e03381a1024a34142be80d9011a064c66682f1021d0fe604682f087eb3d047e843d782a20f5c68243eb829a111417e8d6c878f35dc1e38c1686ef0ddc6fa437986f237d21ebc149029a35b406d8616879b34ac6b643c78afa04942018f1f1a090eb66bb8c170afa04947918d04848f1b1482d824705c211fc1c54119827e416c16b82e1042604621c5c0051c790af615e8a7b16ba15341e38b9d001e2bfc50982810716266416e8cef16f633c434383ac878f003c57f8a13071626642cb81cd078d0ef623e80f51c490e2e23d90811426003c57f8b9d0b2e2d742a4838b04260af453d82db039a0a0408c8e9b20ba2e5a1c5cb9d16ba15242cb8a13001e2bfc16882d705c204fc5cb846904b229ec15ec557057a0b841e687c916f6166481382d3174204d45ae846d0a8a1c8c771922b20be2e5a15ec557077a0f242ab82bd173a04260eb8108857b284c2c5899908de0f2459a85170b2e003c57f858b13320b7415e855b16ba1d942a487371d190af62ab83cd0f922dec2cc800f15fe0e2c13f85df0faa2d742328999057a176c34783ac8717155c1e687c916ba0af41c543cd801e2bfc16e87d513310e2e5bd8b3516ba0cdc23685990e1a1cac88786bb0d66024c33f839b18ce0dfc5d08ff50c9d0af62a48545173a2e945d04145828a0e2a134c26105d2213c15e85b9261e0b1498690c70f2209a215ec84f05d20b1486382bc878f284c140860716b90ef63e48b7a875b0c14483427b83de409c13d81e686cb00546b2435b876a15ac6c6435985c626d2195cb7116a60cdc595431b86360e5c1ad92c101310a667e883591c7213946f54261909e089438482990e820b14130937485f70ba455b8434853312cc2db936d0e120ba41628e110b26342c27b427985d20b1414c4261895a0b149868da309bd08f677992a103bb029c94541bf83ae058a00cc0bf0b4a144400c855b037e2cd42e087ab0e261be411e41bf817e169428881dd037e278c4f085c10a8649320eecb31165e170438987110df23a2c2778ed0837f00642ad80bf0b4a14442528261037e313474f84811012150c0ee41bf966e17140df42618032123c0e5807f04c209e489542778dde1bcc37c87391da109862b98c028033006413b85111c8a278c59a8b31166e1fe417d82e105a2084c1308a5885f7278c0df8261839601fc13042778a22006472280bf0b4a17043d58c4d0e261c6437c86f3047a02fc17d8b2f094a09da17dc0bf095209de27383f505f6357a11ec2e1165a4ba45994019817e169428882770b821c4c3718019165a277c59991bb223a29042ab87c90a79006605f85a50a2209dc2e087130dc6157440889e1165e2fbc521836505c20b442ab87d5065608f400c43659c7a12040eecf93165102fe1de82e113b2077459083ad163e142c1b287ff052a0a5c0e5804f017e0b5c66380db037e2c8c2a7860f11d906fe2ae8543037d02fe1de82e1075a2c7c1b281dd24762c841099375017e2c8a1dec9d903ba2c841d68b1f0a160d9414a82d10396084c9ba83bd16450eb61b2914b001e28ec1d683cd0af60f5a1d6c3c7001e2b044ec81dd1642449c34492890e2a0eb21ebc9d9001e2b0451d828106ca07745908a9303be418c6ef43cd83ba0d9414a81d30e820f1c4ec8b21083e20dc54943c7801e2b041b281dd05c20b8c54982d1218e107a1b2c00f1582077491d89d9014e0b1c59288cd000a170438e868f06ca058c0eb8a3b05020c14843895c86cb077491d80a7058e2c9400285c10e223a2c38986f90dc627645908b1f17de28ec1b290a705c2409c16892e516450d960ee8b212476029c1638b25000a170438986e313b22c7c5f78a3b0ab615741b28b228777) (ReplayFast.packedGroup 6 0x48c209bc1fd176904a66558cb503f62f0a087c5551d6503e625485450c9a139a06ec4af09b1004e707801281ab052c0598cea81a311c42a6870c81972c3c5228967159202541408ba90e8d0156490809107bd004e06885550aee4dec10b855b095a134c5e8938521de032c1b1880b08f611cc23c8499093a12448088eaf01ba188400980550526035425882d281ab067c17081270be2170c8aa40558b9216cc053401397a2188439080a7095a1554269801315160b3c7d89229097e0ab42f8829f21c2242c6fc800500aa316c61680d481bb03442aa84ad09a6202c23c922920da11cc545849908f643bc06585d101ba3ec416785930b76062415d40dd8aaa03444058499095a1744269847b2022127423c90ef01960d8c03e929b0be21f2c61c8d0f1c8638ec1b8886a81ab39ac28d40559e9e31f41868095190a2f046698055196503460dc85730a6d032e256800f19ca074c9bd84ad03b20efc6d1855509a6032c75682d32036395c0ce40cb8aaa177c23987d51f6212b423c84d31da63ab40a381971cae105a024c0490535031e0158c82807300e45f440b3857a280c1a889e2812f070404b4099a42612147fd4097844e483c6e0409380664282048c98706a2259a045d1c31af101d603a826c80f726bc001407985d2361a03bc2db05020b8c39e4073999a3384929845e8077152c38987190e3a1b8c335816d0cb61a3c87e823b04223d9401d81530319017623d80bc807f00fc02e8c63040a376a02ec20b040e304a01fce2b186208246e3403592122df4074899a802309bc9b94003852e00446f6807300ba000c01a84791d560f942c78fe8806b00d469a80731bd601746f8803f0eba305c1ba807a800700446f680351a6a03640398deb00ba37c401f80030bfa1b3403b8ebb06be0fb4755840d0eba305c1ba84391bea1c2400280330cc6045c70e8c0713b901de0088ded00e6017401f832d0f0a1f7201ac0111bda01cc6f5803f000600d401680db1ada01e47a38c17007601dc2fb861d0706198203cc0731bd601746f883731be900d60398deb00ba37c401a8375021d00d603c8d6d0122043c6bb80731bd601746f8803f000600d42fe864b018e022a048c091092e37ca048c0791ada01746f8800318aa3b142fe810f00f700fc00186a9011501e6039805d007e01e41738c1900cd01e603c8df300ba37c41f880731bd600fc0018d771e8e305c01a85fd0d9a10dc1e4806680f301cc02e803f08b21e14033c0f9009e0a5201ac03b02e900460398deb00ba37c401f800306ce00d41e4847907ca03740338d3507e64ce436586930c3a004418e86611be60f346f74067806a11e4039805d07ca037475583c91bd60c646f8836700060e2403c403580ba37c40398deb06ce00fc001809f195e01ec6f78397006a34d43ae8c171f021aa403385f707da0fbc34892b91be60e146bb819b07d500d603d8def007e027c65780731bd601746f8836700060fcc01a810e80f700fc04f8caf069e01746f88003012234d41f9807b0f8e125c6bb809326ba35b2049c727018d024602e8df100e637ac1b3803f00061d7460b86a90bee1a4c34e8df3092e066c30c8d7707ae026203dc03f00ba37c40398deb06ce000c1f98fd10d323b1436686db0cc210e46b680db1a5637cc6fa8187090e00cc2228e1d025901ce048847300e637b4049807a80e702441f18051064601cc1a583410529024e087803f01224044657805d1be2000c03383ef092237ca048c05d1be200fc00180931bda404465780911bde011c60b812900cd02460498ded00ba37c40238c1706de01740238c17064a4824048803f202232bc0498ded00a237c400186a90bee17f430e864b0d9a025c1e4834b17a2345406c80db1a6a35b41f98660812f01746f8803f00064ce421b8d3507da0fbc06c92b91be634ac6b680c71aed024e02890811ef101ce01f80730117027c65740738646036469a80db1ada05fc068805d1be2000c1c181031d8a17f47a38c1706f21aa202ec05d00e637ac1f0832324f101ce7a38c1706ee047401f8073195e000c4358899012a2322039c03f013d017602e8deb007e08fa02ec49f1aee124c6f9817d1e8e305c06587c71bda0174001836b007601cc2fb85fd0bf61a4c008864b1fa234d40d783ed003e1d546f482e51e8500fe01f8caf009217ba01fc0931ada022c6bb8f47182e00fc6f5805108f6025c6f883e121020d0a04bc08d018a052400180b31bda0dbc35485f90bfa181432581ad1b0a05ec6f98de90cbe350c6ee80971bbd02ce8438f788127022c049847b20e5022e7a38c17007e37ac0a481611ada022c69a92b907da488c06280570006125c7578df31bde060c22482530ec63532045c00302fe125c24f8df31be2315430f863126821114224807b9d5e37ba01fc03f018a043a01fc03f1be201ec69a8f470292000c60b849f1aee022c0bc407b807e37c40a4800301b23dc46f9807b182e127c6bb817d035a022e0b48648807f052406a8d35007e022c04ccd6d0842000c1ba8f810d5237bc2fe864b018e35dc24b8f9f257216e461792231d96105201fc0d51a6a0cd40a48003032605846bb80991bda0d9c01f83971bde378403d8c1706da1aa46f985f70bfa3acc22d86930c960e440d682230a5602cc8f2829907da3f2a01fc03f00060634045409982c2)))) (q (q (q (ReplayFast.packedGroup 6 0x22a447c854b1122060c43e41898026223407681890a263d64389886308f20724009888d0b2e202c442937d112106264498189001e2204009888d1e060e640d7888e83530b140d441c9801e220416e886305b6162c43e41b987963d8426540d781ae30620d7c863035e11c444241af90c60b74442862701d9046e16382be821f046c08741ad8e1612ac6d141518aca054203bc5a700ed06a613085be833f11b40d4419788e2065a0afc46902bd067625b87f481b3036458941978a9a0e7a0afc5450dd1056616e8158820f11b443f40ed820e03b41e989e081db03b4083823d13ae27540af81cb001e270c00980790cea0b6c2c589a082eb3bcc0ee415f8026041c076927b136a169c00789c306b201e40ba89d50a92057c0cb89e1033a45442ab89a105b63cf485d847f13be33441cc419d802601e44ea8549032e2784076800f138649ec1ac8cdf1e32277c0cdcfa7087e0e620cbc3d3020d057e0af810682eb041c0768599047a275a083c0ed020e04e61638d37014d041e0ba8541122204e408380ed1f2e17420c9c52103130b1c29f80a68273003c09c89c282eb03b49448911001e270c16e8d37017e029c29088830d86275a09cc1a7110503b64f189d5001e270c07689e10a8a04e448882dd08e22aea09cc0ed13c2278c019800f013604e40e5818d0e261b8c8bd908700f104e607689e113c600cc0b180790b36428481b83a481db003c07681cb254e003c4e1813913420b6c07689e30396058c03c859b13aa152405e800518ca057e81b8b188273278c07681cb123e02f2076c9e313aa03b403c85491ea2277c02c89e3001e270c076807913aa15247a889df0966268416d8139046a16dc23684690b26275c1db89da827301e408b8365254d03b64f189d50b2a06fc2568551134203b44cf833502ea421c48840ed93c606fc84382ea80f304e40c48a950326057c2ff8079147e0b6c2f986df0e2603b40c6c0051eb106260c98189031a15043ea419382be1e9458a418985c601e451f815f0bfe06220c6c2e302be17fc58a8079147e258423785f3031309644ee415f801e2b0c0af8a9505c6169c03c8a3f05b62c240c4896117fe02540c68b310be611e422087170a62028c0538baa831b06245ff80790be6003c561815f152a0b8c2d38a3f05b616547ad8d8b1eea10843834189801e057c23e823d1662202c04d415f801e2b0c03c8a3f031203b659889dd11a22c240af80ed12c1057e14082db08e202540d383050d0e18ec77c815e831300147ac87150b2a01e451f800f15860b6c58485f301a24a944b08b27092a20ba03cc13900f20bdc0c1855703121f544b0418989de1aac2328079152a0b8c2d3855705ba1f242ff8731118a3a9a0c1c27b204e0a2c0f74079801e2b0c9448b3100f206242ea8182831300142ab902b0c6903b62d982c71df63ba493d80ed01e605ae7c8816b1f65061e2d98efb058e10fc27b4139801e2b0a03cc2db05ba28fc4b0813900f1060e00286350a821f540c1905f164d060e4b0800508d6166c2e080eb017e359c1698961088a166c0c18b151e6623420c1c35d05fa439a09cc0050b361704170880720b604e41688b270d9e2c540c180bf087644943418eab065207246ca418381d611a4584413988f60b842f1813905b61aac51f4139a0b62c9c168821308f600142cd85c10e261be409c880b0b36170438986f9186a2cbc63284470a4904e6168821320b62c9c8138b2f1d422c2203cc0050aae01e456187d50aae1f2458a859b0b821c74347871312c20b7467882ff04fe04e4277417f8a8a43520bcc1cb05410546259854f02a215da0bbc50b17de1fac305417582020f540824169a24e0b6c604868682a723440e6889882a3485c14840d185be034201dc713050200ec8e7414d8a9e15946b786590aed051e5dd83691779043e6d28da106d63002084c4a71285004e2aa905f002503e62ae860b2626411a069c5a30aba03e2009c0131a6e0eec40085d0818b233c46a838111910136442888b009a224204bc47908761282046caa11211004e0a388690026155400790870212058c01981bf234233bc0468cc9194a2f0c14985df100200042328cdb024a2d1418382ab0c690236084816303a615540a380130066003c04d9087037e33bc836922703e2025c43486730526177c232808d018a05dc7d891f0818b00cc183882510c90236041829f028e043c43480130aaa02346008d7d1b5a360468080c504ba35ac7d881771a5e308c06983a31fee36a2046c29f001e051c0a8814d17b23424679808d1f62339c3828d0d238647940614109a10e051c43480130aaa1f244e2800f02120c4c90281690842054c0ba817911fe2dc419580e907f905e6902831302f2235c477833724c505e6902831302f22b8c58d8a5f13fa0a040d3806f060a2e8c7be4179a40a0c4c3da417591ca2d4c3da8b4282d33fdc051816902f205ec0ba88e5161e10c45a1417b91fe2dc42188b2a82f321ec4b38431130105d60ba851909f202540bc88ef0b321b4a0bcc06f086228245df417591ae291459b8ac9034e02541c08ca082d3481418989c502a605a446b8b2b166e2c3c56481a71b4d05a6902816902ea23943da8b5282eb166419b91bf1b3e29c20b4c8ef149227f40378bc082a727144b3898f12ea48bc4c0414ba36213520a3c621008e) (ReplayFast.packedGroup 6 0x2f40e580a90b821c4c371917b0e223a2c0df812b01a22d245c5814305410346054858b017a07540e781cb000a1c240038c7509460a840e28b4e8153162c05e81d5039e06fc07d80050b7a1c248978991068a2d5409582dd0c6a2e142a2800717362dcc480822120d205147998b908127166c0a18179123d01ae0c6871d0d1e1c54389800501f609a4070806b08ee416c09f80d105c20e2c23f834d0fa2024a035c0bd015203842cd80fb000a072c0358a7314ca486c25182a1149d01ae0c6871d0d1e01ac506890122262642035c18d0e3a1a3c389859b000a152c74f84a324362804035898481c303ec0c6814d0e2a16540708a7316aa0b6c45a40e181f606340a680a90e261b8c002818701d608ac46d8027149e038452d40eb94ca2d2416d8469239d02a60c687130dc603ec00283ed025606a40a680eb0902175446d84690cae0e2c9458b5505c202a41d341a982560fb40c6871d0d1e1c5438980fb000a09a406884950125061e2a4854b149d024e0499265030d03462ca8a0d14e62d5489380d105c2416c4c841878dc60df464380bd1576072c286917b14f201ac4cb414d8e3a1a3c389866b14da281c5c8828105b6449c0e6854b10ad04ae0c6871301f600142ca82690e12061c0e781d5025605344c88b5503520b749be8b9b02a308840a29068829b09a400280fb031a061c0e583ed0e261b8c0a6809302a106a65c8834501d504ae1348005031a08a412389a30b7a236c0758b6d169e0c2c0954187853602f407380f5048e236c07592b516d9054675b917b09962d6c19a833d21da2de40a88996829b0fb40c687111d16166c00285bd0442050c813855305c216a43d5847f0902156c0f380bd03960754150882109ae2d3a07dc269029a03ec57485a5030e072c0eb8af715a606a415e8005031a0a8438884a71d16050c57e41a9829a061c0eb80fb0235061e0a6927b057a017435540fb84d205340038adf01f649ec46182bd000a166c0df843315ee204c56940fb84d2053438481cb03ae073c0ea8af718ea128c07d82c7057a00142cd82a115a503ee0a681d50e12073c63a85910e8209a40eb8af70396001c56f85b9052e1ae407d82c1083a039c3a9913515fa26dc569915f15e20ec42cf414d8352053400fc2bd058e49ec77481870b66432c00f84ec829b28c44e78005031a1c4c371801315ee4d6c57e854f0faa2b4c2b3895282570af45398247172101ae0a68f6480d301ac03480ec813345a429840078132001c0ee81d90b720ed443c8eaa813311e41da809907d21c241904099800e0ed40ee91dd20460d1a003c29b0aae001c04c8eab05de16e41da83e108360c8c1b083b502560c4204cc2ef0b720ed4085809900a23cec01890b9052a3c5c168409982a20bbc14a810b0b720ed415a8f170a5e0b4c16884751832026485c913505f1077683d91250ab2075c177837a83b3439c1da9123097212ec38482f8825700b400980f11e5d011644a8045025507261e082b70d7104de252850b072904a609481371766080c6534137841204da095cbeb025634ba049c013012618340e4409383b2024c0e48339050507667a281c88127166c04941c9802210b405f40ef805603bc452416188f227ba033c0db02c2019a0dcc12b02422f92091cd9d17f6048c69440a7858e10f405341538aaa155c64a4151a1d60ef20a6c2db0a9619ac9c192aa82334a240a640e18a921b8c236833d037100ee43982dd117d0046008801300f100460ec801111aa1d5c01d88d702320384469814d0aca087a070c01111aa153c07082dd0faa21aa070c04d0a16129408c86ab08ca038418785491191046617b804d01c2004446a889902a20b6c2a588d3094a142c740830e81c3072c01d88d705ee12fc00888d5009a054c93d8182807712fc00888d501c200ec0e5804d02a6247c54040e18a2a013201dcf59009a00ec44c87111d161c4c371859b00222354813814305c20384263403b85b600ea062c1d724f500460e480c50022155c2ae88d31cae3e9a008c0c50ab607243ab811900f215540084119801e0724062855d11a63e9c2108899009a073428e837d03b900462bb855d001e234c14891c30b5e12ac00840c582321aac2328013001e22dc2ab80790a3a417c3ea886b018a0b743004119801e01340098153113201e42a1851d116e0b6c0ee81191192233c06284690c01077602688b70502165c43586071191076600788b68393072428e88d700661d5c0268f590e26421c3718079223a4d6c19a8899077a1e0a0e4c86b0a3a235c0198595001e22dc16e8f590e264df446440d7827e035a0c7c18f1fba0bd20c0c44108f2013477d818108e203b400783c51d86243420c891700e60eec21586c8830306044f68441009a03b400783c51d8610641b183bb08c6279a0c0c4410dea16bc2e683c507761064761404d809a06041e98013111a22142a488930b3606044488033094e0cc485081cb206e17a2026c1810026223423d880b1122129c0c4858f0b5e16c42c5888f111215743ca804c835f110482841898272172a0c0c181033606040c4861b0392004c4468893022e001431a854b0a8621f402c88908303062444381c90026223444781811126141c0c888848303223c0c4801301da003c0d785b3058e3bec21f8180835f004c44685090312221c19d861b0392)) (q (ReplayFast.packedGroup 6 0xdc00285490e223a2c38a80990082165441392a505b60b743df809301d5026607d80991046051c38986ad025602a44184147806e010417b818d013504ae35680fb0132208c2a480890106203c19c830903321e1a04cc0fb006e010417b8099013503ee07d801310a103ee01b804105ee026c07d86fb0e2a063207dc03700820bdc04d80fb02ae16dc2ca80850112021c095881f031a151438985270da2128c2c38e9710822da44158ec908da1e0436f82db048e1f12095c03700820bdc04d85b7006602240418087095648cc79b812b24e2384c66c8241204904ae919803700820bdc04d808105b2489a07dc089010e14a2070c157109a1e9a069c0370b36063401b85c1109a00cc241815681a3063401b4041801e0102054c08901061524842404180261f9c020877708f600dc405809b0fda02660c6901f211901ae0b180368083052401b80bd0fbe072c00987e7022e1524002859b1eb23a7c0208711094e1ecc74581430fd9010601b8149017a072c3ef8595010e040201bc04101a2003c01b87e108821e3c03587b30132004c0698fa70fce055c054927d17dd034e068800f00d61ecc2a687de806f0344007809900d61ecc16f808501061d44074846f02ba18e431e86bb006e01040448ee3202e1f9486b84190fc50346068806b01320b74020808501061d2c0d380d30f624624343863b02b60554235846f01ce1f0c81887be81a7026403580d10e96069c16e8041010a020c16386970fd2432c3df84210f8211bc07483af07a23b9c0ad40d18132034c06881a70e910346069809905ba0104042808301a2056c0aa846b08de039c3d190310f350346320868d01a603443c691890131034e04c82dd010a020c043828101a6038411b85d502b619043468f6481a7034c04c81a7039a004c3b340d38502026416e8083010e08cc07081a701a50386336868b1ec9034e04c828105ba020c04382330cda1a2c06880b70e9d026600780370eee01ac3b98083010e1dc414080d10eea0b8c04c85d502d103469448040813300dc007877700d61dcc04c877b0b321dc414082db0106021c05b91db0d0e151c2a5866b0f0e1e0411981cb17a1026600780370eee1dc4035877305020104041808708f2110477d877505c640cc0b4406b802603847c9806b1082003c7c987e505ba1aac23c881b01a6209a035c0fb01c20214044808300d604ac04c82dd01a21aac23c882b0762112c0d3876681a30b7423580850106034c04b864302b61aac0d384790ebd026600780850112020c3f380990a92405c19e80d10da904ae042846b257e4a52035c06b08d6021404182dd02561b64321815b034e1d6a095c0850112405c3558479102d03ee0708f93010a022404380fb0dfe1b5c0a38013025611ac80b845301320b746288dfd0a8a207a04cc041001e1f8404c87e282573e4c0078089010e1f9442082dd1bfa11c440d40fb80823e4c07d8147002604aa0a3c0850112211c235901708a6113c418883b08fe001c2e9412b810a0224043908d0a5221040ab90170b5e3b5c41540fb8082022404386d7002603ec294819b02ad03ee7c9800f0fda211c42882dd08d6165c39585491045038601b812b0daa1bf40708787211a004c3c040e182561b5437e86d701c203ea095c0411f2600dc3bf80850112405c229877b0efa026623c809881f700dc3ba8553001e1ddc7c9873b208e08842ad853881d70214044901708a61dec003877c81c33e4c0208037018a0b1c3c0812d211a1e1a069c0890106152419e81d101a31ac418440978b2e22e2035c00f0fbd010601b87890026214c020884b08e601ac42f80d10d561f32035c54f00d6010600787ef006e1e2416e8085010611ac02086d90c86056c0d3876e808300dc3c4846b001e02140449017089e1144419847f076620fc04b8c33036d00de01b8089010a034c3348ee301c2212c020803701c2212c06986691dc6022404290171dda20ca070c03701a619a437b801310a6423424a885e81a700dc2c587cd001e1fbc041801310a644243d7404188a620fa01bc47b0d56003c0708037087e0eec14b40378faa15041e280eb028e00dc0208fa7042a028400e8360806f1f540708541078a03ac009814708f605240418087000201fc0a68037011603ec7d382150256055c1a787970f4e1eb428480d2828f051c1a14037814a00240448083029a14b46678cd7006e2efa0a6c0a50012020c0438bb7197a00dc65c40e181c203d4138414789a2051669b83bb0529038607a80e70faa150423d807f01c20594075814502563f6c07d4145809a1e2c3cb879b0f1e0b6c23684310e9904ae405812b028a01bc3a882810e9505160418147178504ae0448083010e450465d8bbf0d4607fc65840fb8112020c0438cbf19862ee465b836b0a5a450466040eb8106021c3ed87b701da1fec3f982db050235840e840e180fe1f540428083010e03846458c7f19222ebc29686a32282022c6448c93191a0dac0ff80ec81c303cc05040d1a11a1c0433785430f5e02a6041808705be0a92035d05f10950096012802d0e3609aa00fc01f0152004c03540a9800a1c242c580bd0396073c0ea80a90b36170406887130dc645ec070815116b50386002858b017a072c054859b0b821c4c371917b0e223a2c06881bf0542128c90d812b02862e2a068c0050b16) (ReplayFast.packedGroup 6 0xf6c24d87091b61009600b85b7003a06740148709052a01144028025211d00a600b801d00460ad46ea8329033a20540188342802f00a400983e70046004c3b0877907c6036400b8fb50b720112014c02300920a6c14b82b903a6133c0f28f3b00510126011829705723cec4f28023052e0ad415c9289003a012400383b5259e0a6a024cf3b2426012481b847d02e20d1a024c00f009211e499f872e8093484c0238f3b001e0f743558815017a4ccc88382bd0222347c06a91c300a9011679d82f9079d008e01185b700a6011481b81e11ea90116384808f00a2008c02992330ef203c41ed83108047014c0118ef10046014c024829b058e110c2dc8d5a8047014c02482c7008e0074011870905660abc0369229014a17c4054816319ca13340058eb500ba0112054c0470a22491c02683cf0511029620b8c7b1a86125c02880a880db02948b1806c814b1c2414d805101e2374419491ea80db2da42c983270535008e00e805300920b1c14f808f014a0b0c18f858d015e00240238be7016217c4384929b00460c9467285111c12491c7288e6d18ba35746eb8e7504c6013403681851aa20e8478a40b1a06e1c24808804711ee144405e800b008a3ad47ec855718060332057c02f19ca47aa052c7f90091023e14d805380920b1c14980530b1e16e4009808f0402110a047c8190685014e93584cf0b2649ac02984d120d9014e267805303a61c2467f8592809301248d68709052a1dac0f585b7008e007405c808f1f2a06b42f8844309e6390a047c0df004901266b38f3f057500c63848e7a803b0074024803106461db4014808f1db6404a047c32309660d82018c3230eda00c40248029113647c406380e301b604f42c9829b099e3252024c01b0e120c8c1b08ebb23ea0ed46fd834880630c8c3b6803105e644f40a0821d005100c601882d707f20b42018c7090436030a014c709098600c200ec049005e00b4014832d003a0c441978c7506c5017600985108093003c75d83611ace01740478049017603040f692c3081a104408591f51fe600c413e8ea50e3e1aac00a81e0811f101c20284f1258501266e580a51d760d846b3805d00921db408692c309e2486c9618219244101262ab808f0186043496181eb09e20efc0ea804904a10176384800f00ba022e148808b23c901762ba8d67014a0d8403f8ebb058e001c05791231db61014205840d054600c496192bb03aa03f47ed8eb500ba14cc0058123027606e472e40af86c23aec27892c3021a3562056c3bf0956076a054cc03024e0132052c0a506c23aec38481c903d613c40188daf037902963b683611d761c240e491ad081a140a04cc9e9067a27d2046c2cb0dea01ea044cb991a5a0c52043d2ed010a004c1fd808706fa2ddc5ac8a75172a1cfc35e86b10735021e00592ed010a004c1fd8c79084217c40438093011a0222049d0dd0c661a6c28f408d811a2c6c5878ac9166e36cc522408d886213e45a18b7d15c646e4359839a81132ddc2188078810f225c2188a1702f5021600989f2810704d487440818842035a025c5991f7d010616d8136806f0b7c09b400b801e01044538013120a239401b88ef08da0134463800b05b6025a020c03711de23940098905067a1524236804d0022003c28b88c70082072c76082dd0b1621ea020c00f118e155c009890511ca00dc477846d05360a5414787d520be2a0443d91b7011a242416e91f8806f00dc0098904806f012c43d84bf1346229c020803680d709dc305404ba10e38844824041809a239423882df0a9e2f1c0258137057900de482804d114e07344728597008221ec3a180368083229c020804d11ca15242cb800f118e002c2ed882f0f79010616d8037801e231a005c1cd0a960b6c140868f0cde215c17f4009806e01ac389818d01021e34040806b0e6a1c4c04c803700820bdc2de85a10b820b8c8238d170ab6002426e84e101064c0473f82cd000500260358713008200dc74186870cf6026428e80a50016002405880ad015e158c38186851e6a194433b81e3054e0fc40818121050e0c0a041c03700d61c4c8b787a6810301ac38980d280d7020404c804105ee01ac13d808280d701ac0684083806e02040df804105ee01ac04c81a3022e0382040c06b006e010417b85bd0102072c0424081810201ac3358037010e02a4075808302c5021e01b87bf209610bc3db4085831a4a9a035c06b01030a3404c406b80d6024c40b406b812601ac0438089010a1b4480b881b013202040e781d502a1021e04480850da2405c04c8037017a422c40d406b81d601ac3dd8083839619ac0208083010e0b6c11982810f2d03ae40f866b0082020c3dd91090f2d024e3888e8b006e01042ca809301d611b407d812b02c61f1416d8c10825719ac0e580a900261f1207dc089010a1b44075901701f6026401b8163017a422c42040fb8112021436880eb202e026401b8081037e075495f88410376156c6388221084903ae33580371056058c0e580a9037e1efa054c0410106021c16d938681271c4474586ad0cd6010401b8083010e15240548093022e1f4c823855b01d61efc16d8239039a1e6a075c1e70131024e01b80050d5a02a42a4871d0d1e1b4404c80410102024c075863508e21dec1e1813f1d2a0b5c112802281d7026402082db05ba1efc845877a8127))) (q (q (ReplayFast.packedGroup 6 0xf427786de80a3000c3ea4049806e003c01fc019030500de009801101da00f403c80370082006450c82e30b2e000c2f98a37038e1f544924037801e004c03c8a25007a000c07680370faa251a01ec4650bbe000e01380130a9e01e401f928901da00f40248003151e2c340bb8b0a809303b40139289007e004c03c8597001e150401e8049158a4b8c54b4049807a03b40139289002601e40078051008229fa01ec0ed004e4a2401f85570a9e150450c8a41148600f4035400381da01242ab85dd004e004c236847100a601540ef8051000628e429883ba80a303b400980790a9e003c0a78051158d015601f8027162e08f44b14053804e4a24548823d127101460768027251200fc0098079001e29fc0bb8ac48093009c00792890af500fe013801300f2155c2a7800f1f4e10841be92890af616bc7d385570a9e17749448399258e0e3c2808591096e42dc44d815308ba1004055403d8bba142c8408078804f0064013824d0026009c2a780190079009e00c8a9b0026003c56482e301da0124013855700f2165c4d187d503062c6c587803f07f6259c59b808505ba19d475382071d190126013801300f2129c2528b3700b20af2013ca9b002601e42cb8a450a96003c56482e3004e2cac0768b0f08d20962013c02712ce3e4c52280ed00322a6c0078ac9016e1a1c3358281161e4af434f40279f26291407680191536003c56480b70d0e421c03c802700ca1aba01fc7c90d5d00f601f8078804b00f40248b850ab220e40eb81bf057a014401283bb0e3501465b2859911ea003c5748049170a00f40df82bd018a2ac417181d716921cb45e889850fb22e2a024c03d001e01242a18b8b003e060a024c01f009200f42ab80510faa2612028c03d0aae2ac40078ae920be2dfc823855b0b2e0b742358f4923b5012639a803d001e2ba42c589a3130a3b245b2403d807a29940098b85001e2ba49448a01156202dc34380490a2e02fa024ca65001e2ba41408013170a073416d816d169100f615e8013170a299401e8d990ed100f6500800f15d202dc00f8ab0807300e445d801315ba00f456f89c70a1601142ab8d3715b23e4c08d8adb15064d7c24081df01fe382c6708d3a808b004c0228ae314522b7401e8adf138e142c0e68bef0dc21bac376865d157e006454181df09d616ac107820d15b20d3c1b7827f0af610fc1a187d6808b2b74514854b007a2b7c74289c6807f1f5408b403d833600e6571801315ba00c600c824d07a6045a014c555095648cc0e98fe3029602b2012c33f01b9001e1da90e70d06001c4fd80ef1bcd008e0e681cb0022286414d800f14fe168c28582d105a6409c1098a990aba4a0437d87010de21a3c27481f9060a1aac0b389388013002494c4021801244e200ec0090c29006601181cb002e003c944801d0032075c03c8f930042268c4af80251592259c58783fb05ba31aa012c019004600844d18f93002e075c03c801d002200940148b070e1e2c0a014c01700220074011801903ae01e401089a3001e00947c9895f03961ff42a48abf05ba08d2012c95b0ffa2562010c0191f26005c01181d700f207540e7801d2512072c007800500422b244b38b3716560b742a184a708d6250c4d183fa8043144438485ed0a69006600e92890046072c00b801101da003c8d080191592259c06581a72352008200cc019002e003c00e8c270046072c00980790be63a0411a401980260062010cac912ce2c3c52288ad0e85006600e92890046005c03c8597186a003c61381cb01da006411a87988033200c00b881d12be184479285b700310076011858b002a422400b80ed00464a24843801d0c421f542a7858b100600542f9847b00f2072c008800f004a3d440148e61143a15c400f80211b2e00f41684029802a33d414982d119d20ac4210805e804b421c03c858b004900768438023001e162c7c880f3003a0a5a011c0230b16008c014927b002e003c00989a300f2144405e8ac9057a259c5878b1b05ba0642014c0230b16008c7c98fe30b6e0a6c7a3927b002e03b425a89a31e5e02f410c8393112e0fec6238e5b04123732011c00f002e03b414d8f470046022c60140259c42021a011c295001e00763fc801d03da0a4200ed22121e21fe200bc01d002e008c163802900fe009414984931cae127c24c857500620174009856f0aae043c630803f02fa393c1d5803900920e940228eab01ea315c05e80b2809300247118dcf1cb222bc700404580ae0e941b583d901ea02747138dd31c0e335412b80c8807f300c01f8039855e178c3ce40318052008c72b801d0ade155c2a7922109fd00960148e57003a005c0128023058e00a401884930ade00e2012c013008a00a414d849f09320124028801b0382070c012921b1ffa28ca028c29b0092200c014801700460b1c24c849f008a00c40ed8173101623c452a8a268093047401440458052008c16380170062359c1d340318b1e16e4018403989fe13ec15a859104be00c622b8442805301fc00b801d0429009612480a08047004c00b829d003a01c414b802301ea00943b58442804b0a5414b804f002e007414e80710b1616e40b54023852a0a5c00b801d053a01c424c8e57009e004c2b786ab1c1a3e4401c8eab09ea007a00bc023003a005c2db802500520ad48a34029895616dc91382971e76) (ReplayFast.packedGroup 6 0x2bac01890ff1f4e008421080a7117a008c01c4031804a062c3054015802a0072008cacd00262b9c00e8011023243fc7d38aeb014e272401c81cd0ce900460098ae7004a1294008801315ce2b342a4802713822722013c01d159a11c42368469129a00e40d7800480471a8439f894d22a2001200ec00915d9005694481828023062c4e440098032004c018801d001e026c2de8429001200444a08015034e22ca004c00f0b7a17d4004401d801e16f40048a890bea004200ac0111eb21c74347859b12822a2416e89bd013640ec7b292bf14410026007809b002a00244594015801e000c6e285bd20961c6432d82cd0136005454489bd085201bc00e8a21257e3e642c58940803b0a049438210802b003c04d800987a60042002c013001e00245778003000a22fc00a8039086233a200ac023002a05d400240098012066c00a4009802600142c58009172228140118ab303be0bdc535927300ee02dc13286890d1e202c33e8465055200742bf85da801300142c58005001200542cb80231376287c16d854b039a495c11e819480474a2400a4009804600540048465004e202c4d48a6f0066066c53640338a1603e2013c009004e053c00a819b002a001411e88da804f002400a8d69030227d2004c2e30b2e002401988a104b20132004c01505c6169c2cb8005004e0b6c2a5803700763cf48ed870d0e621e7c0d081ab034a11fc12d86bb075611ec250800913d2000c2208ed513e9009e0028015053e26a423d8d37004e045401e80418a2e000a01ec0150272352201dc5970b0900ce2a488dc804f287c45080ff14c1005600a800f0032026c1e9800480430ce40014015801e008c0108b95141629c45a98af5002a0b4417091270d0e1b8c9738002802b00140138b71206e008c00a402780422e54505802314e207345a985490b2e11b40078af5259a495a011c58b000900868438004803f01d495340178006003c00b92a6800b00140018019001e007c4c78a0b15ea0a3c005806f034e0a745fb8061052d007e0c9800f0032000c0098027003e26245598aef11f62dac0d3806f086203a4099919b2311007e010801f032623a4013802305aa000c00788bf08aa23f400c88b105c600dc0c188a08043064c013800f0032000c009806f0042253c01c8a87067610c407486a10d8218b409780ff15ca0d0c21f807f189100860018193004e01bc00c8021127e24f455481a7067610c432a40218326009c01180030042069c4bc8431106a007c262854912d9008617180030326009c011801f06021a1c0108979086218dc4b64021803e0b8c180868f0326000c01984310042025c59d4033803e0b8c18086890c52000c0c9802700de04cc09880e901fe34dc5b04027801e00640018013123228144e589f5098226ec02681a7067610c407492592311008e00780190006004c00f851713122acc57788fb16d60b8c0d3843101d201bc8d58300804320d459d847112f100160028019022d00160098005172600cc7ac87130b2a262400f937d16990016009801f13122814010801115de2acc002818d0e3a23ec3478305034e0a043d492bf14d500862a78a05003e09e42ef848308ca2e442878635003a08840fa401f803e004c01e82dd001e2bba00fc01f004e00f416e800f15e9007e01e82dd0026045c0108295025a136c00f8af28043045c0c687111d16001401e82dd05be175c1628a2d0076008c0108af2807b009c0098989131e045c01e8279129d00f616d892d004e263c0098989022e06343888e8b123214542eb8023131a008443940238b3608840a191ff0045009e0cd8027001e262c16e8af0804f003c01e80130bb2175c013894f13120104285892d251224fc03581831319009e007803d0026175c16e802715de142c9448a8700d6060c579403d93960b7448c402785be0b7451685bd0dea009c16f82dd14e226a451682c9011a077c50f402794da0b7c4c5401f831a1c4c371851d0066072c8bd801f13120b7413c8aee803f175c0c687111d161c4c37c851d037e074c7688a55244e007a010c51d0b3600cc2e087130dc645ec0e590a1017a40dc04c91bb0042162c52b4021886633a200ec8ab050a152c5254011853e026c2a780bd0396007408b8ad112a216540108a2f0202084c0084021844201d4125401d853e026c00e85bd0a220a7c241401d804e0b8c14f8117013616842e08e911c7a1c4438e855b0cf21a3c00e82ff1dee0b7497e8990803b007448d8281125e01644c8401d84b60eac171851d231205f406785630d0a1b7400e802100b60a9a013c2e3053e026c01e827f0a9e009c8fe8e90807b0a7c17181170136168401385c10e3a1a3c17f81831ded009e26e86648047155c16b829b049e059404f40118026417c3ea8a328007014c01390ff004e000c02985df08f2432c05f801100a200640078023158a258c54b803d162d014e09c8026809307343a1403d834e435c8989188806f165c2a582588047003c0288019006e1bbc009807901da142c01e860b004624e416e8a7e807b00dc343801900a2012454c8965158e46240d380108047004c03c80370e6a03b428586ef003200f42ae911f0c16429c1708022806f1be400c8051009200dc001801300f2129402985d701da142c02a855d0a464bc4109826c80ab259416e8ac680a7004c03c85970092)) (q (ReplayFast.packedGroup 6 0xc02080570042268c02885971dde367c03c40038a7e0064755800f059a000a00dc02b1d9e0704663933c802f014416f807880171f542aa800587a60012004c33d00f900162c58009000a11ec38482d305ae47c4139801b014235340b740098002162c1be84210016152c2cb805b001201f416d8057039a495c23383c5012900262c5800106fa108402d8017000e11a4000858b06fa002c004838108d2129c23d806f1dda012c02281cd07620cf4013806501061322037c38108d2152c2cb82db23721c346fe86b30dca01bc1178021073901be25384c700e23462004c0010b2e002c2c580110012014a02dc633012606cc7f84017800e0e042348001094e42ac36a86fd02fe084c072400b8b1602342c58013000233a400b805500de002a00bc017000a04d4009800108f6202c003805b0b163bb40308019257a009a00bc47b1016162c766801680b706cc0da858b00b60222004c1cd001101ae00f82d2808f363c2078d44804701ac01140038a42002c0238c3b010e390c00182ed1c7e125c80980190ba5021e0238c3b04ce14841f0800b024a3442040c37f0d2a02b2001c36f000501ce1b8800280e30dcc001406f8856000a036c4450725001609f800480d711d4002406788e60012032c46d0b3d00d62348936805b1b0c005400d806a0034238808b0152119400c800b011e01cc07f800f00fa0b340d382e31a82063c692400d80f202a404e89a300e2004c01a8043076e434c016800d001e1254063800b06220b3402c8113007e4a9c14080ff0eb209b469e4035805a16d404e8eab076a1a0c21d90e7015207a486984b31aa61d12016c09d08ca02a4869803508761a0c75584890bd600b41ad85d2806b004c056800108ca00d42ae880b000d00d600180ad0b4616242ea8035011a022c2b6805d839a015a01ac003015a168c2388a3d0122188a018c01f204d009e1d8853a803f009c00f855720be0014009800113461aac00782f3016a084c1108007014a3a942ad92810dfe1bf4359873902be01f4823808e803f009c179800f003d009e2ab87d5051635fa003c0071346009a003c00700de01740438471001e01b416d80130002025c33789310061001e01a8005004e421c0008597013e003c036805d05b6021c23487231dc63bb40038064806b009c843800101020df2013c035004e026201ac03500ba009e013803d9f26001201ac06b001e00d4036806f1d921a1c007806d00620a04182800a806b00d402e8027000a01ac2cc800f00da00f482d82e104b200c201ec06b08da021a01ac027000a003c033803c804f009c04c800f00da009c02e82db00d6119c2cc803124ae07340098000804f021403584670b32003c036858b00de028c2ed8643004e0b847ba81a70015009e037800f00da0b4c09a800b006a0562003c481000e4252004c009004d00060048000810b0024042400b8012002a01ac009006902460048090815b002415e40ab80121892054c0091389029e0048312814b00241fd40a380120ee204fc00914b902760048bce8137002458840998012481204ac0091685023e0048aa4811b0024529408b80122d2a043c00916bd01f60048ad680f300244904077801225d2038c009126901be004899a80db0024580406b80122df2033c00910c101960048b8e80c7002454640618012297a02fc009146901760048a7c80b700243e740598012255a02bc00913e101560048a6880a700245014051801226c2025c00913a5010e0048986807f00244a2403b801227f201bc009130100c60048a14805f0edc002402d805e00b41aa402388ba001200ec54916ad001e1708fa1089900060118001132a11ec355800714ee00044ca8a11003a0a6c0e58037004e00c4392915900322ae201bc01d000a11a45ac400794ee0b6c0008995003a001407380f500162ddc23383b11622194c21380071711009e16d8b1124ad00060a48001004e0bdc01f8084804f052401389a30001009e00581a7003a001423582dd029231e47ba8027000300dc519899514ee002c5ac80a3012a00ec14d800104d60704074882d051a2dda01dca77132a2d6404a80a3006e28cc508803b0fba383449982930096010c1c681290d2a431a025ce0d0526028c5198e6705a6018c03e8128807729dc4ca8b59012a028c01b8a33142203dc3ac847910163d1c3518128806f0074011c00f15f5007601d8995003a00dc17b803b132a284401186871d922ddc00689a314ee0a0400c92a7059a1d646e4826d1fba360a011ca111eca008a01dc00f10aa00ec01ed05b05e21b1201dcb59001e2bec508847714ee2c4416d8281027e422482d823105c240dc17f8b770d1e012a01bc4730d562c42003c6b7000a00c423d88550d56202c53b8b59173e29d4234803b15f600dc16d8135237207cc87186d7057a0ec42278b7708fe001c2e9403b88f6202c35586b7012610ec04340378faa155c00c901b0362445a018ceed18f1009e222846b05c2409c16982d1173e29d4042813504263142011cf9314ed00760d38904802b003c14b80672481004600e819b002200749448a851392005457580130bae00940c5806a802b0054515802315d6272400e80132512066c5738a8502ee0092011c01107a63d32008c0111456155c0098ae7159a15240138597003a4a244e48a850e521c3437986bb002a) (q (ReplayFast.packedGroup 4 0x4c0008c790022005c03e805f00b20cf40e68137020a02040104017800e002c053800d002631e439486e70e561afc00480010022009c046801d0396005c02a83af24a2067a00ec0410039004604a80610072012401b4009801601e401d80070096014416d8017005a014a003c0070026026a003c00f000700f400c806b026a00c400380290006007c16882130002150c2c5800d006a015c4d180a50055000e00f82d1042601ac09a8029000200c400384a70b160034055803f00060b74171803300ee4a5405689a30d560e0400892c7001205840368e488007003403e817f0dfe1b5c949922b0022000c01c403f807e0b74031402b808223e2008c01105ba010a004c02b05ba002401c402b806e0cf403b40298032327200bc00b002d009e0e69256802f1c2401580170052359400c800f062d005e056802b001a000c009809b1016000463c8067094a005c073800f0536029c0e58511061d005e00680170e521cac37386bf004e00ec09b8060804f129401383b10a16067c02b4017894a005c28580450762041c04682df00ed011601b82df00c100ae0018013010a001c00084a718f2003400780a5014e3a3439480410d62014403c819700ad006e766801b11364cf2013c1f7098e017404640038876000a010c109000d000e29f80130002) (ReplayFast.packedGroup 3 0x2000c0078019000a0eec14a8297009e17442908e57082608fc73382d72036090c640889a800b34dc0004003800234dc0008005009a01fc00c800f10ba08f40a480030776005408f819b00f6001c5f08c3709c6009407f89be800f01cc0348046800b000400385b107760a5c7a380010032001c2d883bb000a003c2bd807519e9001e0c48000800b05140004003800204e400090cb00023fa42d783628003004c0008479001e000c0028019254e177c40592d9100609ac00d802f07ca45b4249802f004500060078003000e0024005800d014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30170 : (runProg 6 (evenMask 217) (s30170,get4 s30170 0) p30170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h84 h90 h93 h94 h104 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4482 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z977,(R Z5160 u84 84),Z977,Z977⟩,⟨Z2220,(R Z6791 u116 116),Z2220,Z2220⟩,⟨Z3359,(R Z7610 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z194,(R (R Z4755 u76 76) u84 84),Z194,Z194⟩,⟨Z1193,(R Z5432 u102 102),Z1193,Z1193⟩,⟨(R u63 Z2413 63),(R Z6899 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3610⟩,⟨⟨Z514,(R Z4889 u76 76),Z514,Z514⟩,⟨(R (R Z1629 u28 28) u64 64),Z5648,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2663 u116 116),(R Z7080 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3809⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,Z5792,Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z7432 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4535 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1058 93),Z5216,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2242,(R Z6816 u116 116),Z2242,Z2242⟩,⟨Z3425,Z7708,Z3425,Z3425⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4776 u76 76),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1355,(R Z5458 u102 102),Z1355,Z1355⟩,⟨(R (R u112 Z2503 112) u128 128),Z6940,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3654⟩,⟨⟨Z553,(R Z4919 u84 84),Z553,Z553⟩,⟨(R u1 Z1675 1),(R Z5675 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2740 u61 61),Z7189,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3868⟩,⟨⟨Z758,(R (R Z5061 u84 84) u100 100),Z758,Z758⟩,⟨(R u7 Z1990 7),Z5864,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R Z7466 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4627,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R Z5253 u100 100),Z1108,Z1108⟩,⟨(R u112 Z2280 112),Z6852,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3456,(R Z7753 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z330 71),(R Z4832 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1391 u89 89),(R Z5589 u100 100),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2572,Z6985,Z2572,Z2572⟩,Z3715⟩,⟨⟨(R u93 Z637 93),Z4960,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1758,(R Z5713 u102 102),Z1758,Z1758⟩,⟨Z2772,(R Z7248 u28 28),Z2772,Z2772⟩,Z3939⟩,⟨⟨(R u65 Z843 65),(R Z5098 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2125 121),Z6727,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7515,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4219⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),Z5277,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2345 u125 125),(R Z6881 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,Z7814,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4854 u76 76) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z5613,Z1553,Z1553⟩,⟨Z2620,Z7042,Z2620,Z2620⟩,Z3775⟩,⟨⟨Z679,(R Z4996 u100 100),Z679,Z679⟩,⟨(R (R Z1814 u100 100) u103 103),Z5753,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z2840 63),Z7293,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4014 u76 76)⟩,⟨⟨Z938,(R (R Z5134 u84 84) u100 100),Z938,Z938⟩,⟨Z2177,(R Z6754 u28 28),Z2177,Z2177⟩,⟨(R u63 Z3230 63),Z7581,(R u63 Z3230 63),(R u63 Z3230 63)⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4494 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,(R Z5168 u84 84),Z986,Z986⟩,⟨Z2225,Z6798,Z2225,Z2225⟩,⟨Z3376,(R Z7628 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4759 u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u56 56),Z5437,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u112 Z2428 112),Z6919,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3616⟩,⟨⟨Z519,(R Z4899 u76 76),Z519,Z519⟩,⟨Z1638,(R (R Z5657 u100 100) u102 102),Z1638,Z1638⟩,⟨Z2669,(R Z7105 u116 116),Z2669,Z2669⟩,Z3825⟩,⟨⟨(R u7 Z725 7),Z5030,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,Z5805,Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R Z7442 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4566,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z5237,Z1076,Z1076⟩,⟨Z2250,Z6832,Z2250,Z2250⟩,⟨Z3434,(R Z7728 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z305 7),(R Z4800 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),Z5465,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2518 57),Z6955,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨Z561,Z4927,Z561,Z561⟩,⟨(R u65 Z1695 65),(R Z5683 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2745 u61 61),Z7194,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3876⟩,⟨⟨Z772,(R Z5065 u84 84),Z772,Z772⟩,⟨(R u7 Z1996 7),Z6057,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R Z7477 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R Z5259 u102 102),Z1121,Z1121⟩,⟨Z2310,Z6859,Z2310,Z2310⟩,⟨Z3471,Z7770,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,(R Z5596 u100 100),Z1427,Z1427⟩,⟨Z2585,(R (R Z6999 u28 28) u116 116),Z2585,Z2585⟩,Z3722⟩,⟨⟨Z652,(R Z4980 u102 102),Z652,Z652⟩,⟨(R Z1762 u100 100),(R Z5720 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2789 62),(R (R Z7255 u28 28) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5118 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2136,Z6733,Z2136,Z2136⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7529 u28 28) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,Z4235⟩⟩,⟨⟨⟨Z155,(R Z4738 u76 76),Z155,Z155⟩,⟨(R u71 Z1158 71),Z5283,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2356 62),Z6886,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3527,(R Z7821 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z453,(R Z4860 u76 76),Z453,Z453⟩,⟨(R u93 Z1580 93),Z5620,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2635,Z7054,Z2635,Z2635⟩,Z3782⟩,⟨⟨Z689,(R Z5002 u102 102),Z689,Z689⟩,⟨Z1821,Z5759,Z1821,Z1821⟩,⟨(R u120 Z2858 120),Z7303,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4030 u76 76)⟩,⟨⟨Z943,(R (R Z5140 u84 84) u102 102),Z943,Z943⟩,⟨(R Z2187 u122 122),Z6760,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7588 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4500 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z996 u28 28),(R Z5181 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2233,(R Z6804 u116 116),Z2233,Z2233⟩,⟨Z3386,(R Z7644 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4764 u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5444 u100 100),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6924,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3620⟩,⟨⟨(R Z541 u76 76),(R (R Z4909 u84 84) u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5663 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2676,(R (R Z7135 u28 28) u116 116),Z2676,Z2676⟩,Z3858⟩,⟨⟨(R u71 Z740 71),Z5042,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1921 u102 102) u103 103),Z5823,(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R u121 Z2961 121),(R Z7449 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z5242,Z1088,Z1088⟩,⟨Z2257,Z6838,Z2257,Z2257⟩,⟨Z3443,(R (R Z7739 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z310 7),(R Z4805 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1373,Z5476,Z1373,Z1373⟩,⟨(R u121 Z2542 121),Z6965,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩,⟨⟨(R Z571 u28 28),Z4932,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1703 65),(R Z5696 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2758,Z7202,Z2758,Z2758⟩,Z3880⟩,⟨⟨(R u112 Z788 112),(R Z5071 u84 84),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u57 Z2089 57),Z6716,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R Z7491 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4679,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u94 94),(R Z5264 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2320 u61 61),Z6863,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3501,(R Z7792 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z387,(R (R Z4843 u76 76) u100 100),Z387,Z387⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5602 u102 102),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2605,(R Z7014 u116 116),Z2605,Z2605⟩,Z3735⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨Z1773,(R Z5728 u102 102),Z1773,Z1773⟩,⟨(R u126 Z2803 126),Z7269,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z3999 u76 76)⟩,⟨⟨Z897,(R Z5123 u84 84),Z897,Z897⟩,⟨Z2159,Z6740,Z2159,Z2159⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7549,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨Z162,(R Z4742 u76 76),Z162,Z162⟩,⟨(R u71 Z1167 71),Z5290,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2368 62),Z6890,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3545,Z7831,Z3545,Z3545⟩⟩,⟨⟨(R u90 Z476 90),(R Z4868 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u93 Z1590 93),Z5627,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2655,Z7064,Z2655,Z2655⟩,Z3787⟩,⟨⟨(R Z703 u94 94),(R Z5007 u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1828,Z5766,Z1828,Z1828⟩,⟨(R u120 Z2908 120),Z7404,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4051 u84 84)⟩,⟨⟨(R Z966 u84 84),(R (R Z5146 u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2196,Z6779,Z2196,Z2196⟩,⟨Z3328,(R Z7593 u28 28),Z3328,Z3328⟩,(R (R Z4470 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4518 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u29 29),(R Z5210 u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2238,Z6810,Z2238,Z2238⟩,⟨Z3413,(R Z7693 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z269,(R (R Z4772 u76 76) u100 100),Z269,Z269⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5450 u100 100),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6932,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3647⟩,⟨⟨Z547,(R Z4913 u84 84),Z547,Z547⟩,⟨(R u1 Z1663 1),(R Z5668 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2686,Z7155,Z2686,Z2686⟩,Z3862⟩,⟨⟨(R u71 Z748 71),Z5049,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1942,Z5833,Z1942,Z1942⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7459 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4604,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1101,(R Z5248 u100 100),Z1101,Z1101⟩,⟨(R Z2267 u48 48),(R Z6844 u28 28),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3451,(R Z7747 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4827 u76 76) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1377,Z5497,Z1377,Z1377⟩,⟨(R u121 Z2550 121),Z6974,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708⟩,⟨⟨(R Z625 u29 29),(R Z4954 u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1724,(R Z5708 u102 102),Z1724,Z1724⟩,⟨(R Z2767 u125 125),Z7223,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3884⟩,⟨⟨Z811,(R Z5092 u84 84),Z811,Z811⟩,⟨(R u121 Z2117 121),Z6720,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R Z7499 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4702,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z5271,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2334,Z6868,Z2334,Z2334⟩,⟨Z3509,(R Z7801 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4849 u76 76) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5608,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R Z2611 u122 122),(R Z7025 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3741⟩,⟨⟨Z675,(R (R Z4991 u100 100) u102 102),Z675,Z675⟩,⟨Z1790,(R Z5741 u102 102),Z1790,Z1790⟩,⟨(R u126 Z2816 126),(R Z7276 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R u90 Z910 90),(R (R Z5129 u84 84) u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2166,(R Z6746 u116 116),Z2166,Z2166⟩,⟨(R u62 Z3193 62),Z7563,(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨Z166,(R Z4747 u76 76),Z166,Z166⟩,⟨(R u71 Z1174 71),Z5303,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6894,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3572,(R Z7851 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z488 u76 76),(R Z4874 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1608,Z5639,Z1608,Z1608⟩,⟨Z2659,Z7071,Z2659,Z2659⟩,Z3803⟩,⟨⟨(R u7 Z710 7),Z5013,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1838,Z5779,Z1838,Z1838⟩,⟨(R u57 Z2933 57),Z7416,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4074 u100 100)⟩,⟨⟨Z971,(R Z5152 u84 84),Z971,Z971⟩,⟨Z2209,Z6784,Z2209,Z2209⟩,⟨Z3352,Z7601,Z3352,Z3352⟩,(R Z4474 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4484 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R Z5163 u84 84),Z980,Z980⟩,⟨Z2222,Z6793,Z2222,Z2222⟩,⟨Z3372,Z7614,Z3372,Z3372⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1194,Z5433,Z1194,Z1194⟩,⟨(R u63 Z2415 63),Z6900,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3611⟩,⟨⟨Z515,(R Z4890 u76 76),Z515,Z515⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5653 u100 100) u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2664 u116 116),Z7096,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3821⟩,⟨⟨(R u7 Z720 7),Z5023,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,Z5794,Z1885,Z1885⟩,⟨(R u57 Z2940 57),(R Z7434 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4539 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1064 93),Z5218,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2244,Z6817,Z2244,Z2244⟩,⟨Z3427,(R Z7710 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4778 u76 76),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1358,(R Z5460 u102 102),Z1358,Z1358⟩,⟨Z2507,Z6942,Z2507,Z2507⟩,Z3656⟩,⟨⟨Z555,Z4922,Z555,Z555⟩,⟨(R u65 Z1689 65),(R Z5676 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2741 u61 61),Z7191,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3873⟩,⟨⟨Z761,(R (R Z5062 u84 84) u102 102),Z761,Z761⟩,⟨(R u7 Z1992 7),Z5969,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7470,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4628,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,(R Z5254 u100 100),Z1109,Z1109⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6854 u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3458,(R (R Z7764 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4833 u76 76),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R Z1393 u89 89),(R Z5592 u100 100),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2576,Z6986,Z2576,Z2576⟩,Z3716⟩,⟨⟨(R u93 Z641 93),Z4962,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5715 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u62 Z2777 62),(R Z7249 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3955⟩,⟨⟨(R u65 Z847 65),(R (R Z5115 u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2126 121),(R Z6729 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7518,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4223⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4733 u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z5279,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2346 u125 125),(R Z6883 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3521,(R Z7815 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4855 u76 76) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1560 63),Z5615,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2623,(R Z7043 u28 28),Z2623,Z2623⟩,Z3776⟩,⟨⟨Z682,(R Z4997 u100 100),Z682,Z682⟩,⟨(R (R Z1816 u100 100) u103 103),Z5755,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R Z2848 u56 56),Z7294,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4020 u76 76)⟩,⟨⟨Z940,(R (R Z5136 u84 84) u100 100),Z940,Z940⟩,⟨Z2180,Z6755,Z2180,Z2180⟩,⟨(R u63 Z3231 63),Z7584,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4495 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,(R Z5170 u84 84),Z989,Z989⟩,⟨Z2226,Z6799,Z2226,Z2226⟩,⟨Z3382,(R Z7630 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4760 u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1212 120),Z5439,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u112 Z2431 112),Z6920,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3617⟩,⟨⟨Z535,(R Z4904 u84 84),Z535,Z535⟩,⟨Z1640,(R (R Z5658 u100 100) u102 102),Z1640,Z1640⟩,⟨Z2670,Z7124,Z2670,Z2670⟩,Z3830⟩,⟨⟨(R u71 Z733 71),Z5031,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1914,Z5807,Z1914,Z1914⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7444 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4567,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z5238,Z1077,Z1077⟩,⟨Z2251,Z6835,Z2251,Z2251⟩,⟨Z3437,(R Z7732 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4801 u76 76) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),Z5467,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),(R Z6957 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3671⟩,⟨⟨Z564,Z4928,Z564,Z564⟩,⟨(R u65 Z1698 65),(R Z5685 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2748,Z7195,Z2748,Z2748⟩,Z3877⟩,⟨⟨Z775,(R Z5067 u84 84),Z775,Z775⟩,⟨(R u7 Z1997 7),(R Z6061 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z7484 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4643,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),(R Z5260 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2316 u61 61),Z6860,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3472,Z7772,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4839 u76 76) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1433 90),(R Z5598 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2586,Z7005,Z2586,Z2586⟩,Z3725⟩,⟨⟨Z653,Z4981,Z653,Z653⟩,⟨(R Z1763 u102 102),(R Z5723 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2790 62),Z7261,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3983 u76 76)⟩,⟨⟨Z864,(R Z5119 u84 84),Z864,Z864⟩,⟨Z2147,Z6735,Z2147,Z2147⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7535,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,Z4240⟩⟩,⟨⟨⟨Z156,(R (R Z4739 u76 76) u100 100),Z156,Z156⟩,⟨(R u71 Z1161 71),Z5286,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2358 62),Z6887,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3528,Z7827,Z3528,Z3528⟩⟩,⟨⟨Z462,(R Z4862 u76 76),Z462,Z462⟩,⟨(R u93 Z1581 93),Z5621,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2637,Z7055,Z2637,Z2637⟩,Z3783⟩,⟨⟨Z696,(R Z5003 u102 102),Z696,Z696⟩,⟨Z1822,Z5762,Z1822,Z1822⟩,⟨Z2864,(R Z7305 u116 116),Z2864,Z2864⟩,(R Z4031 u76 76)⟩,⟨⟨Z958,(R (R Z5142 u84 84) u102 102),Z958,Z958⟩,⟨(R Z2188 u122 122),(R Z6762 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3318,(R Z7589 u28 28),Z3318,Z3318⟩,Z4451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4506 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5185 u84 84),Z1023,Z1023⟩,⟨Z2235,Z6805,Z2235,Z2235⟩,⟨Z3388,(R Z7676 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z247,(R (R Z4766 u76 76) u84 84),Z247,Z247⟩,⟨(R u90 Z1328 90),(R Z5445 u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6925,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3642⟩,⟨⟨(R Z543 u76 76),(R (R Z4910 u84 84) u102 102),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5664 u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2680,Z7145,Z2680,Z2680⟩,Z3859⟩,⟨⟨(R u71 Z742 71),Z5043,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1923 u103 103),Z5824,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z7451 u28 28) u116 116),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨Z35,Z4583,Z35,Z35⟩,⟨Z1097,Z5243,Z1097,Z1097⟩,⟨Z2258,(R Z6839 u28 28),Z2258,Z2258⟩,⟨Z3445,(R Z7741 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z315 7),(R Z4807 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1374,Z5482,Z1374,Z1374⟩,⟨(R u121 Z2544 121),Z6967,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3677⟩,⟨⟨(R Z572 u28 28),Z4933,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1704 65),(R Z5698 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2761,Z7211,Z2761,Z2761⟩,Z3881⟩,⟨⟨(R u112 Z794 112),(R Z5089 u84 84),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u57 Z2095 57),Z6717,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z7494,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4687,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z5266 u102 102),Z1129,Z1129⟩,⟨(R Z2321 u61 61),Z6865,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,(R Z7794 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4844 u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5603 u102 102),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7018,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3737⟩,⟨⟨Z667,Z4986,Z667,Z667⟩,⟨Z1787,(R Z5730 u102 102),Z1787,Z1787⟩,⟨(R u126 Z2807 126),(R Z7270 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u90 Z899 90),(R Z5125 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2161,Z6741,Z2161,Z2161⟩,⟨(R u62 Z3188 62),(R Z7550 u116 116),(R u62 Z3188 62),(R u62 Z3188 62)⟩,Z4331⟩⟩,⟨⟨⟨Z163,(R Z4743 u76 76),Z163,Z163⟩,⟨(R u71 Z1169 71),Z5298,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6891 u28 28),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3547,(R Z7832 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u90 Z483 90),(R Z4870 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u93 Z1591 93),Z5628,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2656,(R Z7066 u116 116),Z2656,Z2656⟩,Z3789⟩,⟨⟨(R Z704 u94 94),(R Z5008 u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1832,Z5774,Z1832,Z1832⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7407,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4055⟩,⟨⟨(R Z967 u84 84),(R Z5148 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2198,Z6780,Z2198,Z2198⟩,⟨Z3337,(R Z7594 u28 28),Z3337,Z3337⟩,(R (R Z4471 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4523 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1051 93),(R Z5211 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2239,Z6811,Z2239,Z2239⟩,⟨Z3415,(R (R Z7695 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z270,(R (R Z4773 u76 76) u102 102),Z270,Z270⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5452 u100 100),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u112 Z2493 112),Z6933,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3649⟩,⟨⟨Z548,(R Z4915 u84 84),Z548,Z548⟩,⟨(R u1 Z1666 1),(R Z5670 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2692 u56 56),(R Z7156 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3863⟩,⟨⟨(R u71 Z749 71),Z5052,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1945 u40 40),Z5853,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7461,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4607,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,(R Z5249 u100 100),Z1102,Z1102⟩,⟨(R u112 Z2269 112),(R (R Z6846 u28 28) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3452,(R Z7750 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z325 71),(R Z4828 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1388 u89 89),Z5504,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u121 Z2551 121),Z6976,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3710⟩,⟨⟨(R u93 Z628 93),(R Z4955 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1726,(R Z5709 u102 102),Z1726,Z1726⟩,⟨(R Z2769 u125 125),(R Z7225 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3885⟩,⟨⟨(R u1 Z814 1),(R Z5094 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2119 121),Z6723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3069 u127 127),Z7500,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4703,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z5272,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2336,Z6878,Z2336,Z2336⟩,⟨Z3512,(R Z7806 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4850 u76 76) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1515 62),Z5609,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7032 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3754⟩,⟨⟨Z676,(R Z4992 u100 100),Z676,Z676⟩,⟨Z1791,(R Z5743 u102 102),Z1791,Z1791⟩,⟨Z2825,Z7277,Z2825,Z2825⟩,(R (R Z4007 u76 76) u102 102)⟩,⟨⟨(R Z913 u84 84),(R (R Z5130 u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2171,Z6749,Z2171,Z2171⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7566 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4749 u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z5305,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6895,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3574,(R Z7852 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z493,(R Z4877 u76 76),Z493,Z493⟩,⟨Z1609,Z5641,Z1609,Z1609⟩,⟨(R Z2660 u116 116),(R Z7072 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3805⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1840 u40 40),Z5781,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u57 Z2935 57),Z7419,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4083⟩,⟨⟨Z973,(R Z5153 u84 84),Z973,Z973⟩,⟨Z2212,Z6785,Z2212,Z2212⟩,⟨Z3353,(R Z7603 u116 116),Z3353,Z3353⟩,(R Z4475 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4490 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R Z5166 u84 84),Z982,Z982⟩,⟨Z2223,Z6795,Z2223,Z2223⟩,⟨Z3373,Z7615,Z3373,Z3373⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,Z5434,Z1203,Z1203⟩,⟨(R u63 Z2418 63),Z6913,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3613⟩,⟨⟨Z517,(R Z4892 u76 76),Z517,Z517⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5654 u100 100) u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2665,(R Z7097 u28 28),Z2665,Z2665⟩,Z3823⟩,⟨⟨(R u7 Z722 7),Z5024,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1893,Z5802,Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z7437,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4554,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1067 93),(R Z5235 u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2245,Z6822,Z2245,Z2245⟩,⟨Z3428,Z7714,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z302 7),(R Z4780 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1361,(R Z5462 u102 102),Z1361,Z1361⟩,⟨(R u57 Z2509 57),(R Z6944 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3658⟩,⟨⟨Z557,(R Z4925 u100 100),Z557,Z557⟩,⟨(R u65 Z1692 65),(R Z5678 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2743 u61 61),(R Z7192 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3874⟩,⟨⟨Z764,(R Z5063 u84 84),Z764,Z764⟩,⟨(R u7 Z1993 7),(R Z6021 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7472 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4631,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R Z5256 u100 100),Z1114,Z1114⟩,⟨Z2295,Z6856,Z2295,Z2295⟩,⟨Z3469,(R (R Z7768 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z335 7),(R Z4834 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1421 90),(R Z5593 u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2581,Z6988,Z2581,Z2581⟩,Z3718⟩,⟨⟨(R u93 Z644 93),Z4964,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5717 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u62 Z2780 62),(R Z7250 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5116 u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2128 121),Z6731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7520 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z5280,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2348,Z6884,Z2348,Z2348⟩,⟨Z3524,(R Z7817 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4857 u76 76) u102 102),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u63 Z1562 63),Z5617,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2632,Z7049,Z2632,Z2632⟩,Z3778⟩,⟨⟨Z683,(R Z4998 u100 100),Z683,Z683⟩,⟨(R Z1817 u103 103),Z5756,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2852 120),(R Z7297 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4026 u76 76)⟩,⟨⟨Z941,(R (R Z5138 u84 84) u102 102),Z941,Z941⟩,⟨(R Z2183 u122 122),Z6756,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7585,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4498 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z992 u28 28),(R Z5178 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2230,Z6802,Z2230,Z2230⟩,⟨Z3384,(R Z7632 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4762 u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1217 120),Z5441,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u112 Z2434 112),Z6921,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3618⟩,⟨⟨Z538,(R Z4906 u84 84),Z538,Z538⟩,⟨Z1649,(R (R Z5659 u100 100) u102 102),Z1649,Z1649⟩,⟨Z2674,(R Z7126 u116 116),Z2674,Z2674⟩,Z3833⟩,⟨⟨(R u71 Z736 71),Z5032,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5809,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u121 Z2955 121),(R Z7445 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4571,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨Z2252,Z6836,Z2252,Z2252⟩,⟨Z3439,(R Z7733 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4802 u76 76) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1366 u28 28),Z5469,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2538 121),Z6960,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3672⟩,⟨⟨(R Z569 u28 28),Z4929,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1700 65),(R Z5693 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2755,Z7198,Z2755,Z2755⟩,Z3878⟩,⟨⟨(R Z780 u48 48),(R Z5068 u84 84),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,⟨(R u57 Z3034 57),(R Z7486 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4175 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4674,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R Z5262 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2318 u61 61),(R Z6861 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3498,(R Z7774 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4840 u76 76) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5599 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2592,Z7009,Z2592,Z2592⟩,Z3729⟩,⟨⟨Z654,Z4982,Z654,Z654⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5726 u102 102),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u62 Z2792 62),Z7265,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z3990 u76 76)⟩,⟨⟨Z877,(R Z5121 u84 84),Z877,Z877⟩,⟨Z2151,Z6737,Z2151,Z2151⟩,⟨(R (R Z3120 u122 122) u128 128),Z7540,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,Z4247⟩⟩,⟨⟨⟨Z159,(R (R Z4740 u76 76) u102 102),Z159,Z159⟩,⟨(R u71 Z1163 71),Z5287,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2365 62),Z6888,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3531,(R Z7828 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u90 Z472 90),(R Z4864 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u93 Z1582 93),Z5623,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2651,(R Z7058 u28 28),Z2651,Z2651⟩,Z3784⟩,⟨⟨(R Z701 u94 94),(R Z5004 u102 102),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1826,Z5763,Z1826,Z1826⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z7322 u28 28),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R Z4042 u76 76)⟩,⟨⟨Z961,(R (R Z5143 u84 84) u102 102),Z961,Z961⟩,⟨Z2189,Z6764,Z2189,Z2189⟩,⟨Z3322,(R Z7590 u28 28),Z3322,Z3322⟩,Z4455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4514 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1044 u29 29),(R Z5188 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2236,Z6807,Z2236,Z2236⟩,⟨Z3390,(R Z7688 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z267,(R Z4769 u76 76),Z267,Z267⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5448 u100 100),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u112 Z2487 112),Z6926,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3644⟩,⟨⟨(R Z544 u76 76),(R Z4911 u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5666 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2681,Z7148,Z2681,Z2681⟩,Z3860⟩,⟨⟨(R u71 Z745 71),Z5045,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1929,Z5826,Z1929,Z1929⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7454,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4146 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,Z5245,Z1098,Z1098⟩,⟨Z2262,(R Z6840 u28 28),Z2262,Z2262⟩,⟨Z3446,(R Z7742 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z316 7),(R Z4809 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1375,Z5484,Z1375,Z1375⟩,⟨(R u121 Z2547 121),(R Z6969 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3679⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨Z1712,(R Z5700 u100 100),Z1712,Z1712⟩,⟨Z2764,(R Z7217 u28 28),Z2764,Z2764⟩,Z3882⟩,⟨⟨(R u112 Z800 112),(R (R Z5090 u84 84) u100 100),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u121 Z2112 121),Z6718,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),Z7497,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨Z88,Z4688,Z88,Z88⟩,⟨(R u7 Z1132 7),Z5268,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2325,Z6866,Z2325,Z2325⟩,⟨Z3505,Z7799,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4845 u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5604 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7020 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3738⟩,⟨⟨Z673,Z4987,Z673,Z673⟩,⟨Z1788,(R Z5738 u102 102),Z1788,Z1788⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7274,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4003 u76 76) u100 100)⟩,⟨⟨(R u90 Z907 90),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2162,Z6744,Z2162,Z2162⟩,⟨(R u62 Z3191 62),Z7561,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4351⟩⟩,⟨⟨⟨Z164,(R Z4745 u76 76),Z164,Z164⟩,⟨(R u71 Z1171 71),Z5299,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2380 126),Z6892,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3550,(R Z7838 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u90 Z485 90),(R Z4871 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1604 u127 127),Z5630,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2657,Z7068,Z2657,Z2657⟩,Z3800⟩,⟨⟨Z705,(R Z5010 u102 102),Z705,Z705⟩,⟨Z1833,Z5775,Z1833,Z1833⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7412,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z4063⟩,⟨⟨(R Z968 u84 84),(R Z5149 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2207,Z6782,Z2207,Z2207⟩,⟨Z3341,(R (R Z7595 u28 28) u116 116),Z3341,Z3341⟩,(R (R Z4472 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4530 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1054 93),Z5212,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2240,Z6814,Z2240,Z2240⟩,⟨Z3422,Z7701,Z3422,Z3422⟩⟩,⟨⟨(R Z294 u72 72),(R Z4774 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5454 u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6936 u28 28),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3651⟩,⟨⟨Z550,(R Z4916 u84 84),Z550,Z550⟩,⟨(R u1 Z1672 1),(R Z5672 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,(R Z7168 u116 116),Z2719,Z2719⟩,Z3864⟩,⟨⟨(R u71 Z751 71),(R Z5058 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1949,Z5855,Z1949,Z1949⟩,⟨(R u57 Z3020 57),Z7464,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R Z5250 u100 100),Z1103,Z1103⟩,⟨Z2271,Z6848,Z2271,Z2271⟩,⟨Z3454,(R Z7751 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z327 71),(R Z4829 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1389 u89 89),(R (R Z5587 u100 100) u102 102),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2556,Z6978,Z2556,Z2556⟩,Z3712⟩,⟨⟨(R u93 Z631 93),Z4956,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1729,(R Z5711 u102 102),Z1729,Z1729⟩,⟨(R Z2770 u125 125),(R Z7238 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3886⟩,⟨⟨(R u1 Z823 1),(R Z5096 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2121 121),Z6724,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,Z7508,Z3071,Z3071⟩,Z4214⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4714,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z5273,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2342 u125 125),(R Z6879 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3515,Z7812,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4851 u76 76) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1516 62),Z5611,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2613,Z7038,Z2613,Z2613⟩,Z3756⟩,⟨⟨Z677,(R Z4993 u100 100),Z677,Z677⟩,⟨Z1805,(R Z5745 u102 102),Z1805,Z1805⟩,⟨(R u63 Z2836 63),(R Z7288 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4010 u76 76)⟩,⟨⟨Z917,(R (R Z5132 u84 84) u100 100),Z917,Z917⟩,⟨Z2173,Z6751,Z2173,Z2173⟩,⟨(R u126 Z3207 126),(R Z7568 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4751 u76 76) u84 84),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1177,Z5308,Z1177,Z1177⟩,⟨(R u126 Z2393 126),Z6897,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3575⟩,⟨⟨Z499,(R Z4879 u76 76),Z499,Z499⟩,⟨Z1614,Z5643,Z1614,Z1614⟩,⟨(R Z2661 u116 116),Z7075,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩,⟨⟨(R u7 Z714 7),Z5016,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1844 u40 40),Z5784,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z2936 57),(R Z7421 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4087⟩,⟨⟨Z974,(R Z5155 u84 84),Z974,Z974⟩,⟨Z2217,Z6786,Z2217,Z2217⟩,⟨Z3355,Z7605,Z3355,Z3355⟩,(R Z4478 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4492 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z983,(R Z5167 u84 84),Z983,Z983⟩,⟨Z2224,(R Z6796 u28 28),Z2224,Z2224⟩,⟨Z3375,(R Z7616 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4758 u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u56 56),Z5435,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2423 u48 48),Z6918,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3615⟩,⟨⟨Z518,(R Z4896 u76 76),Z518,Z518⟩,⟨Z1637,(R (R Z5655 u100 100) u102 102),Z1637,Z1637⟩,⟨Z2668,Z7103,Z2668,Z2668⟩,Z3824⟩,⟨⟨(R u7 Z723 7),Z5027,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1894,Z5803,Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z7440,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4107⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4559,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,(R Z5236 u102 102),Z1072,Z1072⟩,⟨Z2246,(R Z6829 u28 28),Z2246,Z2246⟩,⟨Z3430,(R Z7716 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z304 7),(R Z4782 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1362 u28 28),Z5464,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2512 57),Z6946,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨Z559,(R Z4926 u102 102),Z559,Z559⟩,⟨(R u65 Z1694 65),(R Z5681 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2744 u61 61),Z7193,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3875⟩,⟨⟨Z770,(R Z5064 u84 84),Z770,Z770⟩,⟨(R u7 Z1995 7),Z6041,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7475,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1115,(R Z5258 u102 102),Z1115,Z1115⟩,⟨Z2297,Z6857,Z2297,Z2297⟩,⟨Z3470,Z7769,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z336 7),(R Z4836 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1424 90),(R Z5594 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2582,(R Z6990 u116 116),Z2582,Z2582⟩,Z3719⟩,⟨⟨Z647,(R Z4979 u100 100),Z647,Z647⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5719 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u62 Z2781 62),(R Z7253 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5117 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2131,Z6732,Z2131,Z2131⟩,⟨Z3107,Z7521,Z3107,Z3107⟩,Z4232⟩⟩,⟨⟨⟨Z141,(R Z4736 u76 76),Z141,Z141⟩,⟨(R u7 Z1149 7),Z5281,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2354 62),Z6885,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3525,Z7819,Z3525,Z3525⟩⟩,⟨⟨Z440,(R Z4859 u76 76),Z440,Z440⟩,⟨(R Z1574 u29 29),Z5619,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2634,(R Z7051 u116 116),Z2634,Z2634⟩,Z3780⟩,⟨⟨Z685,(R Z5000 u100 100),Z685,Z685⟩,⟨Z1820,Z5757,Z1820,Z1820⟩,⟨(R u120 Z2855 120),Z7300,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4027 u76 76)⟩,⟨⟨Z942,(R (R Z5139 u84 84) u102 102),Z942,Z942⟩,⟨(R Z2185 u122 122),Z6757,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7586 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4499 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z994 u28 28),(R Z5179 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2232,Z6803,Z2232,Z2232⟩,⟨Z3385,Z7639,Z3385,Z3385⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4763 u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1223 120),(R (R Z5443 u100 100) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6922 u28 28),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3619⟩,⟨⟨(R Z540 u76 76),(R Z4908 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1653 u94 94),(R (R Z5661 u100 100) u102 102),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2675,(R Z7133 u28 28),Z2675,Z2675⟩,Z3854⟩,⟨⟨(R u71 Z739 71),Z5034,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5812,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u121 Z2956 121),(R Z7446 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4574,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨Z2256,(R Z6837 u116 116),Z2256,Z2256⟩,⟨Z3441,(R Z7734 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z309 7),(R Z4803 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1372,Z5471,Z1372,Z1372⟩,⟨(R u121 Z2541 121),(R Z6961 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3674⟩,⟨⟨(R Z570 u28 28),Z4931,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1701 65),(R Z5694 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2757,(R Z7200 u116 116),Z2757,Z2757⟩,Z3879⟩,⟨⟨(R Z783 u48 48),(R Z5069 u84 84),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u57 Z2086 57),Z6715,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z7490,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),(R Z5263 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2319 u61 61),Z6862,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3500,(R Z7780 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4841 u76 76) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1487 93),(R Z5600 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2596,Z7010,Z2596,Z2596⟩,Z3733⟩,⟨⟨Z657,Z4983,Z657,Z657⟩,⟨Z1765,(R Z5727 u102 102),Z1765,Z1765⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7268,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z3991 u76 76)⟩,⟨⟨(R u90 Z895 90),(R Z5122 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2157,(R Z6738 u28 28),Z2157,Z2157⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7544 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,Z4248⟩⟩,⟨⟨⟨Z161,(R Z4741 u76 76),Z161,Z161⟩,⟨(R u71 Z1165 71),Z5288,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2367 62),Z6889,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3534,(R Z7830 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z473,(R Z4866 u76 76),Z473,Z473⟩,⟨Z1585,Z5626,Z1585,Z1585⟩,⟨Z2652,Z7061,Z2652,Z2652⟩,Z3786⟩,⟨⟨(R Z702 u94 94),(R Z5006 u102 102),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1827,Z5764,Z1827,Z1827⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7398,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,(R Z4043 u76 76)⟩,⟨⟨(R Z964 u84 84),(R (R Z5144 u84 84) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2194,Z6772,Z2194,Z2194⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4515 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,Z5209,Z1046,Z1046⟩,⟨Z2237,(R Z6808 u28 28),Z2237,Z2237⟩,⟨Z3412,(R Z7690 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z268,(R Z4771 u76 76),Z268,Z268⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5449 u100 100),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6928,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,Z3645⟩,⟨⟨Z545,(R Z4912 u84 84),Z545,Z545⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5667 u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2682,Z7154,Z2682,Z2682⟩,Z3861⟩,⟨⟨(R u71 Z746 71),Z5047,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1931,Z5830,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7457,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4147 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4603,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1100,(R (R Z5247 u100 100) u102 102),Z1100,Z1100⟩,⟨(R Z2264 u48 48),(R Z6841 u28 28),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3447,(R Z7744 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4826 u76 76) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1376,Z5495,Z1376,Z1376⟩,⟨(R u121 Z2548 121),Z6971,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3707⟩,⟨⟨Z621,Z4953,Z621,Z621⟩,⟨Z1723,(R Z5703 u100 100),Z1723,Z1723⟩,⟨(R Z2766 u125 125),Z7220,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3883⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R (R Z5091 u84 84) u102 102),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R u121 Z2115 121),Z6719,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z7498,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4207 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4695,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z5269,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2332,(R Z6867 u116 116),Z2332,Z2332⟩,⟨Z3506,Z7800,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4847 u76 76) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5606 u102 102),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7023,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3739⟩,⟨⟨Z674,Z4989,Z674,Z674⟩,⟨Z1789,(R Z5739 u102 102),Z1789,Z1789⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7275,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R u90 Z908 90),(R (R Z5128 u84 84) u100 100),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2164,Z6745,Z2164,Z2164⟩,⟨(R u62 Z3192 62),(R Z7562 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩,Z4356⟩⟩,⟨⟨⟨Z165,(R Z4746 u76 76),Z165,Z165⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2384 126),Z6893,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3551,(R Z7849 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u90 Z486 90),(R Z4872 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1606,Z5638,Z1606,Z1606⟩,⟨Z2658,Z7069,Z2658,Z2658⟩,Z3801⟩,⟨⟨(R u7 Z707 7),Z5012,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1834,Z5777,Z1834,Z1834⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7413 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4071⟩,⟨⟨Z969,(R Z5151 u84 84),Z969,Z969⟩,⟨Z2208,(R Z6783 u28 28),Z2208,Z2208⟩,⟨Z3351,(R Z7596 u28 28),Z3351,Z3351⟩,(R Z4473 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4531 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1056,Z5214,Z1056,Z1056⟩,⟨Z2241,Z6815,Z2241,Z2241⟩,⟨Z3424,Z7705,Z3424,Z3424⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4775 u76 76),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1341,(R Z5456 u102 102),Z1341,Z1341⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6939,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3652⟩,⟨⟨Z551,(R Z4917 u84 84),Z551,Z551⟩,⟨(R u1 Z1674 1),(R Z5674 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2735,(R Z7170 u116 116),Z2735,Z2735⟩,Z3866⟩,⟨⟨Z754,(R Z5060 u84 84),Z754,Z754⟩,⟨(R Z1950 u40 40),Z5858,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z3021 57),Z7465,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4157 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,(R Z5252 u100 100),Z1106,Z1106⟩,⟨(R u112 Z2274 112),Z6849,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3455,(R (R Z7752 u28 28) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z328 71),(R Z4830 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1390 u89 89),(R Z5588 u100 100),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2560,Z6984,Z2560,Z2560⟩,Z3713⟩,⟨⟨(R u93 Z635 93),Z4958,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1746,(R Z5712 u102 102),Z1746,Z1746⟩,⟨(R Z2771 u125 125),Z7244,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5097 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2123 121),Z6725,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3092 u64 64),(R Z7512 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4215⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4715,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),Z5275,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2344 u125 125),Z6880,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3517,(R Z7813 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4853 u76 76) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),Z5612,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2619,Z7040,Z2619,Z2619⟩,Z3763⟩,⟨⟨Z678,(R Z4994 u100 100),Z678,Z678⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5748 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u63 Z2839 63),(R Z7292 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4011 u76 76)⟩,⟨⟨Z926,(R (R Z5133 u84 84) u100 100),Z926,Z926⟩,⟨Z2175,Z6753,Z2175,Z2175⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7578 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4753 u76 76) u84 84),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1182,(R Z5431 u100 100),Z1182,Z1182⟩,⟨Z2401,Z6898,Z2401,Z2401⟩,Z3609⟩,⟨⟨Z503,(R Z4881 u76 76),Z503,Z503⟩,⟨(R (R Z1628 u28 28) u64 64),Z5645,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2662 u116 116),Z7078,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3808⟩,⟨⟨(R u7 Z716 7),Z5017,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z5791,Z1871,Z1871⟩,⟨(R u57 Z2937 57),Z7427,(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4091⟩,⟨⟨Z976,(R Z5159 u84 84),Z976,Z976⟩,⟨Z2219,Z6789,Z2219,Z2219⟩,⟨Z3357,Z7608,Z3357,Z3357⟩,(R Z4480 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30170 ok30170)
