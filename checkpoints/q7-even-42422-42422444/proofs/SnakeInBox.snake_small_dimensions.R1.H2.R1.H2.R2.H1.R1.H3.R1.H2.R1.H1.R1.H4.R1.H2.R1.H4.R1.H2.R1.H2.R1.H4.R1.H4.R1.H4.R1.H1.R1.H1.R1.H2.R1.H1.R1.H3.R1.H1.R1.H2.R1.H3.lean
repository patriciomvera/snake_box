import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s30190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 57349) (lf 57349)) (node (lf 15101075617) (lf 1053936877918584872) (lf 15101075617) (lf 15101075617)) (node (lf 4899528773) (lf 117661166649416) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777123) (lf 7010456379322219577356) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1400971) (lf 3408249) (lf 1400971) (lf 1400971)) (node (lf 90673421238059478307602444) (lf 954863188103839788) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302214727) (lf 1117021364676395114) (lf 5302214727) (lf 5302214727)) (node (lf 1071985919098699946) (lf 891813891356016662) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403094675) (lf 12885426187) (lf 10403094675) (lf 10403094675)) (node (lf 1507476) (lf 7527136373262611120182) (lf 1507476) (lf 1507476)) (node (lf 122609976631495) (lf 6124949611188743929864) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 1044931877552914468) (lf 2023603) (lf 2023603))) (node (node (lf 10671579283) (lf 9150359765465805717532) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 13690830906) (lf 1597507) (lf 1597507)) (node (lf 12913153249393488019486) (lf 7231871349203642138632) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178761) (lf 891820490707484740) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 10773348921001831055364) (lf 1035933474257109032) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028745) (lf 136352864600136) (lf 7047028745) (lf 7047028745)) (node (lf 66527500755045) (lf 882806691430170636) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7526974222789667537028) (lf 9060024331) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 954868685662060588) (lf 4228243495) (lf 4228243495)) (node (lf 7584096335) (lf 126458870415456) (lf 7584096335) (lf 7584096335)) (node (lf 16175177957) (lf 828753601236353050) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537312389) (lf 117661972357206) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 7896125297933001785398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498056) (lf 7231790284410349322248) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712130743) (lf 1044943972181000228) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223348365) (lf 1008892084880883740) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 15704342586) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 7969786148149640167432) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326223) (lf 8560172060188781084734) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 125358553464872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 8855464088253328293964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 6125039689778361270292) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1695883) (lf 112159246352424) (lf 1695883) (lf 1695883)) (node (lf 62125695672361) (lf 8633995055385167888428) (lf 62125695672361) (lf 62125695672361)) (node (lf 1745107) (lf 131956831289446) (lf 1745107) (lf 1745107)) (node (lf 131407411994799) (lf 101165807468576) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429905047) (lf 15033491552) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 117659958689846) (lf 4362575901) (lf 4362575901)) (node (lf 15101272265) (lf 7969669054559328321544) (lf 15101272265) (lf 15101272265)) (node (lf 1153058409375531192) (lf 1044936279760633894) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6375858207) (lf 954873082634895388) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 963886881375436864) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 8191210127429340741640) (lf 7181492323) (lf 7181492323)) (lf 3391773))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 1053967664244621352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7315496973) (lf 14363033686) (lf 7315496973) (lf 7315496973)) (node (lf 1117020816129425608) (lf 8191246162823429537812) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288604689) (lf 1035927978913873974) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 123156845821996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 792710508485935116) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 8560172043696106668064) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416458889) (lf 116558701854748) (lf 12416458889) (lf 12416458889)) (node (lf 1441187619047702576) (lf 1035933474257109050) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321741) (lf 7231844327605877866504) (lf 6510321741) (lf 6510321741)) (node (lf 17248952513) (lf 972878686393663536) (lf 17248952513) (lf 17248952513))) (node (node (lf 10625756950164884652048) (lf 8412679153700431380508) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98530627489893313900199942) (lf 8855473088855513284672) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304034852) (lf 8781559980984648679432) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195179)))) (node (node (node (node (lf 155659) (lf 3408193) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 864791188308672552) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 8486529204579442917448) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 828750301761896460) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129754184655018) (lf 864785690750566444) (lf 129754184655018) (lf 129754184655018)) (node (lf 7449731143) (lf 16644735096) (lf 7449731143) (lf 7449731143)) (node (lf 7315742797) (lf 7969849206241004863510) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 1008916274136809479) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 8412580088802280210486) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 7305541231908302716936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135255098540210) (lf 111063023042596) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143888236557) (lf 7379517370382741323804) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644342851) (lf 126458065109050) (lf 6644342851) (lf 6644342851)) (node (lf 123710025162959) (lf 8191102041038283653128) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293449) (lf 909835988728627270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 116561654906920) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906183) (lf 1053958874728317004) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129454243881) (lf 8560145011103226118156) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647185) (lf 112159246352395) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 8633941012189639344172) (lf 11879702695) (lf 11879702695)) (node (lf 7584096333) (lf 136354475212896) (lf 7584096333) (lf 7584096333)) (node (lf 15906676909) (lf 891813891624452122) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408773) (lf 131955623518320) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 9150503894947532996662) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 8191020976244990836744) (lf 14564384981) (lf 14564384981)) (node (lf 1117028512710705334) (lf 828755801064947750) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990878240020267148) (lf 1116978477548388380) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940559313576148996) (lf 954873085050814528) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141302345490593) (lf 855785093397463048) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162391) (lf 8191327250706466537534) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 136353669906472) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206375243971) (lf 126457528238156) (lf 129206375243971) (lf 129206375243971)) (node (lf 132506789404901) (lf 855765297221894164) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1433759) (lf 126452897726504) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 963886880033259564) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728707) (lf 136355146301546) (lf 1728707) (lf 1728707)) (node (lf 1080995317913600174) (lf 828753601639006240) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12416376981) (lf 15435874315) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244527) (lf 123157516910646) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967087307) (lf 5903651732698609958920) (lf 14967087307) (lf 14967087307)) (node (lf 893021) (lf 8560172046994641551398) (lf 893021) (lf 893021))) (node (node (lf 14966595743) (lf 8412634117704157593628) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 1053958873923010624) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 7453367386077380771848) (lf 15369789635) (lf 15369789635)) (lf 3244321))) (node (node (node (lf 79791760605864921497911300) (lf 3457387) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053937981860438154) (lf 1080990361923141672) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 112713566560397) (lf 1080987070099226720) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 7305604289999667413014) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 14228185146) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 125355869110316) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 104461859536932) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011731837160) (lf 792724797103849508) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 828750302433935496) (lf 1080949679992406044) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691389105) (lf 12885426234) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810645) (lf 8191075019440519381000) (lf 1810645) (lf 1810645)) (node (lf 3195139) (lf 8781505959779352690736) (lf 3195139) (lf 3195139))) (node (node (lf 10805829789) (lf 123155772080156) (lf 10805829789) (lf 10805829789)) (node (lf 118210990497987) (lf 136352327729216) (lf 118210990497987) (lf 118210990497987)) (node (lf 129757943210210) (lf 8560289124092278980616) (lf 129757943210210) (lf 129757943210210)) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 12214255656) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 125357748158536) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394310) (lf 855760899175383052) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1026915279751823404) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8855464093750886432854) (lf 16040714443) (lf 16040714443)) (node (lf 7584194605) (lf 8191246163922941165590) (lf 7584194605) (lf 7584194605))) (node (node (lf 1243008891726479364) (lf 13422878792) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015777091763) (lf 954873084379725878) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061472918) (lf 8781280757807751200776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 891817184522125348) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 8412535038512355262492) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161584323) (lf 1736762) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 7231889363602151653384) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244301) (lf 1071965575314260038) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1117002666804314152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 8265105227498765598796) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642341) (lf 7305586274501646270484) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044590002182) (lf 131950455947275) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 7527172396562072010796) (lf 12819226795) (lf 12819226795)) (node (lf 12396644405983100600336) (lf 8855491123045232099428) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 62129856897071) (lf 8560145018799807512602) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295474325) (lf 1736843) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 1035944474742407222) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043081) (lf 675614713312362504) (lf 136903762043081) (lf 136903762043081)) (node (lf 1693419988264583256) (lf 7969786164642314584102) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846487) (lf 954868684588318748) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 8486403099391829803072) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976714764448) (lf 972878683709308936) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293463) (lf 8560181070686570725444) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 1117010363385823272) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772246211) (lf 131955086458956) (lf 15772246211) (lf 15772246211)) (node (lf 132506789404873) (lf 7305676346494193844244) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 900814492534374444) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 1080980470345105452) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237829) (lf 891787501265010696) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584211049) (lf 855785095008075808) (lf 7584211049) (lf 7584211049))) (node (node (lf 14563860617) (lf 16644104312) (lf 14563860617) (lf 14563860617)) (node (lf 105565935550638) (lf 128655075131446) (lf 105565935550638) (lf 105565935550638)) (node (lf 14967005339) (lf 7969687068957837836296) (lf 14967005339) (lf 14967005339)) (node (lf 2105581) (lf 8560262118987189125158) (lf 2105581) (lf 2105581))) (node (node (lf 12819095703) (lf 1008922875233304604) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 8265105220901695832128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 8781532959386884407304) (lf 15504007331) (lf 15504007331)) (lf 3195173))) (node (node (node (lf 13490069641) (lf 3457393) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 15704342568) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 1053967671358210148) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407546245323) (lf 101165136379926) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 11879587985) (lf 900825483422728203) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 128654404042796) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 104465953628222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153054011731804336) (lf 972868784883023908) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 972878685320429704) (lf 774704901707366428) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 141300197744801) (lf 1080973869248479290) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305037) (lf 792708304429416456) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 8560181059691454447664) (lf 3293443) (lf 3293443))) (node (node (lf 123708011454623) (lf 126454307012636) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007486173379) (lf 112163608428616) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 828743704692031500) (lf 1892455) (lf 1892455)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 475176) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 9150639012831959007304) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 7453232280287582666764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 3473789) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 1116987273641410604) (lf 7449485359) (lf 7449485359)) (node (lf 5302231113) (lf 8634103170363527299168) (lf 5302231113) (lf 5302231113)) (node (lf 16175177963) (lf 828750302701420570) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295408787) (lf 1008918475777507404) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 8633977046484216512566) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 6124985639985762959368) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 1044942872669356068) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736230924) (lf 864776894657544220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235342531) (lf 15033172026) (lf 15235342531) (lf 15235342531)) (node (lf 6510338081) (lf 7010555456314998652936) (lf 6510338081) (lf 6510338081)) (node (lf 3211535) (lf 1071975470918910040) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 1080976068271767592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874296258696) (lf 8634085144969901506636) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500738601) (lf 6125012668180596998164) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433745) (lf 1008892087498440732) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 109962706092076) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473472743178256) (lf 131956697071716) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 132507192090855) (lf 7969885237237047148570) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10256777031044682629126) (lf 14362402902) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575931) (lf 8265105215404137693238) (lf 4362575931) (lf 4362575931)) (node (lf 136904298930389) (lf 7010438362724686807048) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058410315186392) (lf 891813892429758502) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 4228112411) (lf 8633941003393546321948) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 8265060184905422045248) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214430691488) (lf 7231979435594699227144) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244315) (lf 8560289158177139441734) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1080987063388209192) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 1035945576267300950) (lf 5167996941) (lf 5167996941)) (node (lf 136904835899593) (lf 8560145015501272629268) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 139277) (lf 116560447463478) (lf 139277) (lf 139277)) (node (lf 132503030833297) (lf 8486511174787770613804) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573217428) (lf 1044909888595886088) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13577312605488510992432) (lf 7305766425083811184672) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563942549) (lf 819740897712603164) (lf 14563942549) (lf 14563942549)) (node (lf 105015575691422) (lf 918839882200645690) (lf 105015575691422) (lf 105015575691422)) (node (lf 122060556288154) (lf 6125039683181291503624) (lf 122060556288154) (lf 122060556288154)) (node (lf 17249018097) (lf 7969885246033140170794) (lf 17249018097) (lf 17249018097))) (node (node (lf 53330676293663) (lf 1080980469271363612) (lf 53330676293663) (lf 53330676293663)) (node (lf 47833655337027) (lf 8855446067257749012544) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731139018789) (lf 8560181037701221892104) (lf 57731139018789) (lf 57731139018789)) (lf 3227943))) (node (node (node (lf 352267) (lf 3473779) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 819749694074175532) (lf 26941055082509) (lf 26941055082509)) (node (lf 647243) (lf 1080990368634110054) (lf 647243) (lf 647243)) (node (lf 1071986469458690250) (lf 828755799991205910) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3422724115) (lf 1008911876090232839) (lf 3422724115) (lf 3422724115)) (node (lf 12416606357) (lf 864791188308705334) (lf 12416606357) (lf 12416606357)) (node (lf 135804653084887) (lf 5534653800828964536328) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007715) (lf 972870983906312228) (lf 1007715) (lf 1007715))) (node (node (lf 10404098780955983101962) (lf 8412490002516081475612) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 869299194036617376) (lf 1026932871938015290) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832738461) (lf 1044909887320260616) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 972881985465417790) (lf 3449251) (lf 3449251))) (node (node (lf 123705863938193) (lf 864785690750451752) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466154191170060422) (lf 1080980472224153672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 693631310845132812) (lf 61029808136231) (lf 61029808136231)) (lf 3522871))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 1080958476085461032) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166964805) (lf 8412724213885960978504) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643271) (lf 7305604284502109274124) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1663115) (lf 3424633) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 8264961094718503436332) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 15705210986) (lf 6375989323) (lf 6375989323)) (node (lf 1941613) (lf 972878684648833046) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 116561655423048) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 954868686333149238) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 6493884492663606050824) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 104465953177636) (lf 1859795) (lf 1859795))) (node (node (lf 711654513434574986) (lf 94568469331996) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 117661971955770) (lf 4765294659) (lf 4765294659)) (node (lf 15101321431) (lf 7305658325498614562824) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 909834889216999492) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3162443) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1053947873035026472) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 1008922878454530124) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498697) (lf 891813890684928012) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046280383705464964) (lf 100064618266635) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 8265006130714777223212) (lf 7449468967) (lf 7449468967)) (node (lf 6510190665) (lf 128657893703776) (lf 6510190665) (lf 6510190665)) (node (lf 16175177933) (lf 7305658335394219212826) (lf 16175177933) (lf 16175177933))) (node (node (lf 1286293) (lf 123159530496096) (lf 1286293) (lf 1286293)) (node (lf 12953526455) (lf 8265060179407863906358) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 7305577260705321746440) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 1071965570347876388) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 1026906483658801180) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505183301) (lf 16107044922) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212121) (lf 8191147077034557440008) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195157) (lf 7969885257028256448574) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 126458065109032) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 9150611993433217990732) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 828750302298767380) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302663) (lf 14228185128) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 8855355984270085161004) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 136354877866086) (lf 14295916739) (lf 14295916739)) (node (lf 1080995317913796814) (lf 855771894291660832) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7896026205551422750854) (lf 15033171979) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 8412724203990356328502) (lf 4094009373) (lf 4094009373)) (node (lf 16711950553) (lf 8191029983444245594120) (lf 16711950553) (lf 16711950553)) (node (lf 1007723) (lf 1071957877524906022) (lf 1007723) (lf 1007723))) (node (node (lf 10805829787) (lf 8412616103305648078876) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 1008922877649223744) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024035) (lf 8560145008904202862600) (lf 6913024035) (lf 6913024035)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 1080989262411497512) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939107644646129676) (lf 1026943874570682464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117024664621465800) (lf 8560181044298291658772) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 270353) (lf 1080963975187660854) (lf 270353) (lf 270353)) (node (lf 8855301943827497320592) (lf 8634103141776224976940) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775721031) (lf 101164466003980) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419363505) (lf 7969885240535582031904) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14563942537) (lf 1008892084880736284) (lf 14563942537) (lf 14563942537)) (node (lf 1441187619047702560) (lf 1053947873035026490) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510321693) (lf 7305631303900850290696) (lf 6510321693) (lf 6510321693)) (node (lf 17248821441) (lf 999900284157935664) (lf 17248821441) (lf 17248821441))) (node (node (lf 87046201075363972919820304) (lf 8412724189696705167388) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 126456722931776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425541) (lf 8191327221019652587528) (lf 128108474425541) (lf 128108474425541)) (lf 3244331)))) (node (node (node (node (lf 548875) (lf 3440961) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 116560446799912) (lf 2886000675) (lf 2886000675)) (node (lf 7047028807) (lf 8634103157169387765832) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288199) (lf 7010483400919983849484) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 918828887084318764) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 8412724221582542372950) (lf 7449862223) (lf 7449862223)) (node (lf 7315742765) (lf 8191210135125922136086) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013756563) (lf 1008916276754251848) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 8486367065097252634678) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8191327264458147414166) (lf 7969624018563054534664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 991349) (lf 127555697704996) (lf 991349) (lf 991349))) (node (node (lf 51129505521691) (lf 7527091322972686172188) (lf 51129505521691) (lf 51129505521691)) (node (lf 5033746499) (lf 128657088397370) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 8560036922513145774088) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326217) (lf 972886383511928902) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3391821) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 1026930672914726952) (lf 30239724199971) (lf 30239724199971)) (node (lf 119310502125705) (lf 1080980472492589132) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500755017) (lf 8560172032700990390284) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385055) (lf 14228185099) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 8855301941074556616748) (lf 12819243183) (lf 12819243183)) (node (lf 7584096329) (lf 8855473108646722584676) (lf 7584096329) (lf 7584096329)) (node (lf 15906480301) (lf 972878684917268506) (lf 15906480301) (lf 15906480301))) (node (node (lf 1745045) (lf 136353670029432) (lf 1745045) (lf 1745045)) (node (lf 1581241) (lf 112162400469046) (lf 1581241) (lf 1581241)) (node (lf 123709622509769) (lf 8559955857719852957704) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 828759099599880230) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489035404) (lf 10469457948) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 112713432342723) (lf 7896107289032050409536) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709890961569) (lf 882806691161735176) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211543) (lf 8560262132181328658494) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 1736744) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 8855491109851092566092) (lf 15772262603) (lf 15772262603)) (node (lf 136904835916005) (lf 891794094777729044) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695903) (lf 131950455947304) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 1008922876307046444) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728659) (lf 136355548954736) (lf 1728659) (lf 1728659)) (node (lf 1080995317645164718) (lf 7305658338692754096160) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14563860629) (lf 15704342539) (lf 14563860629) (lf 14563860629)) (node (lf 35738356211759) (lf 8855464076158700388406) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967087259) (lf 6125012661583527231496) (lf 14967087259) (lf 14967087259)) (node (lf 892989) (lf 7969885243834116915238) (lf 892989) (lf 892989))) (node (node (lf 10671579287) (lf 8633995046589074866204) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 1080980471687282752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 7969876220142187741192) (lf 15369789603) (lf 15369789603)) (lf 3277089))) (node (node (node (lf 9740205152083120300038) (lf 3162479) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1053936882281627786) (lf 1117019159478976552) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121509793800333) (lf 1117015867118256224) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133265261609002) (lf 8191048005539336503318) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 11879456909) (lf 14228217914) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8855473077860397006892) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 101166210785318) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107210014896) (lf 101166210138148) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972865490509791368) (lf 1116978477548240924) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691389089) (lf 918844280247222330) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810637) (lf 8560009900915381501960) (lf 1810637) (lf 1810637)) (node (lf 3219847) (lf 7969876242132420296752) (lf 3219847) (lf 3219847))) (node (node (lf 123705863954589) (lf 8634103132980131954716) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007083520195) (lf 954875284610973768) (lf 127007083520195) (lf 127007083520195)) (node (lf 127558718603460) (lf 8781650052977196253192) (lf 127558718603460) (lf 127558718603460)) (lf 3522861)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 105557411708968) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 9150620998433449492552) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 891789696731217932) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 1035922479140782124) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 125358687682646) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 8560181045397803286550) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243008891726479364) (lf 13422362635) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107957927) (lf 7896107283534492270646) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 5534689829625983565832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 972881979022753828) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521685) (lf 8486322014807327686684) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235326147) (lf 14362001466) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 7305676339897124077576) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 972888582535184458) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 13422362664) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128106595131529) (lf 8412679180088710447180) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454227529) (lf 7969669061156398088212) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187979) (lf 1105931) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 954873083708637228) (lf 16040452267) (lf 16040452267)) (node (lf 12396716463577138528272) (lf 9150639028225121796196) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 110620845065368920025317422) (lf 7305793443383040573466) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408773) (lf 1008923973335646294) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550665770) (lf 1080980471016194102) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384969) (lf 6124994647185017716744) (lf 14564384969) (lf 14564384969)) (node (lf 1693419988130267224) (lf 8560081975002093977638) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 4228128799) (lf 8265006121918684200988) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 109964048269376) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397716005191840) (lf 999900281473581064) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326231) (lf 8560262135479863541828) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 14362001448) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 136353133035596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 7305703368091958116372) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140957193) (lf 116559776374828) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 1117009267364134956) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 909801899371872264) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584210993) (lf 891813892027105312) (lf 7584210993) (lf 7584210993))) (node (node (lf 14564139159) (lf 16643981323) (lf 14564139159) (lf 14564139159)) (node (lf 105565935550622) (lf 131953610063926) (lf 105565935550622) (lf 105565935550622)) (node (lf 14966939803) (lf 8559982879317617229832) (lf 14966939803) (lf 14966939803)) (node (lf 2105565) (lf 7969786166841337839658) (lf 2105565) (lf 2105565))) (node (node (lf 14966579351) (lf 1026937273742819356) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 117660629778496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 7453376393276635529224) (lf 15772442819) (lf 15772442819)) (lf 3309861))) (node (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 1117024657037197352) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 1080989269122482276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411962059) (lf 891795194289356822) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 792721505079361672) (lf 918839882200645639) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1466515) (lf 9150666019036560490540) (lf 1466515) (lf 1466515)) (node (lf 122610110882003) (lf 104465953677374) (lf 122610110882003) (lf 122610110882003)) (node (lf 1153054011597586608) (lf 1044926379994693668) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 972878685320413320) (lf 7084324429206577840156) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115288670369) (lf 13422362682) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304989) (lf 101164196855816) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 882809992917844030) (lf 3318163) (lf 3318163))) (node (node (lf 10805813393) (lf 128653330300956) (lf 10805813393) (lf 10805813393)) (node (lf 127008023044291) (lf 963886881912307784) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273482311) (lf 7010429357724455305228) (lf 57731273482311) (lf 57731273482311)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 1017911383730471075) (lf 918839882200645672) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 57729259970569) (lf 128656283091016) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 7969759128750899150860) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 11543199788) (lf 3154468903) (lf 3154468903)) (node (lf 6510207053) (lf 8855464099248444571744) (lf 6510207053) (lf 6510207053)) (node (lf 15906726117) (lf 7010483408616565243930) (lf 15906726117) (lf 15906726117))) (node (node (lf 10537312403) (lf 1117004866834595916) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 9150485880549023481910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 6493920521460625080328) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 909835981346619428) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397525) (lf 900805692213379100) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 1053967664244621370) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800609) (lf 7231916385199915925512) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244303) (lf 1044957171689521246) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 13690830888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874296242312) (lf 9150593979034708475980) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 57731139051561) (lf 828747003763834900) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695889) (lf 10469212171) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 954875282731925548) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 136354743648356) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 8560181047596826542106) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10256777044239291965446) (lf 1035951068658057312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094124077) (lf 8412679167994082541622) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 7231799291609604079624) (lf 15101272277) (lf 15101272277)) (node (lf 1153058410315186360) (lf 909828290939273254) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6375596059) (lf 8855301932278463594524) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 8412634137495366893632) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859683) (lf 7305766411889671651336) (lf 1859683) (lf 1859683)) (lf 3277083))) (node (node (node (lf 1122439) (lf 3457381) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 1117015860944044072) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1053959974776815702) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 7305793440084505690132) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214731785) (lf 963870384875814966) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 8634085127377715462188) (lf 132504104607889) (lf 132504104607889)) (node (lf 972894631594852500) (lf 720652914447876108) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192107241) (lf 7969849211738563002400) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416360585) (lf 85765799608348) (lf 12416360585) (lf 12416360585)) (node (lf 1581121) (lf 116561117970490) (lf 1581121) (lf 1581121)) (node (lf 120960373571738) (lf 6493974564656153624584) (lf 120960373571738) (lf 120960373571738)) (node (lf 17249018081) (lf 8781541985277836836906) (lf 17249018081) (lf 17249018081))) (node (node (lf 53330676293661) (lf 1117009266290393116) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 123158187999296) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 7969903241739952013320) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863))) (node (node (node (lf 614411) (lf 3506547) (lf 614411) (lf 614411)) (node (lf 90673421238059478307651620) (lf 7084369473998944649260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 647239) (lf 1117019165653139558) (lf 647239) (lf 647239)) (node (lf 1071986469458690218) (lf 828759098526138390) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812127763) (lf 1008911878707740736) (lf 1812127763) (lf 1812127763)) (node (lf 1507506) (lf 116560446832694) (lf 1507506) (lf 1507506)) (node (lf 122610110881943) (lf 5682227753418909384712) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 101166881308708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404224882845128286218) (lf 8486276978811053899804) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1153027620231119024) (lf 1035940071326974010) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1826911) (lf 6494001586253917896712) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 999903583229689918) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454621) (lf 918828887084204072) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466157489772093574) (lf 1117009269243183176) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 6125012663782550487052) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1116987273641295912) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 9150593976835685220424) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726957799) (lf 720652908609404940) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 9150404810258172526636) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 1117024663211278448) (lf 7449731147) (lf 7449731147)) (node (lf 7584194667) (lf 999900282413105174) (lf 7584194667) (lf 7584194667))) (node (node (lf 14161191059) (lf 963880277192015879) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680279) (lf 7896071254737473241142) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653068487) (lf 828739306377019400) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 107764488110116) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 819740897981153308) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 123159530176570) (lf 5033730115) (lf 5033730115)) (node (lf 15101321423) (lf 7453232278088559411208) (lf 15101321423) (lf 15101321423)) (node (lf 3227913) (lf 972885284000301124) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3195211) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1116998268757737512) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 1026937276964044876) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273498665) (lf 909828289194442764) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7527046286980976582794) (lf 105562176487435) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 8412580083304722071596) (lf 7449600047) (lf 7449600047)) (node (lf 7583932489) (lf 9150666047623862812768) (lf 7583932489) (lf 7583932489)) (node (lf 16175177901) (lf 7305703371390492999706) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295474325) (lf 125358553751652) (lf 14295474325) (lf 14295474325)) (node (lf 1515703) (lf 8412634131997808754742) (lf 1515703) (lf 1515703)) (node (lf 119311441764553) (lf 7453151213295266594824) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577781943) (lf 972888576092618788) (lf 16577781943) (lf 16577781943))) (node (node (lf 990879889489084564) (lf 1053928081825677340) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953832472922519257092) (lf 16643981370) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345490649) (lf 8560081958509419560968) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227925) (lf 8191246185913173721150) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3162463) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 128657088397352) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 125358016593996) (lf 129206509478091) (lf 129206509478091)) (node (lf 108807456308923179341512744) (lf 7010483405318030360596) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1433735) (lf 117656804573224) (lf 1433735) (lf 1433735)) (node (lf 62126769446953) (lf 9150503889449974857772) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 9150666053121420951658) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 891800691847495712) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10805764245) (lf 15301640203) (lf 10805764245) (lf 10805764245)) (node (lf 1564735) (lf 8486511180285328752694) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 8559964864919107715080) (lf 16711885001) (lf 16711885001)) (node (lf 1007675) (lf 7969849215037097885734) (lf 1007675) (lf 1007675))) (node (node (lf 10805829783) (lf 109961632350236) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 1026937276158738496) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 8781505937789120135176) (lf 15504023779) (lf 15504023779)) (lf 3178785))) (node (node (node (lf 9740061023700435124228) (lf 3359083) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204227498147) (lf 1117018059967332392) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793849541) (lf 1035951073825439840) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664621449416) (lf 8781541973183208931348) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 401425) (lf 12214919222) (lf 401425) (lf 401425)) (node (lf 1080969475564880016) (lf 8855464070661142249516) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232775720983) (lf 855760903269236748) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057856689) (lf 8191246169420499304480) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14564139169) (lf 1035913683047612444) (lf 14564139169) (lf 14564139169)) (node (lf 1441187619047604256) (lf 1080969471201902650) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241755165) (lf 7453205256490795139080) (lf 6241755165) (lf 6241755165)) (node (lf 1157561459784024256) (lf 1044936280431722544) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10625756967207516225552) (lf 8486511165991677591580) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 128655746220096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132933) (lf 8560262102494514708488) (lf 130307766132933) (lf 130307766132933)) (lf 3260715)))) (node (node (node (node (lf 286739) (lf 3473729) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 963870381587218472) (lf 3422871587) (lf 3422871587)) (node (lf 4899528713) (lf 8855464086054305038408) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526599) (lf 7305631306099873546252) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129753983303820) (lf 116559775744044) (lf 129753983303820) (lf 129753983303820)) (node (lf 13893198023) (lf 8634085150467459645526) (lf 13893198023) (lf 13893198023)) (node (lf 7584194661) (lf 7305793441184017317910) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 9150449851752004452406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571222) (lf 8190984947447971807240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958565) (lf 130854232637476) (lf 958565) (lf 958565))) (node (node (lf 15944730714125) (lf 954863187030097948) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 131955623329850) (lf 13356277955) (lf 13356277955)) (node (lf 14967038159) (lf 8781397851398063046664) (lf 14967038159) (lf 14967038159)) (node (lf 3178765) (lf 999907981276201030) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 1035937872303685672) (lf 56628540137507) (lf 56628540137507)) (node (lf 128106595147913) (lf 1117009269511618636) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500754985) (lf 7969885229540465754124) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647199) (lf 117656804573195) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 9150449846254446313516) (lf 16040468655) (lf 16040468655)) (node (lf 6510157841) (lf 9150621013826612281444) (lf 6510157841) (lf 6510157841)) (node (lf 1957999) (lf 7305766421785276301338) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 1736839) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 1008922876978135094) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930391) (lf 8781316786604770230280) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164312) (lf 7010555472807673069606) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302559) (lf 7379562406379015110684) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 8265042170506912530496) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345441441) (lf 891813890416492552) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227927) (lf 7969885260326791331908) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1008923970718318632) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893198019) (lf 128656551526476) (lf 13893198019) (lf 13893198019)) (node (lf 128108608659657) (lf 828753600833699860) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695919) (lf 1105960) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 1026937274816561196) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307530437) (lf 630578722877046792) (lf 119311307530437) (lf 119311307530437)) (node (lf 1076488969238724782) (lf 828759099197227040) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416458903) (lf 16107233392) (lf 12416458903) (lf 12416458903)) (node (lf 34638576148527) (lf 125356540198966) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832787659) (lf 7231817306008113594376) (lf 14832787659) (lf 14832787659)) (node (lf 761917) (lf 8191246172719034187814) (lf 761917) (lf 761917))) (node (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 1117009268706312256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 8191237149027105013768) (lf 15772475619) (lf 15772475619)) (lf 3326241))) (node (node (node (lf 9731907717) (lf 3285391) (lf 9731907717) (lf 9731907717)) (node (lf 1053937981793255562) (lf 15435874344) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130305886822541) (lf 15034122336) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288167125515646877738) (lf 828750302432985110) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10805715081) (lf 475147) (lf 10805715081) (lf 10805715081)) (node (lf 3691405347) (lf 126455380754476) (lf 3691405347) (lf 3691405347)) (node (lf 65427317907479) (lf 101166210834470) (lf 65427317907479) (lf 65427317907479)) (node (lf 1085498367919587504) (lf 855775192826560548) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 972878685320429716) (lf 10469310492) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691323553) (lf 116561654906938) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810589) (lf 8781370829800298774536) (lf 1810589) (lf 1810589)) (node (lf 3227907) (lf 8560172052492199690288) (lf 3227907) (lf 3227907))) (node (node (lf 12953329823) (lf 125354795368476) (lf 12953329823) (lf 12953329823)) (node (lf 118211393167559) (lf 8633995070778330677320) (lf 118211393167559) (lf 118211393167559)) (node (lf 129757741859012) (lf 666609713080860684) (lf 129757741859012) (lf 129757741859012)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 14227554344) (lf 15235080355) (lf 15235080355)) (node (lf 7047028805) (lf 126457259802696) (lf 7047028805) (lf 7047028805)) (node (lf 8781695141208057757862) (lf 972854491231846412) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 1053936877918699564) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 126458199326806) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 720660605190799386) (lf 7315693613) (lf 7315693613))) (node (node (lf 151734483853330) (lf 116561923858508) (lf 151734483853330) (lf 151734483853330)) (node (lf 135802102669479) (lf 8265042165009354391606) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 5682263782215928414216) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 1044939574134423588) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 9150404801462079504412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624729795) (lf 1026943867054456890) (lf 13624729795) (lf 13624729795)) (node (lf 6510338137) (lf 7969759126551875895304) (lf 6510338137) (lf 6510338137)) (node (lf 3326221) (lf 999917876880851032) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 116561923375144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972888033719779464) (lf 8412724216084984234060) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129454227497) (lf 8191029990041315360788) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187975) (lf 116558702632988) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 8265042159511796252716) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473472877428752) (lf 128658162139236) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 13503521126143666798638) (lf 8560172040397571784730) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1237015) (lf 1080981567373705302) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1117009268035223606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 6493929528659879837704) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 855785095410728998) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375612447) (lf 8412580074508629049372) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 954875284074102848) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564941984) (lf 1044936277747367944) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162395) (lf 8191327255104513048646) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 1035951066443415592) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 1008923978503028822) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 891813891221798932) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731789) (lf 11543085067) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 14228488236) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 909801899774525448) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584194609) (lf 1044936279357980704) (lf 7584194609) (lf 7584194609))) (node (node (lf 10805747849) (lf 16644137080) (lf 10805747849) (lf 10805747849)) (node (lf 105565935485086) (lf 136351656640566) (lf 105565935485086) (lf 105565935485086)) (node (lf 122060556353738) (lf 8781343808202534502408) (lf 122060556353738) (lf 122060556353738)) (node (lf 1941725) (lf 891813892698193962) (lf 1941725) (lf 1941725))) (node (node (lf 14966841503) (lf 1035944472997576732) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 8412724209487914467392) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 7969885227341442498568) (lf 15772442787) (lf 15772442787)) (lf 3162407))) (node (node (node (lf 106507) (lf 3359091) (lf 106507) (lf 106507)) (node (lf 59926672416811) (lf 16107044904) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097415308) (lf 1117018066141511780) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407411962027) (lf 828753600967917590) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 116561118552128) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 131952938975276) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 1044939575409836094) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007735) (lf 101166478606372) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 7527046286976412385308) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 116561923375162) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832804045) (lf 891787497707962376) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 891817192172601406) (lf 3326211) (lf 3326211))) (node (node (lf 15100813469) (lf 136349911810076) (lf 15100813469) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 1008922878186094664) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029942616103) (lf 7305577262904345001996) (lf 61029942616103) (lf 61029942616103)) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 116561117970472) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047159881) (lf 9150666034429723279432) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 7969786150348663422988) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 7379562415175108132908) (lf 4228243499) (lf 4228243499)) (node (lf 6510207049) (lf 125359358771296) (lf 6510207049) (lf 6510207049)) (node (lf 15906726093) (lf 7305631313796454940698) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525670547) (lf 13690830859) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 109963377180726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 828743704423596040) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 972886377069330468) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397517) (lf 918820090991296540) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 15301640250) (lf 15235375299) (lf 15235375299)) (node (lf 6510321697) (lf 7305703361494888349704) (lf 6510321697) (lf 6510321697)) (node (lf 3260687) (lf 1071978769453793374) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 117661971955752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 123158993305676) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 7010456383720266088468) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1302667) (lf 10470121500) (lf 1302667) (lf 1302667)) (node (lf 62126769446959) (lf 8265060173910305767468) (lf 62126769446959) (lf 62126769446959)) (node (lf 1522263958621798418) (lf 128658296356966) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 132507192090799) (lf 747685501624156192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517546408279781031942) (lf 1080987064931844192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124061) (lf 8486466144289054965814) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 7305586267904576503816) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410315055288) (lf 972878685722574886) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 4228112407) (lf 9150449837458353291292) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 8633995066380284166208) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 7453340364479616499720) (lf 6913040483) (lf 6913040483)) (lf 3326235))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 15033172008) (lf 58827831861283) (lf 58827831861283)) (node (lf 6241755205) (lf 1080981572541087830) (lf 6241755205) (lf 6241755205)) (node (lf 1117024664621465828) (lf 7453376399873705295892) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 8855446056262632734764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990909030104334484) (lf 76974068629516) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192107185) (lf 8191210140623480274976) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14563844233) (lf 864776894657396764) (lf 14563844233) (lf 14563844233)) (node (lf 35738356162593) (lf 1008911876090232890) (lf 35738356162593) (lf 35738356162593)) (node (lf 122059885199514) (lf 828750301493461000) (lf 122059885199514) (lf 122059885199514)) (node (lf 17249018049) (lf 855785096081817648) (lf 17249018049) (lf 17249018049))) (node (node (lf 53330676293649) (lf 14228357148) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687899719) (lf 8634103152771341254720) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 8191264170624869285896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375401))) (node (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 90673421238059478307651596) (lf 7379517379178834346028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 778319) (lf 15436775526) (lf 778319) (lf 778319)) (node (lf 1071986469458493610) (lf 7305703369191469744150) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5570256915) (lf 1008911876090232843) (lf 5570256915) (lf 5570256915)) (node (lf 12349489300) (lf 12214288438) (lf 12349489300) (lf 12349489300)) (node (lf 135804250415303) (lf 5903588682303826657288) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 891809487940616228) (lf 2023651) (lf 2023651))) (node (node (lf 10671595675) (lf 8633850931400998748188) (lf 10671595675) (lf 10671595675)) (node (lf 1153027620231119008) (lf 1053954470104891450) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12913153249393488019486) (lf 828753600028393480) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3547567) (lf 1044939579503476798) (lf 3547567) (lf 3547567))) (node (node (lf 12953329809) (lf 116559775629352) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 14228717640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 6272586616372495335436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 11543085096) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 123158724870216) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777095) (lf 6125039685380314759180) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768634470540) (lf 100067101294636) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 16107864176) (lf 6375989319) (lf 6375989319)) (node (lf 7315742821) (lf 7305766419586253045782) (lf 7315742821) (lf 7315742821))) (node (node (lf 10403111059) (lf 963880280480464968) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 8265006136212335362102) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 7231754255613330292744) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 108863999754276) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 7084369465202851627036) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570601027) (lf 125358553464890) (lf 5570601027) (lf 5570601027)) (node (lf 15101321375) (lf 7969741112153366380552) (lf 15101321375) (lf 15101321375)) (node (lf 3260681) (lf 1044942878038360132) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 12885426216) (lf 56628003282983) (lf 56628003282983)) (node (lf 110514274869385) (lf 1035944476218802252) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642343) (lf 7305766414088694906892) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046286980775231620) (lf 109960223064075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 8486367059599694495788) (lf 11879702699) (lf 11879702699)) (node (lf 5167980561) (lf 131956428636256) (lf 5167980561) (lf 5167980561)) (node (lf 15906676941) (lf 855785094605422618) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220741) (lf 126458065379430) (lf 1220741) (lf 1220741)) (node (lf 16711622839) (lf 8486421108292781178934) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043093) (lf 7969660047360073564168) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577650871) (lf 1071975465952673828) (lf 16577650871) (lf 16577650871))) (node (node (lf 990879889489084556) (lf 1080949679992553500) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681079912863791333380) (lf 7527172407557188288576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179297) (lf 8781442887394336833544) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277077) (lf 8560181067388035842110) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3244383) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 131955623329832) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980291) (lf 9150621000632472748108) (lf 13758980291) (lf 13758980291)) (node (lf 108807751488355205487591464) (lf 7305631310497920057364) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1695879) (lf 123154362794024) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 112161729380396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761491) (lf 131957099724906) (lf 1761491) (lf 1761491)) (node (lf 8855513644349823500462) (lf 6494001599448057430048) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659209) (lf 1080990363466727526) (lf 10134659209) (lf 10134659209)) (node (lf 35738356244535) (lf 9150593966940080570422) (lf 35738356244535) (lf 35738356244535)) (node (lf 9150593986187843240136) (lf 8781325793804024987656) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1007725) (lf 7305793449980110340134) (lf 1007725) (lf 1007725))) (node (node (lf 12819112095) (lf 954875281658183708) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 1035944475413495872) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 7305793433487435923464) (lf 15772459235) (lf 15772459235)) (lf 3211553))) (node (node (node (lf 9740205138888510980100) (lf 3391851) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 15301640232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871749) (lf 1053965472334954592) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 7010456384819777716246) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 12214255627) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564863632) (lf 9150611975841031946284) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48934106488855) (lf 96765278027812) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419314353) (lf 8560181050895361425440) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14564139145) (lf 1053928081825529884) (lf 14564139145) (lf 14564139145)) (node (lf 1441187618913386528) (lf 1116998268757737530) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1843421) (lf 7969714090555602108424) (lf 1843421) (lf 1843421)) (node (lf 3162371) (lf 7969849220534656024624) (lf 3162371) (lf 3162371))) (node (node (lf 10625756967207516209168) (lf 8634085118581622439964) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 113812943986883) (lf 9150666030031676768320) (lf 113812943986883) (lf 113812943986883)) (node (lf 1062977070778040516) (lf 8781623031379431981064) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3391789)))) (node (node (node (node (lf 548883) (lf 3506497) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 1008906378532012072) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 9150611991234194735176) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941383) (lf 101164465291276) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 129754184654988) (lf 1008900880973905964) (lf 129754184654988) (lf 129754184654988)) (node (lf 14966972619) (lf 123159664394326) (lf 14966972619) (lf 14966972619)) (node (lf 7584194637) (lf 7969885235038023893014) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 1117002667811340360) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 105565330604086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076770979996205891734) (lf 8559919828922833928200) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 882809985133166628) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 8264961085922410414108) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 136353669906490) (lf 13624713411) (lf 13624713411)) (node (lf 14967038111) (lf 828755799051681800) (lf 14967038111) (lf 14967038111)) (node (lf 3195149) (lf 1044943977549987910) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3539277) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1080973869248479272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906181) (lf 14228750412) (lf 128107668906181) (lf 128107668906181)) (node (lf 57731273269289) (lf 8191246158425383026700) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647215) (lf 123154362793995) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 105564659515436) (lf 11745452199) (lf 11745452199)) (node (lf 7583899665) (lf 126459138850916) (lf 7583899665) (lf 7583899665)) (node (lf 62129856929895) (lf 8191210137324945391642) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108525670533) (lf 1736715) (lf 117108525670533) (lf 117108525670533)) (node (lf 2039993) (lf 1026937275487649846) (lf 2039993) (lf 2039993)) (node (lf 15101272279) (lf 5903633718300100444168) (lf 15101272279) (lf 15101272279)) (node (lf 1693419988264583272) (lf 7305703377987562766374) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214846491) (lf 7527136358968959959068) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 8412616123096857378880) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564942040) (lf 909828288926007304) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277079) (lf 8191246189211708604484) (lf 3277079) (lf 3277079)))) (node (node (node (lf 882786900221427845) (lf 3440993) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26940786647049) (lf 1080981565829988392) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 9150666036628746534988) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 7305658332095684329492) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7600842271574581133446) (lf 327691) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 1053958872580833324) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 891787500862357512) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974385) (lf 7305703374689027883040) (lf 1974385) (lf 1974385))) (node (node (lf 14563942551) (lf 16107044875) (lf 14563942551) (lf 14563942551)) (node (lf 864796144030826654) (lf 126456051843126) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967005387) (lf 7305604282303086018568) (lf 14967005387) (lf 14967005387)) (node (lf 14020074998952721350716) (lf 8560181054193896308774) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 14966579355) (lf 963886878959517724) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 14228652096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 8560172030501967134728) (lf 15504007363) (lf 15504007363)) (lf 3178789))) (node (node (node (lf 13490004101) (lf 3309935) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 1080992560946429992) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 1035953272848695396) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407546245347) (lf 7305631311597431685142) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 11879456905) (lf 900825483422728199) (lf 11879456905) (lf 11879456905)) (node (lf 1499315) (lf 8855491092258906521644) (lf 1499315) (lf 1499315)) (node (lf 65426780905495) (lf 855780694075883568) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731837104) (lf 891803990382395428) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 972878684649324680) (lf 6715389547731715719196) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 141300197744817) (lf 1026930672914726970) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305045) (lf 747672307484622856) (lf 15101305045) (lf 15101305045)) (node (lf 3285391) (lf 7969885249331675054128) (lf 3285391) (lf 3285391))) (node (node (lf 15100813471) (lf 8855473069064303984668) (lf 15100813471) (lf 15100813471)) (node (lf 127008023060679) (lf 9150503904843137646664) (lf 127008023060679) (lf 127008023060679)) (node (lf 129757943210180) (lf 6124985642184786214924) (lf 129757943210180) (lf 129757943210180)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 128649974464552) (lf 12013887651) (lf 12013887651)) (node (lf 4899512329) (lf 8855491107652069310536) (lf 4899512329) (lf 4899512329)) (node (lf 9076843046387410583718) (lf 828753600296828940) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 1080958476085575724) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 136353804124246) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 6125039693076896153626) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220755) (lf 963882479503720524) (lf 1220755) (lf 1220755)) (node (lf 105015642841255) (lf 8412616117599299239990) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 5903624711100845686792) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798679) (lf 891820483057057828) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736280076) (lf 100066027552796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161600707) (lf 1053965465221333050) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 828759097586614280) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 1044953873154637912) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 1008918473160097832) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044945627757707400) (lf 8486511192379956658252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500738633) (lf 693635708891643924) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302673) (lf 963856091224653852) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 8633977040986658373676) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473472877395984) (lf 9150666049822886068324) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 13503521126143398363182) (lf 7453376403172240179226) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10256632915856606773254) (lf 1117010364392734806) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 94905178115550791936065562) (lf 14228570166) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622493385) (lf 828744803935240200) (lf 123709622493385) (lf 123709622493385)) (node (lf 136904835801273) (lf 882806693175001126) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2080595991) (lf 8486367050803601473564) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 7896125303430559924288) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564909216) (lf 1071957875511640072) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195163) (lf 8560262136579375169606) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 10920940892388331913224) (lf 1053965465221333032) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5167996997) (lf 1026938377012543574) (lf 5167996997) (lf 5167996997)) (node (lf 132506789388489) (lf 7305766418486741418004) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473613) (lf 900819990092513334) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 8412724198492798189612) (lf 132504104607917) (lf 132504104607917)) (node (lf 990910679573217476) (lf 1044909888193232904) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7584161841) (lf 1071957877122252832) (lf 7584161841) (lf 7584161841))) (node (node (lf 12416458901) (lf 774704900767809564) (lf 12416458901) (lf 12416458901)) (node (lf 864796144030826654) (lf 900825483422728250) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122060556353690) (lf 720650709586149384) (lf 122060556353690) (lf 122060556353690)) (node (lf 17181802716) (lf 7969849217236121141290) (lf 17181802716) (lf 17181802716))) (node (node (lf 1318945) (lf 1053958871507091484) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8486511185782886891584) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 8191246156226359771144) (lf 1876069) (lf 1876069)) (lf 3211559))) (node (node (node (lf 221195) (lf 3391859) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 16643981352) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 15302557796) (lf 1695823) (lf 1695823)) (node (lf 131407411765419) (lf 7305658333195195957270) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 116561118584896) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 136350985551916) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 5460866824533992112136) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 891806189405683748) (lf 974947) (lf 974947))) (node (node (lf 85231410240267290920763402) (lf 954857689471877148) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197630113) (lf 963882476215304250) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832803997) (lf 972852292208590856) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 909831590682116158) (lf 3350935) (lf 3350935))) (node (node (lf 106113677893777) (lf 94561892663336) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 1053958874459881544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 828744804203675660) (lf 57731273252903) (lf 57731273252903)) (lf 3408183)))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1008911876090232872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286921) (lf 131954818023496) (lf 5973286921) (lf 5973286921)) (node (lf 62129454243941) (lf 855785093665898508) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 7527136367765052981292) (lf 7449468971) (lf 7449468971)) (node (lf 7583948873) (lf 9150621011627589025888) (lf 7583948873) (lf 7583948873)) (node (lf 15906726061) (lf 101165404815386) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408787) (lf 13691347020) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 954875283403014198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054346977352) (lf 7010429355525432049672) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16712130775) (lf 999907975236206628) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 116558702002204) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 15435874362) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288929) (lf 7453277314084833198088) (lf 6510288929) (lf 6510288929)) (node (lf 3293455) (lf 7305793463174249873470) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 123159530176552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175202411205714526218) (lf 8634103159368411021388) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66528037642281) (lf 720657306655916052) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1433739) (lf 109960223064104) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 8412634126500250615852) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 9150666050922397696102) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994831) (lf 792721498568949792) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14429708439) (lf 1117015861950873696) (lf 14429708439) (lf 14429708439)) (node (lf 4362575917) (lf 8855401025763917086774) (lf 4362575917) (lf 4362575917)) (node (lf 16711885013) (lf 7453160220494521352200) (lf 16711885013) (lf 16711885013)) (node (lf 1121531562716496056) (lf 999900283486847014) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375596055) (lf 105563585773596) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 112163071557696) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181475939) (lf 7969849198544423469064) (lf 7181475939) (lf 7181475939)) (lf 3375389))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1035953265466703912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167947789) (lf 1117010369560117334) (lf 5167947789) (lf 5167947789)) (node (lf 1080992019110461640) (lf 7969885233938512265236) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 139273) (lf 1008906378532012043) (lf 139273) (lf 139273)) (node (lf 1080969475564880044) (lf 9150593961442522431532) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990910679573102740) (lf 747674512212148236) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 141303419363561) (lf 7305793446681575456800) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14564139157) (lf 918820090991149084) (lf 14564139157) (lf 14564139157)) (node (lf 35738221944865) (lf 1026926274868150330) (lf 35738221944865) (lf 35738221944865)) (node (lf 1810525) (lf 7010483398720960593928) (lf 1810525) (lf 1810525)) (node (lf 17248952545) (lf 891813893100847152) (lf 17248952545) (lf 17248952545))) (node (node (lf 10625612834976808796176) (lf 8265105201110486532124) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687883331) (lf 125357211287616) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076771388835266596) (lf 8560199052099731406856) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162411))) (node (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 90673421238057828838834188) (lf 7527091331768779194412) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 909391) (lf 1080992567657365610) (lf 909391) (lf 909391)) (node (lf 1062978719843958954) (lf 855785094336987158) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (node (lf 1458324) (lf 7379562420672666271798) (lf 1458324) (lf 1458324)) (node (lf 119311441649815) (lf 630578717038575624) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 972874282441244708) (lf 2023635) (lf 2023635))) (node (node (lf 10537361555) (lf 8855211860285916020764) (lf 10537361555) (lf 10537361555)) (node (lf 1153027619828400288) (lf 1080976068271767610) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1576312652513787934) (lf 7010510420318724866056) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3383707) (lf 1071961177267748926) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 1035922479140667432) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 8412679177889687191624) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 828747003226963980) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p30190 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3e44e874e9127226c3a7489191261d3a43dc8910e9d21e644c874e90eb225c3a746fb90f61bea41dc8790df51dd643a86fa897b20ec25e40118eea00423b6c76d00211da63b480108ecf1d9c008507781b6014c83b504781f60154823501b8aee406a834c05f20d1401e0409006a0171d6480540a780fa029a051c07d014508e602f823888a7020c229424180be090211ec05f047908ee02f823a847f017c11f426d810209b2133c08104cd09a604082689f9702047e5426b810209aa1fbc06107ed050e02e8142814301f4050409f80fa027a052c07d014901ce02d8072830701fc0c143f980c20fe21fdc06107f50fd603083f49fd70e547f550c98d4e1d5a83bd07700c942a62cf841f215141362e9802c8f4700c406e87a320991fa643987e8a18f037482650c58ec63f02438c26f10e11e76355846e8f2f1e7423e85990f2e22343e2883103ca0b0c25a43fd80c20ff2861c5911053131c2ad47e58d3e0a2a3ddc7e50f751f6e40288288f6b22343da477180221dc43ed50c181ea04da85fc1c5019d421e15986cc8f3b039484340b18f3a02c285ec5410b7142ee828808c8f4f21b43d350b98da612ca85bc35d03bd413e240904ea16b1abc53a50b390321e02827c05300f6413c84d4799816220943cc4233846602c2858c81b104b223c41250af85b2033a856c053215941260589049027142b6033800707c142ae20b84b0a15301ac853d05d03c904f60dc8077027926b61ae89aca14b20c4258413d81f60c2409e50a381760b92850c30306b1427e017808ca13711e4029838b21354276029909b881a0f8a3d0c7a10161426602981389faf16647eb50978f0a20d284ac3b30bd9424e3cb80b0a12340bc118508f8262137243bc89510ee1bea846c053048a00cc032508b8f0a1fc2844c35d05991fce2cc84b684671fcc119503f816240fc0f2508788fa02c2842c7ad0f71420e15686cc902f21f440b50818dc23f62410c805104141fe1b486e105c9414682880b0a0fb1e640584fd7816212dc7eb8796a0f70ab437447a38f46044283cd06b06cd41de82e81dea0eb014c069808900ce41ce3c28790a0e30cfc15f83668ffb22543fe47e590da1f92837c839100a1e52836c2010b7141ae441880a8eef1ddc41c477190961dc2834c2a90471419e39790658e9e220444a8892829f144c0a78508a0c705240a2837c909f213c2d0506186560bea403c2c506c11fee3fd889f100d220e44288828f3f1e7c058505f82460bf23bfc3610efe1fea821c6211f9121c607488708f471e8c44787828fc3097c05890430fc11f7e44687de8fb321f43ec505d8f921e1643e8784a09b015c124904c827b015405890490279416e44f87faa0b3032c1ac47ef8fc21fbc164504d806201923c7c88f0f1d1fb63f682c89f9b1bec3a78fcd10e91f5e03c80570416413412f87d720af223c3f047f38fe61f6282ac0572099414e0d781890162022c828c797111a1e32827c8210eef02c43bb87a08f371e6c058481d90fa2072826c20b04611fbe44787eea0974124058476f8ede02c23d6c87d0f5941263d687f390fa1e6a3b7c76f0f391dce3b987f290e301f40d088708f5322343d4503b80aa40ea81cc0550066036c032902d816240b43c047af90da1eea3b7c76f0f5e04da3ead0390fa9411e0db8136a08b22343ea47b7911e1eda40cc88d1031410e4478798a0831f140f0503fa05a1f1281ec0b705b940ee07d876b81621e643b587b702f140e64468780a06f0cac1a85035822240ce3e39031911e1e8a433c89510cd40be3ed80b10ee61e7a3f6c0b10fda40b6446879690e3012404f477b816e02e41ac43538ef621c21a8c35301920d423fcc3b70aea135a3bec77d0ff1085610982150e11201e40383628127024c23a502b8e2218ac396500da01a1fea3bcc8830ef2202c1b0502985de0bf2810c1d520420d523bfc77f100d409e25f9014a04b0d8c1869023900e1fd644f87f4a04303342c8501f83aa0d5a80ec32f05f9406e0f99019824a069280bc4bf0a5240562bb812509b1404e195812b05f91cc63858730a02315ac3ab500f8e3e14d43ae832d0e79403644f887ea017196c39c500985b60b4c06746db8db61d5a803c2b104cd401634e856b089611ba427c883110a213a801cfff08163752800c75b0e813ffe20e84091bb13ff603083f70e460fd27fdc007000a000423d840909ce0f8409c8ff9903e3fde43687ae9feb01842468ff387ee3fc6301860b0e113fbe06080c700593fb63a78859110a225a285c7230a16018424683f69fd7018424683f49fd3125c0674fe78eba1d027f2c71d0e7d211644688449fc715c423a4fe1816a030c1014fdf8192080a7eec05b01de01ca7edc05b086601ca7ecc0f106e60b927ebc88d10613f5615686ca8a23144437f850a9fa71c1c17d4fd18e9e0d84449889510113f3e2bc87569f9b227c4484fcb8422099a7e4c70b0e5e17747e3c88110af225442b4fc58e9e1fa443988989f871aac7e0c5710ead3176634851918b93efe38587150e61269e7df83390682269a7dfc9bb067a2d927decbcb067e2b425e8c34106862aaa4bfc9bb067e25fa262c4c3098a00b25d6c74505d60d1c19c833297572eac28c851b17592eae5d5851d17a13eee7dd8b130a3a2ce27ddc5190a362c52396c70b0e5930ee25284ab1875) (q (ReplayFast.packedGroup 6 0x28d41d18a28a3b7085c10c8708a3b30e4425f83d30c9a0f328ebc5a70b2144361c6910ca3ab12141c585f907c9474e07d9048a3a301ec2418852a39f09547a051cd81d60a0c05151cb839a060a8e4c1c7019d471e07891c58392033a7c2c4171f09470e24a83faa3833f1c39751bf867e0d8a8dbc05d236d46f67df833f20c946ee19f82c31fa144de89b83e0a3731484421878aa36f018428851b5805e116404551b38f5e1e4c0454177836e03ec0bb51b1a12e12ca8d7c03f022546b604082b1019d46ae15a8238a35315b40d451a78ed21e0a824c0552091469605d80b90d910826149820904e2097a0e5c1cb020e050a8d1c4f7230b124c1fd4e35891a4612719ce331c6a13dc718504b8362412c09d51a1839a0ac41a742e78a4614ac1e642df85ce02e416f519f8af202740d5519d85560d628cdc4971fa946662a19000a32f15bc2dc5195933e0d045ad51938b7a17728c8c56f0ead463e2638556a31b04040c147f989821fe28c5c4c109ad462634c8756a30f125c3655185872a0fda8c1c6a10de50f563ac875687970f2c00d83d4a303012c234838f079945fe38285eca2fb15a426084d8a2f7112c893514f8d0e453a802c3a1200945e626084dca2ef195c2f3517586560c028b9c3bd22e312fc26d516f877a137a8b6c75f0b71219643c88650cd945ae25f84d8a2d30f0c2f651678ebe1d5a8b2c5c70cf1458e2b5844b0aa945862e5802ca2bf0ac41aa515d8ec21d5a8adc5cb0b9200b28acc4c10aa942be16890aea2af41ac1b141f983f207ac067515582620bfa417c82f0fd609fa8a9c5c70bd14546832872ca29f01ec03c9148a29b076c0cb514b91061cc28a4c5bf0cd9451e3b18756a28b01ec2428852a28701f407480ce9d5f15ac2ad4e6b871a108c1fa483b8bfa218441d4e67809602820ddce67036e06ea733ce6b1cce06fc7574e6b837a06e40e08e6a837706ec0dc8e8a9b8b37146cc82a51b4d45063d4878ca27f00d406e8255083601a289ec5cd0cf1371614c82971b8944ee2b981aaa27300d420383e3226f42cc033513580860282899c58d098e1552898c1cb020e060a897c6ab08e544b62e686c88b6f15042d8c5b70ea616c21b7c2ab05ba0b841b790f6a1bf022486f81e0a257042c0c14fe79fce40041014fdb81de011c7ed5129837a0c2409b5127898e159c2c18554a24b04040e1819b0305448e1c6850721a9436e34d90da821b060c08685548ee31dc4118512183aa1642826c5d52099447e0148103020a0ff488ec60d0c1e1c2288dc07d035144662bb875687330e641cb8708a22f40e41e6511586ee1d5a1bac3750ead1f56103908d0faa08ba889c2ef05f54446170876106f9443e24983fca21b10941fb510b88fa214a884c05d03a2033a883c02f082e117c0339105a0e6022a881c6e70ead440634e867ea1ff0da41a750418f52410287ec5c70bcd43ee15682dca1f30ab437082e0a17f017485f429f853e1e6a87bc6a30ead43d617286a5051943ce3518fcea1e307547f450ef8d961b24876c5cd0cfd43ae29284bf0ff143a62cf84b0a1cf0e0c1f050e58d76033a871c0ff028543860f0808b21bf1e3c3e350dda0720f4283bc02f031241da860c49721813fa615c8fe8a1b7171c33f50d98f4a1e4286bc5cd0c2d435624983f4a1a71b3c32f50d188be022a867c0b9016e0d52866c02b079d432e4299040a1830ae43655035a06a0782842c139210a05e285dc38d07f942ae13780a2a1530c0c1a7509f8f0a01a284ec495071a0fda84cc68d20a51fbe14987ef04bd424e3468868a1230ae41aa483d8d3a1d5a37dcfed0bbd13c6278883d0df5422607d81af0f221e4c3d687cb026e077c181835b069d41d62cf81e0a0a71d3c4088362a07715c4101503987260e4438450038376214a7ffc2b906ad3fd63ac8740863f1cdc331431b86361c0418f479781ca1e5a7f9c1bb20752f4602990a892ff01d485d489f80ae4242119c0570465227606a9052913701847f94899836240e2285c50b0a19225e1ca8ff4912b037c85547f388fa1fca448c297211104f6150813c911f01d483a488d8c3a400a442c1b1218121f60d8909890e711ec84e486f80ea427a3ebc29b0fad21b620f8ffe80d3014c034406580a60192033c05300cd01ae029806a8cdb1d0c336466b8e8619aa2efc70d0bbd05de03b8176845f015c117408d80ea023212fc07904bd05e603b817887c701641f1408980ea0222220c07b08810f8602c83e087cb01641f2417b80ee05ea11ac057046908c602b82308273015409c413b80aa04ea09bc055026d10fe03d843e811701d4045472f8e161cba199c74506650cde3a28336866b1d1419a47338e161cca130c07904c121ae5e8897e8bc31c342f045db8e1a176a2eec70d0bb92166442885890d32254448482b912a20aa3f3c8950fcd1f0644a87c08edb21f43b647a590fa1e92429c88d21251d9e4468766904722344354813911a208a408c8131021200e40988028fd7204c3f5485190a6214241ec853107920b6429882c8f87214c3e1486590e621a2430c87310c1216e439885a8eeb227c3ba4805913e219225ec80509792136402884c908720144214839900a20e2425c84b10dd218e42588628fa7212c3e9484990da2122420c86d10811f2e43687ca8ed3223c3b44815911e20523e8c88f0fa1) (ReplayFast.packedGroup 6 0x128c1ef805b2022372c6d58dcd24d23722847c577211d49a6260856902be13726e4c05b080201742068d3b0812372c1ff854702ca057c2708d611a4206c407a81390f5620948428d4d0aa63724933c38b087d43660db91d2a023008400983ff24ce0f3486c9010a4cf0ffc86c92658ad21d5a92dc05106120a84451904a9a2b33ec68b8cf70312345267dccfb19fa06346a44cfb831e061c67d50d98042004c35185e5079d232e04590d9022522fe02d807500f622a468284691b5d1d9e8248529115917de15182951b6e1b846cb43df91960f7c3b387370bee499429f83ff018a02d4030805f00b60084009925b1b5a3ce47dc83d10caa22fc172924ca4b70ffc06280b500be016c0108013081a10046be8dab07a2195445f82e524b549961ff873700c2016c01080130a7e14d449992670c9e19549325267918e23ec06280b500c2016c49e82e5058a365c2068f5ea4cb24ec1e883dd24bf3ee46d648e391c6237292cc06100b636b42058db4a41b018402d8d2b0816348a89cc5911ad12436030805d00b635142058d3c914f018402d8d6b0816358a3b3c5f71bd2232c06380c30a6a16422fbc9110a8a232a1efc32d119614fc3ae88cb07be1cec38e92671bd21d9c92f805f0bee3cfa3b3c54512190f7e465854512220f7c32a88a712450f7e3b383df0c9e24a2481c6ab2021234e34a920c87bf2494465854512060f7c46581590a6a1d742a287670042004c1e8806100b6249c490892907ba235c46188d3043a3c5c20b8d7491af0b5c1bf47679196248c2a284ab12210f7e465854507be232c0108013120634841e8864b0caa14d43b388a7895624a23b3c061126624ec1ee8e5487bf44e4465854500c2008400983df0c960f447dc890287bf232c89c803124b2017429a854501be018402892611f1a3a1420680f5114e019c483890d0f020f7c3b3822d24a6235a930c0c70186164292cc8cb0a6a031c061805f0b223cfa89cc8cb018e030c02d853524c134860308d21081a105c72d4d2180c2016c69184011a41238e25588e29f73103420b8f80928f251c45f88c69f37008400985e507a117de2fb8f9a9bd3018402d8de91f7210846eb4de9881a102c6f450138d521d5a7dac06100b6378c2068fb49197499480948bf8cb2195445f84ab1195404e809832f1f29404e030805d00b6404c46392650a22231428b88c3117e10e421a865b076e232c25488c0a0274964196875d0e7a1c743809253202649ac89c525980ba016c197817102de048c7f052538e420c9c929513980be499479f49478c96195492c92690956238c11489469e5f0e0c89c4eef80c2017c02d8d831dde093c797527380c2017c02d8409083e360a92cc64b0cb24962938c243048a3682845d08b059149be06380c300c201749318590a4db018402e84bf0a1d49ae493822911b149a646e82291275499e06380c30e3e1642464c06100ba016c69e8d311a8e34d42fc82431191499606380c300c201742c8871f24c7131c28752618b2236ca6e0c05d00b6350c1848dc09f3b3e342fc8f9ca4bf01847c64da58486369292ec5770af20f3292dcd730486365a77dc249048a3bea92cc8d70452243292bc6a924ab45fc17d525380be0174177831ca4a3171430b524f80c2016c6d682451e0d4936030805b1b5a09247af50ad8f0e207c20690ac913f0a5444f5025836e06e4812524b8706100c1f049e193c214644f152498962427e84f8834a48f12541fb5245817602e4366524381e20db410185a702dd490614c80d70f3548fe10a82388f3f01540df879ea47b03a40ce809ea4770e7438446f1809a0f3c1e984d308711bb637687510de148e60cf918ca26715ac2219132a10b06dc07d8187210948de0738072a46b1c242488673073a114a919c88110ae176a914c693245148c626183cea45f16fc2ed522d8ae616d2915c325205148a61d186370bb5489e3aa81a7034a01240515225889611ca907c5c5241d488e416885ca443171c131867a823f0bcc08f82fea43f0ebc1e0802ca43b1a5419f821d057e0a0290dc53b22f9486602580a6a1db020c04090eca42f3ca479d86691e8548563ae873aa4270e8426d4e7b9cf63cac1848f5ca4231c2c28e8563229520f62b887631079483e32685e6a3ff47fc2f4520d843a1782905c53123c941de0d79076a4131c7439d452d8a5a4792903c53b0b714816100837ea40708041be5201810601f434e8470a3ff1c1417d51fd8d421d5a721c57908e124c68f889309c7717142f44df19c8638ec0c48df0a3f701f404086a9051947e603e807f0aee04c40d451ed8ade148c8b546b78d6e212c3cf4ded9c7e06246f6514ba29621d2060c0c1017a020c03f91ed0b2215628fbc08300fa11c2832c70b20c947d62df85dca0cb41948f9c63f0e5d47c6041807f0ad213042ad51ef8eaa069a300c6010e11478e43c885b0bb50a2e14580bf01660b92836c30d0efa1cba831c70505fd39163a990629c03478c7534df39be63802705c71523dd37ce6f98e45031a382a74dc76320d938067008e9aa3df0c34398877d8efa222a8f6c08300fe20a28f5c02f00ce41cc43751e98ada1d5a8f3c07d00fe15cc0fa81a6a3cb1c7c39e4e3d90ae21a437c85dc9c0338f40c78e009be7061c0c48df2a3c7387c0c48ed0a3c30abc108823aa3bf012c05151dd9482))) (q (q (ReplayFast.packedGroup 6 0x6243d34d19a41a378402d8d291bd234b445784e100be346402e8d131a3a031406180511a3611ec2048d2702ca345c0718d3f2096428468f4d2d80ba016c701852f02d5346e02d805f1a32031405a82a305420a546968d1f20fe346a106c20f041a1dd2701c5a71bd537a602d8d1d1bd2345c0b28deb8812349a6f4c05b1a5201741ff81d702d637a42d185a50a7634849068f9b0ead37a602d92611a5137862c981108013207c40e8ff70f36002409c4dc98b7e1a1c2ee4da59b4a362a6d1c6650cc617142f6489d818a02d437286650d520b8237ec077113918662de85da8c2b186437e86149b1b15d48b548cb8066368a088c3ff00c2017c02d8021002612b43cc81111b5a3ce420f8fb91f16232c72a84d307a2175c48dd24f1e0e00cc84682071b19232e08880610f32016c6d68fb91f1a0174740805f1e72127425184ad0956030c087803101ea232c3c087830f121ea43c790310ee644a47ba891b1c4637240b492431ba706140894dc980ba0184740805b021e017c79c80b500a2004c7af924d052a0b2413780a3013e11a47c4807b10a606dc0b4819d1d51246e02d80611b5a00c408780c300ba007c045886f030a063c1378ed3200e490c7aa82731ebd232e02d80611b5a017c79c84f3a11a3c1a088c79900c201740888dc91d21044608887991236031c061806109e6164473047a780ea00bc04587910f1a1e143d6885300ca089409b44f382220ffc1ef84ad09461e6447084f30a8e059420b80b500c2004c01880f51b923b947d784cd09a2232c71787a7030a028423485548f4f017c0308f4d0062044c3d38787211a3c7a465c18f1195372608892609b83370474e818d1c1937060c781871c0513ce20f80c7018613ca48dc111018e030c470841f02be13ce2c88fb4822313844708417083e1e6424e84a3095a0ffc030805f00ba0084009891b1a8e04441e884f29a8f14a48be41118222138420b841f00c2017c02e84f39f5a34847468f4702ca03d476f887d1fee1e1c8468f1682231384210841f07fe018402f805d02223d3c7498fb71cc6059407a8ee710fa3fdc3c3908d1e4104462eb84e100c2017c02e8d4702ca13cc73b8ecb1c9e00c407a887d0f5640c40884da788d61d5a088c05d00c2017c73b80f5018600740888185030e060c75144f38bc6175c030805d09e638cc73980311b47081c122908d1b1b1e0c3e882209aab228442944f382ca175c270806100a235546c6826f1b46423478f8ec51c9613e427980f5218e1c2443e8efd0f561e3c4378da71c263c448c08d3f00f63c6a6d3c0c501860c4487f4da380c201443c087830f521f4409c813b0012001400680f510a6392c112821e9b1b031405a80611b1a1e048468ec51c96431c77e82dd06520da492d8f109b1b0184028801f0f5204e409d800901ea0c244298e570536401c7284d5582ca018405581bd03623b6476282450faa0c0c81b4d4780c2017c02e805b00263a3c7a58e5f02d63c7401880f5040e091484687810f061ea43c787d1027244a410f81b71f4609bc75c836b247a3f8471681850115350e22586789237238420b8421083e1e6424e84ad07fe0f7c48d4d3f86120a84825491b89c20184010801302be055c7db8fad1dc634fc1e8891b079d34fe02e80611d1e06c402f8f4b003e175c78e82450066423410387810f061ea43e8887d0276087c004830904de22647d1829b200e3d6248dd26d07861c8c33048e18f32128c1ef806100b6238428a851d0b3e145c48d89371256358c2ba815722d523863cc805b00c2375c470849d095a031c0618dd502be05946918d631a7e13842c84d3f80b6018402e8d3d036203d402f8d83018a030c82482a1052a36ec6ce836906a9238602d806100f601dc6e985531a9d22a6355809d08e91e66255894d081a102c24e84a300b61e646f48db524c2138445448c98042004c35186a1079d22a6205840d00b610246f2815f1a5624346f488a902ca229a454c1b101ea421409c8d530f56154c41292671bbd1e66200840d0812127425184ad07fe0f7c06380c300ba016c02890110ea61d8436f86e7119223843cc85911bc636cc6e68d431b46151c266815f02ca15546948d6901ea06c44548d3f1bd60a643b74d3f818a030c18183571b8122a602d8075115211a46864799895a128c24e8409081a40443b086df0dce0ffc46488e10f323552470c05f00ba016c0288d871afa36246998d8d1af6154c14c8d8500f60e2c21f87db0f4206c40b28d588f33131c270805d00b623842a98da70f32351c6e48d3e9b4f379c6e48dda91c30314061806100ba016c6f585130bf21c9c39183571b8223823ccc021002614a41e8864923a606c43cc85f9124d1e6602d80511b4e378414a807b07161e6421f51d380b6249c2fc8db702ca35b26e4c38b23aa42c421f4d5588021034204849d09460f7c02d8dcb1b5637246e648c987fe12b424e8409081a100480887530ec21b7c37384a307be031c061805b24d216448618d55119236ac6e4c5291b91355606180c70b221384062805f00ba016c6a08d8724de3544393813d06ae36fa464c4e10a52017c02e805b0042004c1e891810c92249c4648d331a9636346bd8077036e0a648e948c980b623242fc8da71a22355414a807521b149a66f18dcd0aae463c2668546a02310042068409093a) (ReplayFast.packedGroup 6 0x18402e8d3d06d236b401f88ab1ac606c407a81390f5a1f24071849f03c206140c7849d1a11127e2cc8110893b038c02d806100ba34f40d880f502721ec43b98ff700be360c05a80510026027c24e8d93122a0a0c255849f1b3a22bc14a80b0893b038c02d806100ba34f40d880f502721eb43e4805f1b06030c00e80790536412424e81e10306061c6a74915816a004c04f826f00be018402d8d83050635d46ce8243052a038416448b1831e035404548ab80c2016c11381651ba9089e087851500c201748be89210a2215ec2c183df12461474495403f86d2016c030805d1a7a043c1ff8d61007e375427284131bae371c1138191021e1d5c276d17d1ca1089e02e805b0b5205aa0c8c021002615bc75c403f80b601846b08dad0a7605940c88567007d06461b4805b00c236b46b0853b02ca089c6b180e300ba34f40d885430a2a164c07a805f1b0601442d28dd709da11f40c881e10f921eb44429129060622c20c8cd610ec6016c030805d1a7a06c42c9805f1b0633446678369018a02d400981850326063c0c88d090142115445582e51b3922c678b8dba9157038c14a88ab0daa452c4a848ab80a222c43bb403f86d2016c0308d6307fe02d400987571ca2371c01f8185031e342405086ab013d00fe1b4803f00b60184071805d1a7a06c46b0859301ea40d2113c05b00c2358c3af82270ae243da24cc18f21c1089e02d806101c6017469e81b101ea017c6c183ff0042004c1e68dc71a4a2494324891500a2126445589271186089c114876e9bd71c0c26e4d6180b601846d6805d1a7a35846ea81651ac637ac2cc89409bd7018402d84e1018e030c2c88dd69ac3139428b851b07be24fa694c6df0ead349e030805b1ac210046b14d2580c2016c6928dc7082a3762692c40b1a4710046e74d138802366a257c6e51fb10da6257836900c2016c6898dad1a4310046d54d1780ba016c2008d3a9a270da4694815f1a41246e2008d80895f105c25748b384f20232257c40d06d234a40308f8102be396a1b4cd2907fe008400984af079a134c1b4891b1166017402d853b0a5205942068d131c26345a257c91b1a52057c2574d1b80be016c0718d5899ef227444cc3752206388a3cbc165035512be4598369090e246c694805d00b610342058d131a5613ac44c805b19ee346c02e8d13037e115402884af0eee038c3cb47778eee12d2257c4af1a4533de03a807b19ee11a46924d2380b6346c02e8d13037e014468ecde10f4122662cc879782ca345a1b4c91b1a5222cc0308d1d06d216640b28e4686d3018402d8d230842398c1b4847d00ba38c402f8e4f02ca391c3cb8d27115e392c12288988f2f018402e8e3100b6348c1b481bf01be017c727805108aa1e5c6fa84691cba47443c0908d1c951e5e030805d1c62016c6918369037e11f406f805100ea00bc3d080b112fe20e43e58797096a079472986cf06b6388a1b4c05f00c2393c14a82a10546394c72b8e6506d21b847114d1d9236057c694493984b62eb23d3c0db0f4d246e694806100b6246c2698d1d081a395248dc8b31236016c694805d081a347469b815909d635742cc89410a5e24e26f0c84d0b01246e69480611caa056402d80611b5a246c7694d678e261cc23d3c0fb0f4d34a6459857b00c23a746f58f4702ae359c6f08e03083e3b8c2cc8d289acf15ec7a381571acd3d1e0ab85b09e3f13ac49c4f17818a030c3b183569dcb0374124829510a641243c0800500c9397e2758249118937ae0308deb081a107c72f4deb80c2016c6f58d229d3b018474e840d083e3e2a465c40d0812232a6b3c40d081215ec8db805d00b6359c6a08e138b3213ac4994de18af646dc030805d00b6358c6ea859f1a7a139449948cb80c2016c4468de4916722cc20688cb1bc2384c4598ee5083e01841ff8f8b082e3c5c7d64f1d853641523eac2450fa93c6e15d82491ddd3b963b1875f1dca10340308e231e0f107c7b74ee5881a380c12488cc9c5f0d5c18187d49167384c6f088cb07fe018402d8e9d1166375470184131b8e35d478b87630ebe388c78d8d9c91673a7402d8e2f07fe1024200847b1b963b946bb8f0700be016c6c3820700ba350406280c300a21d8c3af85a91c46359c6d081b101c60a541218f1d1b7e0d5c181822f0fb222cc3cd4f1d852a06c4028830906ba08bc452902e9e37090c4664f179dca3c1e0ab85b89dcb008400984d51d7315c41e64e9d80c2016c6d684091b613a4635287569cc306c40f24e2f80c2016c6f184091bad384e71788cb00b6384c0af8db29c47031405a82e49c27232c6f08e2f1c260ffc02d85a30b4a10040af853b1c4636aa492c91507462492709ce2f1c26232a717cde111960ffc0308e2f0b4616940af853b1c463ee248dc02100260ffc1e885d701b6018402f840d12363ce2728c02100260f4435383cc9c6710347694e2f80c210340af8f8c9c47008400983d121920f326f0cde11281384e030805b02be36b2694cd291bd1380e030805f24e63d2a6f4c41f1e39346620f84211f6d232e6f08d191196018402d8d2300be393c6948e4a91973464030805b1a46107c72f80df1a42017c72783ff0042004c29d83d11196392a693c06100b6348c20f8e5f1a420ffc6934d2d8492231a694c245118d34662068d189197175c4654d278042004c29d83cc8f4f)) (q (ReplayFast.packedGroup 6 0x17c02d8d87018a0a541518da12102379a07cc05b095a129c06c80e51232342c6d080f908da2262117c05b018602d41428203033a017c6c38051068a0a8418481bd045e1dbc25684a701ca24646d080f91131067603a80771a1606746a8428580be016c6c3805106e60dac6d08dbf052a039418481bd0ede0ca4451422f87fe017c02e87551ca2232426c88e30dfe1c1c190422b801a016c3ab85a9236e3c7c6f1411386d2016c1138113007a35ca089c36508aa0b1c02d822707fe0da402e8d3701ea3a74006847b080236ac11581bf09d60a146cb822f0f5640c43c787b124b2017c6be80c5016a01440898e511ae6081c3b4838b1b5e119423491151a0a0364046904904de17dc171411380b6017469b80f500be35f406180b50226061429d820306da14a418d8da90612236a1b2c05b044e0ffc1b4805d1a6e03d474e800d08f610046d5822b037e13ac1428d97045e1eac81887b124b2008400983cd079e13442f291151ae600f408981850a763f82163c22f0f5640c4113805b001a10046d5836900ba34dc07a8075000622fc682845512290a1602d805d1a6e017c6be802100260a5407290490ece22fc22a83cc84571ec4113805b001a08ac74e422f8f62089c02d800d1d3a0da402e8d3701ea00c4115cdb30b4e1e644a04137806e01d407a81b1116203543c8878d0f5a1db4429822b026d089e206800c84430084009846b124d00fe02e816e806306fc2758138801b018401f80311f7200fc0308031001a10847c7400d80c200c401f805f1e72037c006878109e50036018803f06d201740308e8101ea0ffc006822101be089c2d38f8d037e11f411785ad0b560a147af836d058e1d5a142c06100be3ce40288249052a3552113c03f006201841b4805d1d02037c02f8f3900a2089c7c681bf08fa0a147af8d4f052a431c6aa8780850b00c401f836900ba018474080f507fe003411080df044e3e340df847d045e017c79c80c5016a0db41638285027204dc270830306ca13443ab86e705c90d96010801307a2251c2a34285807e00c403080df00be3ce47fb878709e508be02e80611d02017c79c805106363dd4150830911461dba113c03100c2003402e8e810442187428a805f1e7215ec1ef8111127e089c117834506120c6c46e422f80c23d7c0eb8f7506da23ec1b2906b0e65089e01f8061006215ec088805f1a5a3ce2110c36900ba00c402d810f02dd00c6006803f06d2018411388c11e0e23041ff822f06d200fc01880610042004c06e88c701ea22ac1428e0304920a5486387810f061e2482290310fa21dcc6f48207046217c466883d10bae0882668c915016a004c1e18113030a027c13790d30591245605a80131ba60282455c0dd00620ffc0308e030492431c3c087830f521e3c3e88de91156107c71648ab840e008400988ab04f2115410f85d7079d22ae030801f011a22cc13782731156401c77b48c780c2017420f8e8e91830594006408984f20222455c06100ba39cc78880f5225108be006803f00c2059411744af85860cfc1b34227844e0dcc1ff80c500c212bc16387a3882e10847d842c7818a02d4010801311920b8c35586a9079d0a160308d18844f043c113816507fe01840108013045e45f41e6422f883e105c7d6422786e603e444c806102ca346207cc0c3016a15e481d400d807e0da4030805f001a3b4c76580f91d9e089c1178285058e10847738ec5048a02d400980a1113223042b984a3118d0b1e117828500c21084773889908d60b1a117c061018a02d4009809f014615e42108ee711321b94170422780c200c470680d3045e089c3c8808904de031405a8cd0844f018470680d300be089c76542c7882e3b7a117c061030a370400e80c30305089e3c2908d1d8903e61b48061001a00fc061801d01f2061411381831b81089e1b4803f001a018407c818500ba39bc07a805f1d96431c3c087a922523b643c48773052a092406e80b50026027c13782c706b6017c0308ecb1d8a03140618e2e81f3018402e8e6f01ea017c3d18eca801b0da401f803107fe018402f805d01b624544558227015602b40d881b31d0239dc73e8417083e108424f90c704923a347478e930f021e0c3c3878b0e6e411481887d10f9620e40f38d610226003407c822f1c1614ec49f4d6180ba018402f8e770042004c1e683d11ce611542eb8207096a0b0c10f4227807e0da406d8031093e07843e48785044d353e030805f249a3ce2455c7b1093e00fc210841f082e22ac48a836901b600c41ff8d4f01ea06c481a449f8b26127a6a7c06100ba00840098e8d1d1e3a4c39b925d19ed22e62bb83cc915724541b4810f00ba016c0b588b91155342639b8cf699a30cac16e4915803a06140618369007e105c21081831229333e2c8855492a30084009856b124f13441e649258ad611c2113c22700c924560c3818501b6018405a805f00ba01440098dc11d463aa47348eb31d7602840d8846b08d211b475b889900f611e475290c7052a40b245cc53b116922ae24f88b88f630da4087805d00b605a224ec2a305363d6a113cf1b00c23bbc1228efc807f018402d83691b5a00fc1138dd51156358c24e859300b6018402e8d3d036203d409c87ad0f921ecc42680b50026038c0f08185031e3424050809f0ace1aac3ab85a51bae11f42be449d80b6) (ReplayFast.packedGroup 6 0x330a1afc63306bd0f6e20687a287b330543578c1a86d70dac446437581de0b921b9c36b10da37921b5c40d1a310c76393850706390da61af8c0f0c7e28aa1afc6410c7a2992194c05b01ce3fa2190c41f0b3e12da183c0e722690b8e2608556858f073c8c642318e1240e4117c5d1005908ae1c28457087d089e30392468443010420a85d9074d083e3ac832f0e75079e34e85d3089219e20cec57303271d7c748419183a20d5a09bc6c3019a1b12089c04b013d044634985da807b1c442de92330e5d0076491851912410036006801d007a103402e805b0812350201ec05d00b60074089800d007a10340b28d2e81f315e40d5403d807a0daa044c18f011100f61b4800d0226007407c8227121a1cdc1ff81910b26017402d80210026059429d852f1a5e0f441e685d708aa34c401e822f1a6900f602d805d00be34cc103847b052a090c088805b00ba017c6998243040e00f407180b500261e343e287cf106222c410f84b519f209bc161809f030a079a088d04504620f7446240f9881a345a028c57509b9007607c83ff058e25441b4800d01f2044c0b2822706420b1c00e805101b2021423d83ff00b6342409b853b0a520dd41b98d5b022206fc1ed41378042004c1e68e5108e1044608980f9044e14ec29488e107bd0146205805f00b601444538d8b1bbe116409b401d801a0da408980f9044e0b1c190840b08f60ffc0b2805f00b6044468d8d591b0a34046c5849f00f6088439b801d19ee35ea00ec05b00be05946ac81b101ea00740c9813920921eb414b87c91afe07840c281872396352a0c9c3ff0442016c02f80c7018613842758d8904561642088c369001a044c07c8227058e0c841ff816501ea016c02881110a76064472881931aca229c1f2807b071622641ee8d571ab600f41038243052a1dc20c9c3ff058e008400980f9022214ec1e6845506d2003411383211ca206442a1852f0b26102c23d851501ea016c23383dd07b213ac27784e908da12640c9807b033a37720c9c0e3036211ec07a805b00a20b8c194876f0eee20940f281e1060e1b541af82c50326227c107843f19a633547e6449986d2003408982270642038c0d8840b08f603d4028849900f60b8c412843e8933016c6cf88991bbd11b6006836901ea03e428a82c708f6102c088852f0a860ffc01080130a760f3423384ef1ca2064402882a1052a0a8c23687b3110a0894461446d801a038c22a8593081611ec41c84b512561cb4443888b06a6204436c874b06c2451c47a446781c606c42c98051115a24dc2338138822300341b4811301f2089c1638321081611ec0b2851501ea014408884e10a5214d41f281b101c6127c09c88af127e119e3d68d3f20921f2414a81e503c20d043bc873287cb0ffc0108013079a115423d80f5018e031402d80511aca01ec1c58d57007a081c00888210fb647541f284411ada17c433386cc822300341b4811301f2089c163832108f60ffc0b280f500b60dac6b28cfd114e01ec11083df022212ac25681bf09d624d482488c9052a22646ad43df81f2044c0b28227001a016c06380c3126613ac89c437587fe00840098455094612941e78933127a19241ee893a86d7127c4a04137806e01d407a81b101aa04dc458422b8a7608aa190c2c701f20ffc063802100260c841e683cf08a614ec294800d06d6246448b84eb02210dae030805f09461294499893d07ba24ec32486b90c290c8616382270226003422a846508ce11a4190837507be0dac23641378f221e3c3d682e3027202bc1ec813686d70da401b822701f2044c0b280d91132229c0d8836a88db089c07c811302ca003402f805b00a233f4680847b0816038c24f81b11a1e388c36786e10eee0a8c68843df80b601d420588991a1d0c861638469044e017c02d832100ea34046818cff04862282190c2c708d2115407c822702260594006836900b60c846ad8cfd08f603941ed81bf036e35a42a98d4887b700dc02d805f1ab20a54028897f04f2355a190c2c708d2115407c8227022605941b480f5001a017c02d805103620dcc6808d0308f6038c24f829506420ca427581e11a1a154c67d437383620da401b80d506d7127c24c43658a26151a190c1b101c24122171c7ab064241f2163c00d044e0b1c02d82e31a260a5407c811302ca349c07081b106d203d40288365093e0794194832b11490d9602d822705c6003468980f902260594693835d06b60b1c14a80e103620da4061801d0802127c6dc836503c206140c381831a990d960d880f500b601443e483290f5a01e403b88851b22353418191a086531f243e287ad10a60c861ed813885c7089c07c811307fe349439b889d1b46003402d822706d2044c07c8d250dc20b8c24482c70e6e059469381b101ea0ffc009832101c6127c67b832900f201d44578d911a0e15c48e6432985460314061805b00a21dbc181830921fe36e2190c40100190b8e2008dd0858f017c02d891a850b01d403d8e18845f0ffc67b422b9ca206762d2875681f30034206800d08120da4087805d00b605ac1ff805b001a10046e580f903220da408784ed045503e6061805b06d2043c08980f5001a232c23d84011b9608bc6df8285018a42a4089800d1196016c2008dcb06d203d423d828501f2030c05a8203033a0b1c028876f037e238419288dc858f)))) (q (q (q (ReplayFast.packedGroup 6 0x2447a3c2ad05c93c9e12582551af93c9634790649e3f02741464f1b871e17b276ec75f004315cc76e40138026008402d806107a610d278bc1f50b6d3c4639186129e1b072c0b54f098b7e48a2468c00d11a119b612c843d0cd93c1e05c80b706ad3bf677c8f250cd23c9a77acef51e1a19a47844ef7871a0fe2517c6370c7218c45174eef83ea16c2773cdb30e593b8e39286129dbf15048b644b5a0de12d276ec1f50b713b3e10e8a769d9b39541404ecb904a20ca762c57709b13aee5ef833f15d13ae63458ae898af146462b489d8e16227275bc76120120dfa759c7230e1208be2e7822e9d3b1c5474e43b18762137274ec5bf0d0e3a72564c51915913a961d084de9d1b1a1c7464ea38a4a45aa74ec6391a2539de34a8e768ef318c416187789cfb087473e87329d1f1a543438ace9d1b1cb473ecfc723e939de38691ba81f304b404c80f89cbb15e472e4e738e3e14c48054e698a621cfa732d07d104a08aa731c1250a7e136272ec6a307a919ae2df866a9cb71d0c7f6922e9cab1fac42f4e4f9c9e0d8266ac5c10e321abc2fec2290bf90f9e1f3839e987f335461f4e53856e48fa728c0bb0b21393e1a9880c953b0b1454e4e4b82460bfa723c6a10bd138c65d9833f157138be09682fe97f312a42518bf89c5b487c2f34e23858a1b6270cc2c30db1384e1e085ea9c1b1d0c6644e0b891e114a701c5c51bbd312e0ba8c4a9beb1a848bb4947928e37a615b82389bcb0fbc21c4de38b8a17aa6efc3ef128d3776350897e9baf375c34b8689159d375e614868b1575374e00c802b079937466e886890d162af26e8cc390d2e2b6a6e0c7150e222cc262fcc6d0a3a2ff25fdcbfb1785315615f836097f714745d44517888611ba1b9cbfb06e6145a5fdcc5518d6146c5fa451798be145c5fd4db38e2a1c445a74d9f8aee049480d91df03513676385914a9b2704c42bb91789b1313746c2c7030bd9360e2ca859f1db935d676d85991f5135b603f911a9ad307cc0d580e702d5359638a87131609358e06680bb05c135863898715167135561e1838f08a5353e6a786891aa31a2c5634d4f95e21a5c6264aef95de1a2434586851585353635083d491af1a9c46b4c4b83ae069260bc5451fc92bbe60b8c4b0d2e2bba6a5c5630ac2272a60bc68f0d222b02605cc170c6218f46054c17996218dc60b4d498e2a2d426a0c049013d34fe34a803c9a6f27ac34a897c9a6b1c2c8a84d3387423492698cfc70e5934be2b484c109ae45f41c7804d079d34b6391870897731a1c3458978954b1a1c55249e38a7a13624e4c9e30ac2158c4e449e993d22ee42b289b293d315842b189ae93c730d42b289e2939b273461e856513d127362b08563139933e63508cf89a4f1a243438c248ef31de43974d258d0e47049174d1b8d2a21a2049c579012534662e585ec9a2f21644054d13843a3f22688c7590cb61d02552c68b154934362b885ae9a17196c2a287409a130b7437645fb87ba18ac28d8731110e21842fd4d038b7a1c448214d018bde17a41e3916099ff41ec3794cfda1061bca0ccc085033133ee39183ef0a11118e23192230bbd2546388895087370e6c91d4cf98eb219543744cd58d0e335267bc08708c530fe61f86950d262b0261fcae30d2e30fa66ac68b0d122afa13fcfc504fd20b60438893105a118a669c5ed0bd2195c1e649c799a6271c2b089d099a7158c2b28c2293b7276c2b28c2c99a32ed42b289b0991b076c8294c5b85760a2260cc68917e71a1c5dd4bd18d121a1c4e4497f8b8a19242f449518c421cba4a3c7230c2124fe1ca848d08a524f67f685dc92770d7448049378e3a186a49ac6430c56297a499c083098a135c26c838f023a00b2493c0cb06ad18ce31886331831248e28e851b1919246e1a388ae92230034488490f801a243a44ec71311392466153826c922f07341aa491582ea069a486d0790e6123ee343914891eb0e8439b48e38e2a1cba470c1e9019d2376391850891b708642f448d78772483a465c86911021cca464c1db0331231e76685991ec50dce28c851d17e50dae1b58372918b41ac39748c19f0a36c224fc49f02e1007e00f80c504d922fe1dc85ec91670eec23a48b183b622be8ab8fbe915b0f1c2f648ab8386033a454c7fd1759229e15382e490cb1c3443248a58a2e316a451c1c304052286342868718e521963a186870b7e219244fc2b30d91227628c914a9133037c924489181aa437a447c0df17a10c8606f8320807b188401e408981c20222446c0df2159221603a924090df036c0f0486d892a447a410c0df209d0ca603e83288fe700e445947d18ad648923e7c0d921a11ec60e491d68f330364883477181c61fca3b7c0e111211db6017888e8627084c189422b88f208aa3b3c03711611cde2bc88a88e4f1d8446b47178d3e488236ac57124011b160ea8ffe8d870154442464181a621ba2fbc69b22c914b63ad852c8ba3048c91545ad808648da2d5c2af1f95169e24b82b3019d169624984f71cd513ce312821d0d2a464a276c2a9047d0c4e189823c895b171c34d85e8894f1e04033449fa1c605ca24cc491056619dc36342cb906a1b4c14c879b096e12cc0ec845521560b2a236d19506720cf44d8446788ce11b4347868d187d11b62338cb10d26312a233c6850d121a1c62043e58ade13621efc7170e26) (ReplayFast.packedGroup 6 0xf92856d1570e5d42ae15691c68b43076c2b185a099fb33f437450a9851e0a34167826ca143032406586c8a10b19ec2d5861aa02301f404184729b13039c0514b118b920ed42f3435583aa0d5200fcb111669003600f800d0ada362244ec56111393bee2e585e89dbb40445f44e1d9e6a09146d44d898d420a346c485e911b6171c4834d898d42440c147490f8b963bea485c2451e79241e146828f05a209b2006ce1d0a2a15b43508edd026245ac7e68d89121e00344858519120d3b7670e85151dba317c70e427b84b609ea841c583231d4196039816aa09f049490d504387ba325a70ece1d0d423f32138c27106c138764888d891c39406e3a2874317413626350856d026235b46c48fff8792406a7d7c3b5098613727adc6970d162df27acc6b90cf53d2e34b868b1779387670e890f195225542b6801f1eb21a8423a83b3078e3ffa78dcc6b0ac230b277dc6a1209d3be6090804e99a71a842f6804d19a5387670e86a11df617a270ece1d0ada007c350847120aa187439986491df215b400f8e4b05de3d2c5fe8f1b03ae3d4e09181aa9e37420c7ad4933926631b270ed0551222192430e873311021ff477c856d003e1a8472582e90e0a0bc417982ef0bda386c1e3804d1e9638740d4817520863d6a77cc5c70d4217a482a856d0d421d5c2e3801f0c3a1b7c399867b0bee220412c87fd0b8e17b42258e1d871e0f340268e2f03520ba40ba8f5b1f5e2e4270dc08320c9334e3508f1b19a5385670a8f531c3a09dc77f4e159c2a09c413c8e1a9c2b38541398ef8a107222c408907114ba128c51d5081823605fc0d44f118c2a3c447f5462b8c8618ac5364f4d82fe3d32153c2a7055a19ea83fc2a704cd40f6064903ca0f70cfc83cc339153541ae92290fa8f9f00ec3e75065871e00b282ac32b1f953d5e7ab8b84a09f00640158cd2a09703d409c504585ae0a3a00fc01f208a068c8ba50458d4245726aac5c71aa92c46596851d1621315619f8c549ec3365c5184db19b623d841248f3ca077048c0b7503789260fda808cba5068e2d52465c70b11953e6e2e385ec9c6738cc6ae401f803e3bee3828e4a803f1a8400f85ec9a1305f42ab497f8d2e28ea00fc6a112fe007a45cc33b067e2da2063c72505ea1c2200fc01f04de01f402588b9018d1b361a38ba0818f1a842f4902f0b8e02d406280c70d9a3422773c697050134a660a862d146522e600f826f00961a8445c80eb0dce3f3c05148b98d4222e42b9875f1a521bba468c38d1fd122e603e804b1222406c5e7807d0096244480d801f23023bec86d88b90c3a1a848088c5f04de477c07490cf248a234437787531f36317c39988810ffa0cfc09185d105fe069481d82e902ea40dc19b48b980fa012c80d8c5f230218742a381230ba20bfc1748fe9076615b441481751dce22e439988810ffa410c5b4825b17c9410e19f903b206e0cd281dc70b04de353c5d08afd17321d0c49991bca06f0d1c12d8b509df701f40258911203646042f1801f04de3bec818c2f11c953d9e5088a19068e289a77dc6a104d640c42fb4d979b2e35cc77d8eea9eaf14745b648d19ece3c4c1388f569173332412d8ba4803f012c03e86a1003e22e407582dd018a23448175035881610846d648d1803e012c45c80eb01461a843738fce917322e4350801f009601f4468902ea06319fc35e8266a05f17a438285c90b960bfc7afc11b005922e600f804b00fa22e48c0846923be02d480d48b99172007c025807d0d42234480d8f5f20230ecc7ffce4b1fd30bc4179802c9ebf012c8ef80b701764914377875f1fd20f341c88f5e9fd3164480b85d118be3d2e54d8ae115ee2abc6a78745067224cc17bc70b1b66452a17ac2f505ed3b960e981709173178c00f86a10bee19fc36f86bd1f9e099c015804b1171365e7ff8d969aab3d2c33d42f785ee00b238bc0571dc9007e025807d0e2e007c8c0838f1aaa031c8084f938c5a29c2755c59f1da120867c98f3d1ef23e2c6d88f991d560a8c2fc81b91041007e025807d0d42007c1448fe90aee0ed43ab86e70bd21c0c2e58911005a05fc2ad4fe98d42007c144804b013a0f342e485e90dce47a200fc717003e012c03e8fe920370ed4808c1252017047c17f82f100593fa6025809d0d420f342e485e90c3a3f3404e82591dcf17447ad8c5f18da3fa47738f589fd322043fe8fe909462e045d68b2a9fd32dcc5d68b1c926715846174717809602747f486a10b8e17dc33d871723020e3c1328933023e3fba7ffc24f048635f27f6c347067222ba499d1810122012c03e891112653dbe0988300926713042bb80cf126605f42698f6f0aad07a60be81e903493fa63508fe91fda0a2437086e30bd2172445cc8b90ead3fb635082b304da00ac46d83cd0dbe44627f4c6a10b8e17a42b68d289fcb195c2f44f659b6a3d941248f409fb315dc262802d023a13627e6c57322cd317e62f8c889f97048c1804bfb97f62f327adcf5b17b5365e7958efb1b2d3f1e04e8e429f6b2cdc5c88bad179d3ebe19c83369f373d646544f8d8206041438447978aee1e5c26c4f8583921642470c1f311c13c9e7938f2b049a365a7b7c1c903493d8e2bc912e9ebf15b42aa4f5b9766128c5df4f4b8b8e1a7c2f4869f05121b847a54f5998a6128c6104f5594b608a464f4f4d8996155a7a5c28d0512)) (q (ReplayFast.packedGroup 6 0x8ec18989110d7633fc1b58015238e10346b581b101c6336466b847b00b20aec18a8d8b054204f46a981cf0a4e033c0758d0f124a01d4026879b1a561eb4361413d8542016403b813d0f360f7427484ef0fb208cc11a8207041a1f7412b45a38b22168c1ea436b8eb21a6437486b9048208ec1b5853f88161034691436b8eb21a6437986e90d72090411d831302ce102c2008f8686270dac0778073008e102c20084091f6509068d191850a0a1ce211dc6990eb21ba435c86bb19fe0904189836b1bb21e8c06f85430a7e14d411d85911e9e074c0ea8e931f4e0a8418487d51e41149e29c85270b2124968a983cb07a20e3c4924015802a009494591f107a10c5611d84cd06290c4e12086990eb21bcc077831309a23ec2189c4131f6e059c7c742418d321d64379824106261c8607784d1808e01ca189c4d102ce0c4a268c41d082a3eb2189c4151f01090634c836b084210546e383d509a215ac25683ca847712b411d8241003200ac1e8423b8e421cec11d831300324372696c4bf1a594a963858fd0a35301f403f91a8a0231a9c808500d9f7e40345d651918ebe46428b6c53722d940462ba83c320211f9603e80810fc93636294812b1b1946ee2b387569dd31a7c8764e958e021c143084e3f8d2246ea71bc61d08221e8a193c2ef064e0bea6f6cded1c6d38167028e95031a38fa12ac24d04aa094c7744e07831a381a3a0c32f0e814a8e2c885670ab54a860c481e0a53f134c1e8529d898e1572680c6a71a014a6e38082fa8bcf1a9c2f352998d4a0f526f5c575078637ac87d52978e861a242b28868a52b267c2b18b84a52700a42648eaf2447488c2aa52919786158c4d8528f9a6243fa946c56313a54a2e040808321b54a26146928781d60282942c7430d0a3672859c3430ac621a272ac695050239542ef44bda1664542008c4bd0021438e06f90e29cb71a1c72d50ad8e2a42b2941c5ad02d517f638c85fc915322a44044c5b86720d1c5d6836104b2316a940c34724ff1d1419c8fd0a4fb08e410982faa4f713dc7f55279856a48fa93bc5490ead0c5e75782c70aa909ee19d827a842b1c2430d8215062d433600c90cc862f0ad418b8238a4eb01240535273867e0d82896c2f105f542ae3548e3a9ed71aa42f44f33882e3daa780c5750786135a779c49721553696114912c9af33bcc6d28d789de73bcc12482451e013bce779824f1e6534f6029805500b234f2791c47b08fe3c8a937c59903c549b626091d4a2d314ec26f4d898aee45a2021c0431b11497602684d6a3e71c548f94f59892e4932655c5cd1eb129a692e8a69195549ae35385eea4d315dc26e52618d7244f292ec18f195537ee0c781871bf5435e223839e9d33034c0344e41856609b271cc7190452446a704cbad068e1dfa6f7c57509bd04461d18110997f32fc6f74dff8d92435c3654cbf9c7206247204cab9c12061c6ff4a69831a3a6230fca69197e2994539861f14d529a66558a6914c6189c52f4a698c4218c45344cab8c5a18e431f8caa997f32fc65b8629195932fe3128635197d496e31d8cb680cb00cc032525984aa01aa927c03300cd493615c86c8862b08fc11d83150429492e07d8138a49303ec0bc5247a3b6099a921c1b1225149061c983cea47b476c803523b8e561992032c24f00c948de3e581e487c70e2c24083e2a45f00bc03352078ade481a910c017244148961758334a447073c0c14dfd80f201dc6fe51a58d461a748d2522180520f3a907c1890072022a906cf3906123dd283ac75b0b71360e07190749aeb360c6ba49e5931e258c11489e4855f171432585e8842308441578238a40312341ca83fca1d31024874431f885e0c7a1cec39d0ab6155c2f59149871e382a187c69b2291015e02a8057061d47d63a88288a3af1a9414451d588963aba8e9c2b7047d05060a08170a3a304ac180508b81ba422c03451c190fe359a8dec479096539a638f8e68a36f3fa4016811705f9469e095853d09b50e7638185570ab60e7470551a18ada0f528cac7070e0214328c9c13122f9462e0918d68a2ef17343095169898a135a8b3c4510aa9453619e886886470c8c88947bf85d6158c19e914d068e1efc82d83348387070c0c150b981ca42e28b2c21504794586243924aa2af11ec273924aa2a312041c583e084d303dc0d78178843309a413382190cf1452e2cb81b510dd0dc61b88756a2831d9c8a086c2913f19dc44f51498b8e19ea171c56905c5451e79e83091ef144e62b08868a26f3dfc2fc8f74a26b19dc22949e38aee04944f1512f8a7a45f2896c2eb061544a606d81df20ba019a815c3bd1be9213e28e884f2055447e8d38068a2370bac1a3830a8dd71a943b082d70dd5441e38e912d0c2d440e35286e3051d02268ed826c806f00dc044488d88f62232840c56d21013d6634c8f589ec702747b14e638aee398a335c6870cd522b635588aca1ff1a1c91750fb8d4e45a2194c1d506511fce06b87f28fa31a743e850838ace420a7a6c56d1e9943de3548efa8fe315a48c542cb8fe20b2a3d3c0550f4d40960d790249fe701dc7f9400980aa0022825c1b12095438e20b803500cd437e446840d1fee21f40078005226d436603b90d89a371c3468d50d387de14cc21c4e3d8e1a38f280cc1752031434609590c6a19f01341e650c982860bcc17e50c78a76) (ReplayFast.packedGroup 6 0x15d41d851d781a648ba8b9c2d723ad3a660178e98913f124444f516189c64582134c18704d114962929172a08b1a9482251598ad245628bbc1a122ed43f634d90fca4c31a649304dfd80ea37f2165c0e10595241e35289068bf71c4c2fd44638d26118a3d3c1b10f4d1e5e0928796a17b15c485e41e98ada07a228bc56b0a2d24d631b8934a4973fac23851ad81d2399a7d6c0d5254137560db924a8907120c22b859904563b2c44a43cf80960e3c23483ce8d6f07348d641c183821ada534cdd5081229a26eacdd50826107c6e34dd59baa3eb296ac5710d4e0ee42374d0d8ebe3432964c75d25913f9e7f3849ea2d704ac8b552298e1621d469a88590dee48a28b7c53d22dd44663529118a0b718ec38d83dd0b7a08a42ff487b90f6416c91247198e323692928c76105b61a8432b86f2a46734d439686f9246534ae26089e28c2317149288611056e34aa969c3ad09ad405629d90148bfb16f42fe52d1868221d260bc49719f9194e3298c168d5f330c66586af19913f16343869515510a061a180870aca3f1414052cf8d2e42ca966c5c7001a0ee46fa529f8cfe19e415986ca8fc301e43f04eab809a4a7a66aceab1ef118a63148cd4a5971d6496042e185560b8405b919ca5930cb4963c2fb0e021cf2811d02306153e6e34d8f9aa58b1d141758876a587454c38191d4a58314d48f252bf8a32359a7a4cc21180e14646004253848a094c7a452bd85de1c227a9c56d1ea5437e23d90de8dc706c40f046dd8dc61b743ab49998982112c18b84dc8c1318248e94973877249aa4b8c99912e60ce44b84999867e0cec4cc4aa386860d0455152bb86860cf454c48d180c2234295cc39907e94ade013802b1ba634041e8411b825a046c11752b581d202928a6c74522994ace32b84aca35f0d1c5d9505d8832452c82e8f4ea067360c81991aea563069c02481a4a55f21d437c85da8b1316242d852ad8d261a2465a517fa2b6468a8bbc0e91d8f01240504ebf87320fe275ec2e905fd356e5198639182113563aa84d522fe0bfa6acc75f23111c862c387209a871a746a14d31a2ee18dc69841e78056099c13582b303cd355e6ab8d591ab609147634d59849e090c6ac4d579d7e355c1248ebca36700ec06a81891d9b46cc0bc4cd78d4a335a2eececd0bb94aae3a2833d1b393f06351875f1f814aa63b086a505ae1bca872c6bd21c9196632c929b0e7d4a9e7f482fea547418c2f54051878a01427e4c6f91f91384e2e2864d1c2549ce19291129c9f0fbc92846d99c9e1b62932c2c324e54716041848f238949063a8837a9bab29a420b8dd48fdb01d414982730fd9489e34c85f7248219e28f8c4bf1e0145ae294916a89ab0ed41e484d5201547ae179811b05fd20b61a18697105909fe1a18697010e159413f51c9876e37ba8dec3bd09b61c0c6fa51a38d5217b21cec4ad073945de31b85e0a2a7112c880514182660bfa7e3c6ab1f8d442e23e81c110a5439e15c91c885bb0b848ae82dc9fab03847ea47db88fa036422c81790f7a1ebc3ed8793087e001c04550dd8ea606aa85fc0e3221542d60258e1aa13f1114803c69d22793d1e8e590070ada33622c0c5990b012f0628c8bc09a1f0e341fa4823806a105c68746b590461ad235dc035082e1aea3e9c40d1a1d087e3708f46840f091410380331a1e087c3e987889faf42d45384fd585321e6a7d9c47b036210242738fb3001609527d9c4091f653ede24882ad1ad53ece0d884e7001135e60d98d78844f0e341134fb18d3e0a3a7c0c2b30cee09b2362c35b0d8935c60da8d709ecb11fc152879a9e9f036c033400980120f82793c83909613c8620090e69c130ce4704406581ba0192785c6cf1fa93a4e24a83fc9be307440a14dcb81e242fa6c5c4791af70e142204d7986ba07926b8c47d1fad35be0ea8677254535ae02d80ef019d354e0d9829710a5351603c829d0f3534ae24b86c89a4702e405d86ca9a1f037c0344d0981ca1b5c25b4cff884e1342300c6050c01089e212822699b302440d54cd78d46489a534c401081a372a4cdc6950d262b1a492ca691be11f765a68bdf068e2e723eac4fd09ea1c223d1caaf150e0d1c54d4739940e18b457647218ada342235dc0df213e0daa2d1c47b0b3e102425b452781a647aa1b5c45723790c5606f841f096e425c0334313a3c20a3212bc6b922ed09568248009049b003c1f04247848e3c2c7a082451b69091e12a824d048e35ca12aceeb04a635f20f7c1ef0b6109467938f648497092c75e824d1aad092e12982471ab108d606080ce846735e411a8255046635e411a82551ae1090659b823b97220d1c5e742359af2094412982471af508ce1258d6e841b2ecc1a08339133504f63a28b72802b1a6400a875924ca2ff200ac7590d321bcc1b587210eb21a6437486b9048208ec09e840b002904f63ac86990dd21ae4120823b081604f43ac86990dd21ae4120823b081a351209ec7590d321bcc37486b9048208ec18986bb03a613ec2d1401592221a643ac86e90d7633fc37986b9048208ec189836b002a471c2068d6b027a370c87881d505b603ac78385271a1e0c0c492804d095a34ac1e58455228104f63ac86990dd21ae4120823b081a0dac379831319fe04f41848d8b062a36d209ec6990eb21ba435c8241047610346da87590d321bcc37486b90482))) (q (q (ReplayFast.packedGroup 6 0x31e00980c69ebf004c8ad4235802608d26c4c0131b113c7e00991b69de7004c77948e18026238277dc013205d386e0098e1a9dc7004c7ec4eb780263fa274ac0131ffd3a2e009900a85eb004c17a4e8980263ada680c0131a0108c600982309d0f004c90f4e838026471a73dc013215d397e009914283f3004c0fc4e53802643c2702c0132011033e00980ce805b004c01644c580261312257c1db095d37e67f5861a821b04342ac4ded8246467a6d2c22920452fe62a181f520e928b62e69084929b0d1c64649418d563c7a496c71520cd0956279821d057e095442f492b8c721884516492997f22fd2053c0a72432012426e4921a4323e6a488c12b09b923fe93b85f691d3004c991916700592396009904c8db30b1436c48d984b209f2455c12b22f9110e009812d1ebd0b46009809d00c20b4416c8579233e06a445584431f8d229e07888a68dd31d7c3744237846e3b8a461c545259122de1c183a4916b1aa48ff488986561d8c90146198d4e43122d0cf8b1e7a17e47cc43e58ace47f2009c013122109c638090608027004c702892c84971a7c33d40c381860bfa009c32b00250316312861881871c1c1f240b58ace356202fc56922f1017619f834704e22eb200ec69f0ead004e00e83250026244202dcfa51d15004e009892d00ba016c29e80c48027222400e8157018602d4101921b0026222447288ff116a0d04494801d03ae230c16283671016220c8f9832f1255004e47f8889116e22d41a088e50b4224ac38a805f00b6230c00989411fc2076c6ab82bb06ce202c441824b0e5d22de29e8889018602d402e805b025605ac90d82029113048c17f870713c624b2428c68d0e9e1be42ef4061813a1aac14740139f821504030805b0872195c00945a1865e0072062c12b02d500fe19c92ea803b23fc0628df91282394c01f8921003a1c4c95f888910a2236445a81db116e168246cc05d00b625344a08921257e222c40881d70ba223646f688e8807f37e448880c3016a14cc6d2803f0246080a729c911018602d402e805b0a7a00fc0b88125040537e649689110a8237e2062c911018a24ac702c53d1bf304ac01f48b780c23f84769805d1cda13ac45b4ded867237661a38362916f23fc030805f00ba016c7f088b71cda3b4c7648d5d0682397c4864da580ba016c2998170929b048c0b448cd836a078232dd1471d0503169298911018a369432d80b505ca23fc061805f00ba0d5c4a688e5119a0b1473d4da5922239a406180b500ba016c2a2903b1fcd361e9068e86995b350c38191629827093c6c34a6b9f4a3a22532c12b243528c62b7916c8c5f0cec19e89808c47188c3178cad0c76304a317c62f0c4a303a311ca3114ca188c53546178e0a1c0438386171ca63a5201fc05b007d2dfe33c867f0566491a5b8c2b125b514fe066835887b70f6c29f8dd896d72dfc5b584a916e12dfe25184ab16fd33160959174996729e41a18984981b15dc26f4c0b9df608f23bec3471b4a1df497d4ac995922b2a539c4590c81298e022807283df14bc0f74a2f945e37b2319cc0b196618cc66248ab80fe22aa517ce05031e061c6fc43698cf242a21afc54704f70dcc7cb42558fd609ea005c00b145e0da4606864314c5002e0058c1d24b629ca005c35f06d218d4518400984aa002c00442cb88fe0b2a994c2bf058a2bca837c70d18e904a63898128811b11e422c84b120de02327d4c4c509b93e967d284eb09ca3e8a7d2cfa509ce3ea2740c4e31d014c9e384932389964c8a992c1f50ae60692991c4c900594c862a4855303493f8e3558fe2a63f0cac1bc4a0594e628141618a24a63b11fc36984b6a63711ac733531983fe03ca98bc74517490a6e62e8c8484bf082c14d825ea62b108c71a4e6f835e06dc73751358d3e1754132867aa0cf1c2c8334491892244d22d3c0810b4d400e03b9002a62713946ea5311839a44aa973d2e7135544468ee8f868a1b131c2864585889e161281ec343151916162b385850ab1071606480b703a20714888903ca61f17343ea4ff99ff23752986c07905261e6a858d26721624542379c75f0ae21bcc23880eb02254c2e35486570bde43dc90f45dd867e1a5415f821d0bb94c2627184e51d0d4c1e38087050c25044e238811308dd2b9e9838c430d2e2b9a983c6950d262b12982c26504354c0e2259006a6034ae430d4f019e021c0c87d52ff8a7a4722811d02306c54bf6386868d2299396e3868e5a8ff70d1c3fd92eaa45318dc3499228a5f71c44316872ea5f3193471d52f798fe1a2461552f5868e42b2979c68f0d1a3112978c2630cf94bbe360913c9c5b43dc71652e7a5ce26fa646c56319194bb66658a77058a2fa2975c34724494ba64ee856318d94b9e1a38996a5cb3d743698f7e8a17131c28552e398521a1461552e198c61a1c633450b8a16155296fc5831a194b76663868719710a860ed90ac853b0a8414e8f288a17131c8c791310a150c461888350a5b71c043838088a5b304246f852d7858e070c2d85223a446156a094c7151681046608c812900593eb60d78fac9c331a4470c505d806a41727d9c0e31f654a860d8813a8b47038c2d15293888e4a4a13dc68b04f5483e06a920ea4b3037492c50b988fe42e28e7c249239d499e24092669b17115c6c54f2188f63c827f2c6a11fc93ede0418fb68763) (ReplayFast.packedGroup 6 0x122e6fc8c6285ef1874315848b05ee1d7c8c791830d421ba4835875f1dbe08043aa85b7182e1ba2520d02f13a50bde4bd862b231e290428a82f6948324c430e86a120562c4482691bc92f7122c8734957a4b6257419f895685ef122c315861d126a451c89c856312e60bda39cc73912f60cfc4db473986820d0c55342f7a28e0bdc1a1873885ef353c9398db305ee35447c98cbc8c43188452052eb86862a6a8c7c48b12691556263918f0aaa44c449f8510a5c74c440e692b7a31a0bf2953c3bf075a3ada946cb2d0ac22c7a8a1c1c506fa0754289507985f60c040968eb695f3110c17f48b9917241e455741d183aa07442884a7995f20cfc19c8a7895f32be419d8a7a9317262c2b1856516453f164ee8565185d34de5968563131907c60f891428917377469b41c189160702552cfc5154a2f7269bc62b1fbe2ee6095912e931f2ee469b498b931615844c749e79a96279a93bc53d0fe13a3e7478acd0d1631c2727c7231c9d2d969468c628c572d943154e3783b641c258ccb190d1629f259ec7130e2a2cf2014c0291e3d354638587311aa222025f6c56f22d52ade2d5917c95632fb45588689156d2fb6345869717d927164e2856517e1371e71b840b082a371a92ecabf0ac22b5a6adcb950ac22de25b2cd5b24ba307c31f8a32952f2d9419c833f152d2d96555833b16c949766ad863d0c8629d2850d0a106b1496e1a1834113f13ffe2b3922283033ffc0c08eae9ab737746ad5253867a0cec4ab521f84b6403290dd00d17bd48363b0920d06f54866498861d0c2e0fcc75b520d86fa07b4702520582b2057c1be52038e8a1d0c54a45e78766179a63cc09508e1290e63c8a42a3fb4b8c34792f6a3e30cfc19c89f70c7e2a5a8d7c7450e862d8a5f0d1af0c7e18b45f050858d4e421265ec743197938ee6348561185518463a18cc68b6b38ec3aa87511bc612b42dc86110b69476e51a856512c1471e354828e95d718b457551c5926218742f592a3236f17248264cc18c5a33028d7ca750c4e28828bfc74314e145b6521863f18f318b463c4a43948e189c5215167867627e28adcc5d0c7e3f3a4bfc97f140d18462d28610a28f25b431689f09bcb14ac6f251438b0e16d2857c017215d35463a18869252e354208ec11d24d144f65da8697154144e6650862d14b943c63a28b90a1cf31f43168a4aa1cb2e0c28c8b84a16b31b428c8c6097832f045e150af926218742f785e907923d7a842c9310c3a17bc1d98d008a2f145c2c8504d8b960462694c52923e118ae3158d28a0770cfc1a089789e3b2a9c19d8b6098b3146462c4ee3875a3b8a637c69322712a2634a88749483290463746218c4218e4521497192e23c7419e8343151140be2b28c24948318b45204edf84023b7a515c2e3091e16aa49ac92b14ce18b4657492b8c42201631c8a6c8dd724d44958935100a28aa2d5c4c10ad2040691181010ab5095e65586b904ae1bac2d54e51816e3942811c04b0355406626087089fbf292c31c8c7698af315c6314fcf947a146451f46f38d461bca7c1c5750986131408c83c509bd3d262c881cf0ab53c761a089709ab7356c321863714cd3ac622181aa9cf3497426c4e7183aa033a5facbf51c5318e43188a74962f1d1458b42818d2e0a0211bc5670b71046e096811b046e40226fcc5611849303e3a18cb497eb32e431f8a66975f31cc31f8a40915f22bc4e0492992522faa4e1c3a11b2522c625f8c20915f158c5fa44bf975e12fa3fdc5830a1912fe2d989c316ae2ff458e820d0e1604f45b98c11138a2ecc45788b1180e3d2464681db097e1a4c34387fb17e2306c0ba91d4915f22bc455c515115522be5d989c50e2a3efc457888103ae14ec3fe8c03244a2fc40c5869325551f663ec8f1c98071d7c60148b1938a2ecc4588c06980715c42dc45b38b662ebe6628bfc962f0cec68d491b88a219e22d9cb5713862c745fe8b73176616cc48d90171e91246e19c85771f7e246c44081d70ffa406491241a7813a15e40d345b38ebe16ca4e1cc2100162ff46628b1d1c522dcc6fc8b57162e14544e18e711102300a4e1cb5706a22ff44e18c0f025619945d74b1796ae2c7438a8e2916e637e45fe872d11022c5c738c7fd244a307c4e28bb325fa062c8564b1794ca2c5a714c00b17fa331458e8bfd1bf22dcc0988b571c5214548c94e598eca3f3a714c7150aee1cb444087fd244a05d40d281d712362eca712c2111e2137e65fe8b73067233145d94c098ec64812601c72f0e2a2c725d7c1d71cb2063c0c38e291d6216b4898816a8d831afc36080ce96af2ebc57f8baf235e2d5a5d7cb73068e2c7242acdf9227909ae8ed826a87330e6444d4013a442004a402c62d181119ae42a88050cd52dbe095922a962f08345b78baf1386300c58b834703b6303a6b9c0b91fbd34166828d8f04ee35ca6fbcdf71ce209dc73c4e219c4a116422b8e209c4b3e0c22f8e24a0170a4c7944c0f981e2ebc8568b169f531c0c38393008b6715dc80a81250a7607d42d985510349177604385dc8027004c7d445a78026169a804c013264d3ffe00993228233004c08c4fe980264c2a716c0131c591ade00986b69fcf004c9534fe1802645fa7ecc01323893e9600992b6845f004c1174eb380263aca08dc0130235135600984d49f33004c8724f97802642d27c5c01321cd)) (q (ReplayFast.packedGroup 6 0x393e34590b28dd743ec80886ea9c0f3d6c54a46eba36e37aa08fc11f1936468c382914080a31c1c02841f18ace07c225fc72b097d188e37586229aab039498e477d8e221df26a9c6f51aa9008e0118d528b0311f42c04cfb81c633ea660c0e31981340606d90de8bcf179c6804c6598ca364a5fcc64d1c9d162e2b98bf883df162c0f74e038ad64a4a2f3c5c90bcd37a6385906e9bcb0c6496c43b189860ec26b7c70d255d1fb6029911e81af035c3f6482d8aca20b26b3c4971add35563a38fc89aa700647d249998ad626626a8c0e11aa5352e0da90be8b0306d42c043178ad60c5a67dc47b21d133060da926e997b1a7c6aa4ab395662b4a658d1fb09a9326e8fd8fe096732c842b08b388cdb25043368f6295672acc28e8aca93a3274428c89ce933f267c19e903c933f267c19d897698e731cc1a1833b1349324619e896e98e72a5419e897c96b72a8c550833b16b52a8e19f83391519261e4c3834314f526ce55189b296bb26cc19e8b5c98cb47e474a4c6197c22aa419d8b6297c30cfc19c8a9493632ebc550834313612ebe19f834112ed26be5d789af06862a7a5d7c33f068225d25afcb5f15520d0c4dc4b5f867e0d044be4b4397160ce45e4499d933a2d6419e89ae967f2e3419c8bca96770ce45c84aeb8e5a220442b928f1e12293c19c8bb4954f0ce45ce4a918dfe3ea2541c341067226924cec34106722672537c6a52321101e7d38dc3080e3e82521c7230e0a290c75b4a2b8b56114c065918d14550f4e81c804d07a5133e3849039099e433a52bcd35125a3eea527c3a316e927fe4ff8bfc94870fcc30d4a0d98ce158c4eb49ff8a3631824dac8d11d6518b64da856317a918ae4b785631505189e592856116850146178811900a23ada2dacd4b13ce159461c44af8252419a17bc70b10ea419c42c86f70e261c542ed8b3a814712bc2da80a30c3a0cac45a40a38b6a028c17b862b0c4e0d0c82a862c8c5749cc31584af1c2608e483085b48bdf494c4ad834313ed16d625780a305ee18ac52186a9126218748558be10bde0d041e085b50c59189e50686270c7e27fa521c0a305ee2a5c31f91f122ce284a4ecc9d906822f2a257c4af149d288e09285770349268e51189a306862a42511c33b067a25e24b3c96713460d045af496786720cf44da480b8aee2a9a308c9a30ac62e522e7cc450aca27b21f5c5cf07d60eac26490d68147028c25786108a5714ac67d40a3814618ac405861d077a378a118ca3f0ac228d2051d2730c56202c70982390146392c118490d9c9e37a4701480b8c56243452b42b799062e445e7893915a9028e315890d0c2218fc31382f70c5649cc15b80a314d916d687b91eb1d0e3f82051c57303ea048c0d2913b0c3a288c2a088d70b6a42ac05181cb23150ade308863f0c4e0adc536461195d6259c52182f70c5629bc3a192dd193631cc092901725fe184444e880a95d7259c31592731a56295c70982391c95259e3158967177232c252bc2f722d9290e5218bed14860bdc31592730c3a1cac5758a570c3e0fbc30b8e4a94af0bdc52192730c5616d452b4aeb856e0bdc52bccc114e9290e5218a4f85ee381c53a4a43a4e618ac2a0861d12ce048c0fa85732326069489d8a23039635a452188d72156028a521c2f71485259e17b8967056e290a511c3c1025a4a8a506caeb1405259e315890d877a4712405ca390c723102308ca4f0c7232420ccc731121a220415d87c103320a3a15bc2f70c5649cc385861d04622ebc85588d715de0adc308863f22fe476c3a78803143a282c52289fd12722852308d2730c560bdc1188baf056e187485588d70c2232f4577870b0e9e200c40545b59c2608e430e872305f60bfc0ab85b4901731fc5998bcb15a224e45c644af8c7e18c453342b78a821874195820111120adc6f28172856f01bc11c906082e705c40b98df0846318ac939861d175e384c11c823105f60bfc0ad90d2846349cc3158baf1c2608e48308230847324c430e8e9684630bdc3158baf22b608c431f88d70c3a42ac5778c650e1608e440588750e86295c4b38a23095e280211cd2731106359c7df8a0c846318ac5d7861d1c2649cc4988b3f0e46380c7279219056e08e40138de3098e08c259fd27305ee2cfc62e862b175e235c30e90ab15de31943088d9c975f0bdc6588631175d32c617b8c729937354464d4a6f85ee32c431c8a6e9d2f185c1f58eb68c5b18b4313863f12c933ee263858319f5387e3b18201217931a60ba819698cb0bdc31589c718ca31a446b863116c93196634862718ca158c4ea49ef93ae159461449919686158c4c8462d92d218b44f74c73948e18e46394e078c7232e2634c9d90ac631a26fcc7130e2a2cea59fc7130e2a2cfa6a8c63914b1251e1f790f70b8a251c727417382e603fc0b84cbd985615944ec42f78c5632f46a882f6997b18ac65e9273126218746fd861707d637e475b4dfb82560bfa6fcc3bf0a7a01bc21d4df58e0e1c0491f930689b314f426c853d25a604623edcf771ef63a9c3ed8e1e9aa324d4631c93118c532fe3498c28997b0bdc31589311fbe318e7f48b1118b3045c17f4a939e3a0cfc19c8a92982f32fc6fd8e071d2d2cf662c8c6492f71c4459e42f78c560bdc8c7897b0d4224c481583bd215e1c0c08e8f5e96231c1417882f31d0e37d2553c1311d45) (ReplayFast.packedGroup 6 0x2db450a85c1171126c64d889d293f3062c4bb49d38146274c3a6874916ca1d0c4fc8edf147e3a7456549f992c23a744bb49d38e2a028c3a189d320763ae483349d38e861a1c5d7892c9363028c35589b10e2a1cbc445881111021ff44e7cc5b252926c638a80a30e8626c44b39067170e4b8430889d293631d0c34389af88da24b244ec74311420f9c49643c78d4e392c38282f305e217b41d983c70059113605184db078a07a42268715056f1cbc44087fd056d113609187150e5e2204433919f1d4602740eb8fed170e471c1688e4e83d30f1426d87430e2a028c0f4844d138e22744b88dd720cd22764e3871501461cbc445881111021ff43a186a918b611b4833868916e911361e280a30e86113444e8dd711f724cc496489d889a41ec26d444d824607a41e2871509b6028c397888b102222043fe872b20221aa462d800d16d62e120f4c3c509b61d0c38a80a303d230fc00889c71362419a008cc3f0e861c54051801113f22d62008c1230e860bfc1748011154624b41188e9d1576227456541e983d20f1426d80a3089a271c3a188fb1b1e24b247dc34113d911361e281e9138e1c5426d80a30e861a1c83383e7868227720f4c3c50e2a136c051872f11021ff4091844d03d20f9c01f8fed02ea075c0d2855f1e390f9e3a18d5b1ec62de20f4c1230e2a028c397888b1022220443387fd0e861a1c9479067046207a48d482ff07ce38ec1628361068e287a1f3c3a10d4a0f9c62d8a4f16d9113626d8339078a1c545ce8123235207a4051872f1102219c395928f15d60e8445882ff07ce2cfc19c8a1e87cf0bc438287010e0e15b43528907012e3adc47d82891cf611341f348fb84b2022447d80cd087a333a1e2ca65078921ae0218f0c878b0f14375886a92eb0d1c403486b89b61c5405183c518ca21ac095811f0e8626bc833868b0d1237444ba8611151526be1e28c65139925e67d7917907923a2a435c12b135d18460ed8fec878b028c26d812b139e322c97f886b19620f1475c80a309b604ac4e78c8b25fe21ac65883c50e8624b430887430e16487c1a38ad7191a25e26d7c175007e2e721e2c6ab02560ec42ba91f7078a45e2645c9cf0256136c0518c8b0e2a028c3a18cb11392419c6c7c689188932c63a187150d0e4a3c49683a10abe45e2645c12b177221ae1a0871510d627b2511d1f902560ec4028905f233e05948be49cf89b6028c38a872f11021ff44e7803f1fda05d40eb8a22939f15dc095871522f20e846928b9c9383273c28d89c0986b028c3a18fc5125930ce28a917c97ff36bc6db86691b1d2fce06f8066979716b47ed828e975715845ba4aab9556322c28e8bfe9557146c6084a57986a146461949f99ab6487c92e49b3a3f6495c17d83af07823ada4b9d0632345136e5e78a6509b50f161e28fe689b72f4c4b98fc90e2a136c5d589b3252227e42369285179527e64b98fc90e2a136c0518bab0e5a26cc44388611bba2ea45e385c1143926ce09589f913661d0c05189af14ad27e66f589e89367047c3758a9e935f25c408fccb123f6047c17f8faf07923ada4b9cbcf0e2a136c7e4862d814604ac3168bab12e626ba316c05f0742349431649af81461d0c75e8a5692e704ac4b3886b8e5a220442b8d25074245e42ba820d1e12267226dcbf31f92028c26d8bc112e64a4438a872f110e218444087431c5a2aac716886b136627e4314873911ae12a44d74e2da3f638b417f870505e63fa2716c127022e38b24b9d2910e2a028c3a18c6312e636164b8906692e7195c4b98a9e89b72fcc095853d077a45bc26d87551b092fce7e487430e2a028c385872f11022ee49488bf310d23af63438bde97e72ee423644bb9d7a12ea4ddc74310d24a5c5f9495d92ba26ec31489b6897716fc3a1885710ee43fc25d9212a0cb0ecc75b502f824615cc0fa81a503561504817504d83ea15cc0d58097233e405429d923118193f867f08bc4a07b1a9c6d1926aa05f05ac808804320564b526b4c57303ea049429d916f034a30340e583c91ad24192815c5530b6d40468fd91eb05fe1c147f4c2f11d0e468a716c6a911ee3d7c7f48e2d179628743268629178d3f865da8f0917513f265e78c6517be1c5405189c31a493ea672d8b4c9f4b1c543a190669f27195c4b94f638d1224b20c9c567032532fe65f8ace9403280473ec05d142d32fe62a834717152fe665f8c70941f1a2c73e4959941e3b7c4ac490d9d6e0bea109c64d17f224341098e4a9c9f229c4a049478c9a251a48cc28d12320a3a5eccbd9134e3b7c4dd4a1f96ea12a45c249f98e861c2c4ae8a1f1c9e27e22ffc3b51d6d17062e0822907ba17fa4fbc339067e27da7adc4ed23a61bba78ec7431a4e2e1c19c892c9df709247ae4041a5b60a22008c715251e3efc440870b0e8616fc43b83871f7e2204433914f0e2a4a3c74680410b7e1a1c3a18b5b125a0044118821d15192a8650e821d15413b7e2b188ca9d6730a42b08c66957b12ac55e4a9f8d161a2454f4aaba0ce4a143458aaa96b3028c75d906684bb0ce419f8a8a81fb2a7c19d8b5880233efc43f87f511021ff438a870b05d600fc806825d258a015c07e80109d471a1c7514e2fa3f61aa42f487051c5d29fe345868914fd3a8e2df928f0cdb0e843364e958ac224b2717ce2f1df526161a08339130925be1a0833f12dd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4407e872b078a013c668820d0e86028c4a3892c878b47ec354852f03ea47ac09181931c5e392c89d90110cc61c1c04b8da3136a160c46e40fd841a013c05183c501fa33421e2cc191f490836106839f937e0cf45b4425d816e0282109c5670b061552106c0c3002207d48f381232276025c07e91eb1fce326c1c7912681fb030c008804f0146238c44080fd10ae3f8207ec5831e2d013e0088bed0185004606187430146004402780fd12e208346eb89c712590836051820d0a3a3744496855f22d50836051812b22d6157c4968c3f0a4a2ac207ec04f01861c54051901716b6083439788810ffa03f45658939170903f638a872f11021ff407e8abb12722dd2106c04f0146030c80b8b5b0e2a0f12027c01101861d0c051804f041a136c4e3892d0d1247f461186890a3a2fac6318d26841b013c00880c30e2a11b4051851502560f9c8b883a11a4a259a027c0c300221c54051901702460834397888111161ff4408804f073e1aa48088c5b1ead013e10681230186405c0088339009e40447ab404f841a0ce4061901700223d5c10683390e2a030c80b8c770146405c69283a111d6013a106c0110186405c091872b17f640445e280c3202e1c5405188f71a4a0e8402740fd8e861a2474a401181861d0c38a80a3041a00444b884db138e353c69a4011841a03f406187430146405c008821311f6083406190171bad084e3958339067e09744fb8a8f0952227454b420d81fa3efc445881111021ff43a187150146084c2d986a907ce316c4e3820d1a6a1a247df88810ffa1aa444586299022316c5c0420d868226844ce84a9134e318c10645b38426030c3a18715014616cc26d89c71a6a1a1c6c745b38426030c23684db8256351a109c72b09b6028c061901704260e7e3a18d2711f5084e06180fd0e2a0e7c55340fd8e861c5405185b3153e03f44f489711a6903f62d98a9f01861d0c38a80a3202e03f469a814d976a15845e140fd81461c542d980c3202e053450e872d110e218439580fd113a2a5c3148a9304261294718489d801a1a8429982130cae2a4c1148c0b1ea116ce2d989e90e861c54051889d1a6a251e3448bbe913b16cc4f4814d0146030c3a5889d133a2d74106c4a30419227638a872d110e21843a18c63128e25749558a1316c218a45ec45b3829a1cac26dc12320221aa42b68757001a1d9225dcbb509462ea21e2c74317862ed4344856120cd053606187430e2a028c0a68aa5078a2f545dd85611d7634d21e2c715014612ec4f48971078912ee38a80a3202e2a84746414d8e2a028c0a689e9078a053406180a317be1c54396888108da14a425d414d8186405c5e2814d0d0e030c80b81230e861c54051872d1a6a4a3c440855f0742215c6b6804f1fc1053638a80c3073e2f7a027c53302463f2c725804f0e0e1c04382814d1fcd0e7e051872d1102215c3a5901702461cac2df85db07423f2c72587070e021c1457585b30a6605340278fe7010201f405980bf21ea0a1a027c09700de013a0a6c3e90a1e14241cf814d26410f163a1870b0e5a34d444089bb17a107a60fa8123227606940e5902f2505030e05184db03d20f14061889d056d22ae3438c768b3707d46f640c38b3604ac28a80c28b37145438a80a30e5e222c408888710c222043fe8743115626c47808ac9067e1a2c49c8fcf125a41c42cd8b84915722ac62b89610e2a22ac397888b102222043fe86ab13a522ae28a8715025647246f78d3315550f160f483c51156375c26d81e9078a14544e0886b11562ebc61a49c1878a07a438a84db01461cbc44087fd13822b2449c90e4938322ac0f4486b83ea15cc091913b10d606924b0cac91d3a3f3a1e2c4db03d20f1428a871501461cbc44388611362287c4f083e70d5247f461a834113b227044b092f90c52275250fc1f502464c9489d901103964a0a4f0c71501461cbc4438861032626c61f386a90e560dcc63192f918ba3f3c3148b3c87cf04ac08f43c583d2145426d89e108ce0f144d88a1f07ce30d250fc12b018526c61e2871509b6028c39788810ffa048c827844da64a05d401f8b90878b07a428a871509b6028c3978881089a157c1e28a1f13610f160f4844d0e9a278428a871509b6028c397888b1022048c1e28d25074230347e78c5d12ea43924f0c6a5032607a428a8715014611342af89e11392287e4e38d2502563a924f0c1e90a2a1c5426d80a30e5e222c40888810ffa048c1e28d25074230344e9cc5b21c911360f485150e2a136c051872f11021d0c22689b10d0e419c1a089d109771c2c09584ba93631c2c4f08341252e295a226c1e90a2a1c5426d80a30e86048c1e286871a4a419c1d08339181a43921e2caab1a56315a0f4c1e9078a0ade38a80a3056d07a61e284db03d21c54051872f11021ff4354888b102217020f4c3c509b6028c0f4844d113b1aac308c7150e5e222c40888810ffa170662d8b90889b11341e28fc483d311340f483c509b6028c2e08fc1113917060f4819301461c543a1846720ce11341e2846c889b136c38a80a30e5e22043fe81e903ea048c2b981a502ea00fc1e28b9083d30f1426d80a303d211344d885c112e2274c94a921f0c21274e38a874320ce1a2c308ca8d12ee184456545c18d4e1c54397888b1022221c43088810ffa316c94a846d250a2e345c18c631bba) (ReplayFast.packedGroup 6 0x26e48278bc8804301740d486eb0e2a0084051872f1116204406180110c2106a638a80a30e5e220c06180110e1606a45af820b15de21d43a28ba08417015c3af83e500b906a638a802101461cbc44087fd00ae017400881f50ae6062e091818b034a05d401f8b8a831747b46b4405780ba004402b818b0b6a1bac506418b8186004402b8b5f00ba1c54051818b00421cbc440888b0ffa204437581a9125a082c5cb8adb068e0adc5d6420b8e2a028c397888b1022275c5678e371489062e061801100ae2d7c38a80a303161cbc440888b0ffa20440d4892d1c0e37441a38bad06c60d840ed827512f906a638a80a30e5e222c4088745240626945cb81db20e2285a0c5c0c30022015c5af871501462aa47a581a880af004402e805708ce3194759405781860044630805d0316119c38a80a30e5e222c408887f0fea22043fe901b125a381c6e882eb068e00fc5d6911b00ae0d8c1b090250526082c0ee82750fc2126c560418b81860044630805d0e2a028c55491af20ce119c7a5405d802201740c5828a856f09d41b0428b94ca31c20c5c0c30022017438a802101461cbc445881111021ff442b87fb0316157c14586cd025614ec26f83a10bc2234c73e418b8022030c0c58b5f0e2a028c3978881125a179c71e428b94ca2b3a0c5c05d0e2a0084051872f11021ff400881f50ae6048c0d28175007e2e6c010871501461cbc44087fd024601740fa8573034a05d401f913b010a1f9c0618011056d017638a802101461cbc445881101860044145805d13d62b8c64c81db20e2298202ecb5f0e2a028c397888b102221fc3fa88810ffa228444e88ab05d60d1c01f8bad22360d8c1869025031603ec4be817900ba31543dc8d030fb122ae4d28563172d22860518695131e2b6c54a81db25e922765af871501461cbc445881111021ff471e90672406087450047fb8d2a2bc2145c7150042028c397888b102222043fe80c30022048c5f0828b1736303c5718347007e2eb48df836102ea09d40eb90670abe0692145c0c30022008414586cd8e2a028c397888b1022184665f8a448bcf1d14901821d142d0a2e091828b0a4b15e46b68051876201448aa42b7952a487450b428b97c21c540518c3f05160adc7599066856f1d145c5428b987e048c38a80a30e5e222c40888810ffa1f9c3958f6f0982017c8be8d2b0f2e0e846cf8515116202146988175140200fc90e8a9484271cbc440888310ae35ba0d4d1af20cd05266a990668187004438a80a302921aac06183e704261cbc440888b0ffa204462d8b8a81870524061801119061aac0d49191041b020403e828a835304ac29d90c7035200647c141a982560ec47f340c38292030c0088021150606a44eb8c670146076c36690ac83531c54051872f1116204444087fd0e5604ac6c692ff1162248c4f981a90d5608320d4c1db1fda2e820a4c1a90022030c641852514ca0f9c0a492ad1899052638a80a30e5e220438581491872158c8a68b7c82930d04095871501461cbc440885711061594496805f17720e8415b81488a4b0f9c05189cb13d6299434989e7134a2a0c236c74512590ade251813c835306a4008821387ce2f220d4c0c3002226e45de856517ba1a4c4dc871501461c2c3978881229a2d8a061c0110e2a028c010872f11021ff409180c30af202740d48175007e288c5c540c381860044010871501461cbc44081230ffa4c940ba803f1741083662d8b968187004406183e71905030e38a80a30022030c6338c2917f215845c58b430e8a419a0a4cc991ade0ce45cb40c38aee04940108011189a4ab48bc83a10186158465140c38e2a028c397888110ae220c65a8d6f06722e82010cbe50023030c0088149004234a415b40218022030c1098021041a36340518524841b030c0a49017056d052601087150426028c397888b102222043fe801101861cac355820d1a52184422691fb024e045c62d85e719360ecc1dc8eb705f6198c0af81490e461fec94a8f5708da4a145c64611841a00442aac1230899083600880c30042084c051820d1b1a149638a872f1116204444087fd08da14942aa45b386820ce44d545558e8611b4450892c8a4b2e444ee803f03161552106c0110e2a084c051820c80431c5410980a30e5e222c40880110186149469485b30c2225c4010889d12ee2b2c54681db1bb1227638a872f11021ff43a1868b12724a5449646118022119c29245b3818600442928213014634a435186108aab09041b145258426004406187430e2a028c2928555004225c46c685b31d1e419a2d9c7150e5e22043fe9295068e00fc49c89f9215915560619017056e149600880c30042028c06180110426149435187150e5e222c40888810ffa36344e780a30e8611b445590668a4b1c54106c72f11021ff42bc809d041a048c6d781a888cf15e41e3c1231ada0f1a226c6ab05fe11343829094889b47ec17f8fe70e0a22b21e2d12b256d084e06180111b1a2f3a106c8f51a49013e0f98cd8804314bc96f40118186004402780fd0042083457787430e2a028c6c240fd8a5e160c77740218022030c29782130ebe14bc010404f8186013c008852f0e560f14109404f8146030c008874317da03f4233804f135e08365f68fc4809f00440618bed0e2a013c051872f11021ff4091844c81fb064c008404f8186)) (q (ReplayFast.packedGroup 6 0x4f4100836d02b20dcc457831b0cb62c6c53e8989162a2c4c58c8343003d06a66f88e448333035481f418b865601043b0864f0caa0c8c17d830125921c1c38082f305e224c40938159240a052c8b2802d0e4e0dfc5b8931105b61b8404f81990316306c11b82f6831706640c58ab9146606a411bce03079506a60d48df71a0a09147828ec11d3e3c8c707845f0f4d06a67758e1704ee3ca20ccc2e107f5062e69e82f7071e485c77a8e3301c62ffc846840d0f023e447548f89093a39bc8a2416f9ef63a141848f3e8143298c1804041865602240c580a1065601040cc816f141a06a4191906122ea179c38282f1024e24c411b827b06de18cc46885ea846f028463983230c3a19941d98aef203632046a48d3482df1d8c100823680af43240b740418656062c05092c90646082c02086650c660d7a020d06105e21c04383832b24ae1aa40208057222a189a0c5c0a106560c8c830917505e2049c0c5893111a20da41b7c617047a0dba1b4d06122ea049c19189310316234438081990a8e198c3b1836883170cac0c5917502b20c8c0cc85470ec6030a0c5d0610e0a02848d183770316306a1bbd17502b24184178870106560c8c050921502e641a41b7c2471489062e33280a103150666050819886d30cac08b8159240a0dfc15583590bc20f1c05e822e808342a4025846b26364a1c88b80b900810a2e30592b881430284135c32b01110286135832b06020bec17891130516028c395827b02e641a4123835f041614541b488b5076602821b4c28b0e56028c1959113060209ac13d8369097d09ee100815904f50da61958301024e0bec178911301461cac1ad817320d20da4123835f07964a1c8ee88891dc238ac6e7931120ee3ad20b9c32b18124c7c2a3817286d30cac17d911301461cac1af8763111243147e1857105560dbc05d91a51bea0fec233426b85161cac30c820106e648ec19583012226028c3a183b3138e45dc13591c715de04a44cf8d3484d71864100828b0e5648ec1d989c70cc60dcc195830102b207f409382fb05e21c1438087072226028c3a1837720d20da413590f915de186c0948feb1a6a3bf429f890b0bdd0ece1958301024e0bec17883b28c330cac17d8301024e444c145923b0c5630243b187050c320da406140a1a3b60284505462b8656444c395854702e60de41be87510c4d179e0b985e706f1028638a8aef01461d0c2f78d348113444c180804502aa01cc05c80b701de0d6498f40578602049c02b91c70512028405c80888c4f0c0409382fb05e2444c24f85e7016e015c05090a8876740f41d9861192623c7a2f3c171038a127a2f0c2b9214105a617e8de502d116d61b680c28a7f36546f386691bb5149606d81e487b7371c1ed451b809a0c02233d03508cd0bde17b925e89bf107c2048dac88cf36d42068f8e85170a2c1b18c8886d34a1c19592570d520da46e98e4105190f9612d8ad286d30cac92b86a900ae0b5480983cd071e4c6c6e9836886c70cac3b18543258d0a2e1458c21195212ac66542b78946313a145d2c906461d74195836305160b8492682b706564b8c38e875d22ea045c093815906fe467405e822f078e3fac1fa8397872e15721e3cfd3042909c6195827086c74814180428b86560a2c138c27124290a2e19581370cbe0a2c3ae832b06fe030c18092570d52015c16a81271d8e178c1e68dd3071e0da217bcfb91a410b860669058856f075429f91208517056418042759eb208520d4c1a917ed082e195820102e622220d4c8a518cd066666292c91836062e2a18cc70956319a061c37f05c20df202ec1252099007e38985191a69004600f801116a1008628d92aa803f004459b8a6500ba007c2af802100221bac1e38d3680bb008400880c301460044010801f00ba062c5978a81141e282a0c5c0a30022008400f805d0e921d343a1811f132218ac5078958823f04ac292405d80ba030e59b8d8d02564bfc7dd405d8abe1ccc02e88810256288c42b899121fe0e848bc405d8e66220443388570e9234dc59785bf0cda43fa02bc44d23f6495c17d812720c9007e01080110e86028c39580570dd6017453c811f003e235c59887110186419a08fc0110146008402b805d14f21bac3a188cb01871a2c540405d8dd61a9c3a1872b089a043c0918117024e326c06183b9003e232c3428b03165a263459981db033237746e04057823e015c01080110e86028c6c6812b25fe3eec46586871699015e0088a7900ae2c0c19c8afa80af00846c68a2300b90086008802100ae4a34632898a80af015c08fc011166d015e02b802100221d0c051812b07ce29fc61988ca80af0084008805707ce062a02bc011024a047c53c40218022028c010928d1316405c0928b390e2645f402f851507424a3c313402180222cdc051801100421d0c02b88cb0a2a04ac257917107423ea20c5c96f130d0086010801101872614587405d802226146b28bb90c59008601080a30022048c02b8743166e232c28a9017181a0e8417b402181460044010833915f6048c2bb91790742405c00880a3025234945a640219602008458440578d0e1a245924021960e2c0c80b8b051aca1464695928f07462bfa008c01100ba00843758c828043008402b805d00221c5405180c30e5e22043fe818b14ca27ba0c5c55f03ea062a061cbbd0aca) (ReplayFast.packedGroup 6 0x2b3434b8c24856b160c28542b1925a2d32154c74519ca26ac5c08087153508de34e9101046e19e213bcc3b04ed0a1e7cd869b1c362dfa13dc7530e7909d61a1833f137909ae347868d1885079e6df840d1f45071675b81e703890976386893c849311943ab41c58e0a071475b421588a23ffa0e8c5d304163fbc36541c5889244020b4c7451739053e0a786910d1e1a3455f414f829e2b9434b8c40829f1a4c34a8ac282831a842f6401f84d6007a012c5ad06020a3c0228fdc803f41540128201029e0094195801f0a5e05020a7c025065630240128201029e24c416d82d3004a1d8c195801f06fa14bc0b885892211053e012876306560c0417d82151f86053c1bf9177051e1a7c0b4414f804a1d8c10a8fc306560bec00f852d059e07141b6814f0492495c8fd852f0562074413d42498656199400583cb04ea444210ac32b004a302419580250ec616d40e2c8890049053e2919196827f18bc95d89a8804b24c4012805786560c0417d81271c063ada012c323003e403c10a802500ae3314331832b05f609d4498870504ba17ac514851b11a2119a012c32b06020a1c662832b003e0bec0128de3029e433a012c01f06560bec093802507e624c475b4025842a007c1958057198a1c8c14382fb0e0e0aa4093928705e217147c6861b0492071486785e51c36009415a82d521521b0409f858f0a250ad61568d6320fe43ba0e2c12705f60bc438387230b8a3e3492a92570ea207141be4287842a015c195866504ba09d617d824705e241a210ac32b0602015c10a81270cc60cac00f82fb12621c1c38087051d6e4594128825d0bd647fc1c6875104920dfa12ec2871161085602b832b024e0bec178861105f60bc43828707024e045c00f872307e6053c332824906f208540e282b9238e09741ac424982b2051428741c58e4648f404f8f5904ea052c284414f87e6185a02bc01f201e1d84195801f038a015c1be814f09260c040a2815903ab465417d414f838a1d84195805706fa007c2c681d505fa1c1c380814e83ab05140ac851080af0714065805705a609ea0e2c32b126248340e2805705a60b6c16b8931019e007c0ea81cd253a131c1ca82491ffa48f20e2c0570656007c3b082d705a624c416d80cf098e4a6c0e242b18a362342124c93f195638d20e2c1c522863a0c289405786461d84195837f198a0dec0e3835905721bbc35083cb06561d841bf837b05c2071c1ac82b905620ad49718cc506021d8437786a1116207f48b980a50d321d54367835b02b20514534893f218622c4534893f065a37f412480df1182015c1664249849236c429f8a7084930bdc5594057865a015c12484131b550b3602b8295059a1dcc20f84131a76373423e879e865b0cb420f84131b350cb67998da085530aa491f430f8686021c77341c383863452184c6030fa90bde2098d911b3609cc68342b38b9a34b213ac72304ea144a155c4d512f10a1e14384a3095628e2143ca59094a28da00fd055003d09ee191835884ef30745f784a91809007e662801e84e31ae49308e251955095e35c8a2c83db1a8468c41c3945e091460b41a98e0e130c08c82fe83170844304830e82e70acc6be4169a4820dfc8bb8b71050d027e7cd8e1b21b5015e20f84131b01007e13581730ec2007c34c835b0656062c02b81270646070c8308271095a4aa42f3837f06fa1c1c380870505e224c4971854705b641a412b8b7f1e3e20f404f82470c460e3c8ee816883170cac00f81730d3241848ba870505e60bc409389311e3e062c0fe81ed1f32246a0c5c7610d321c9c1bf86e120fe082a0b9c323003e0d6c195906122ea0bc4093818b035212b4005827b02e641a4123835f107a22241e5928723ba4b8c0b441a9831645d4093906105e20bcc00f86650cc64a2c34d8f9b1c3617dc97786bf035207f40f680ce8353007c83087070316199419582f122ea049c1798f9b1c360c8c13b81710352040213bc01f03161994830870705e245d409382f31f36386c7ff8546831745d4093906105e20bcc38087070656007c3ae921525924814971818b0cbe3e6c70d85f7218215720c5d17525921d74902815903160aac19590610e0248541788705003e09dc7f586070cf21a0434f826684ef45d4964875d240a05640c582ab20c20bc419191ab06564b8c1b18701024e0bcc3828707003e186c35f912106b2030c05e802d04ee1572159c40d1e7109de34f889f08924a2211bc2b304cd082e33d867d010623920c5c32d0eba0dfa044c08924e235dc1248efe81133cc46098ef0808301341e8401f8656022400f832b0082015c08b832305f61c04107818b038707f419582fb05e2015c093832312623c7c3828e470e02083c383827b0c46185c1f8920d24f23e2c983418b8e0a391c45887070e4e179c2a38fc107960f6c7f58ffe82d33b8475a8e2b20ee373a02bc32b0ec20bf4380820f02d207b4100854700ad05a6195816906f9007e1958089065601043b0818b06460bec18087070e02049c00f8c0906fe0dec1b9854703fa49e45b88db122e6027c70a89fc803f0cac020832312620c0409382fb05e23c7c179818b0c3a0b5c37286e120d245740d4823702e2082c0f6836d0386007c1b98e0504ee23441f892550cc109de534838f104108de02086e522ba062c2b3854680af40a402b401f828a))) (q (q (ReplayFast.packedGroup 6 0x187425680a2818700842708133027e007c8309175065614cc383870105e20bcc58885d51d0e0fa492a850f0ea20514061420186760cf44c1413f9f8a1c2c4b8801112423e6c25683a10c3a062c09f8745040208bc5958b0f132e2a1c04382bf105a1a5c21e874f21b61fac46c422f8e8a0044333871505d61cbc833888110fe222c3fe87f51022095c2c68333066a0c2c6ea87ab20ae097c62a822e84af1e8c1a3822f8d2e2efa100ca1112fe24b209fc61d12e228645b48afd13562e0454d82bf0d2e021c4968cdd19be33841228fdb199904ce010812b09aa45aa088c69904ad027e2b385568043008404f87070222322465d870d18a62bdc34b89f5262e04fc662812b1dba2fa48638c8d195104460108c89013e1c1c1af8569122100860889175024e007c099809f004208e449a4021804204cc7e28b910e8a267c13a84ae822304cc01082751fbe04420b3c61d04e2002a0adc6990d72194437441119f8a0d444b881290482059c83340218266027c3838cc5025625c4863815b116204a413a89cd0042190c397906711021be43a28857173a04445c0402192da294c0108a1882b71c1c24f4133813e0bcc178870502b604cc00f832b0a463a1c5888f9b0bda2bbc18f87510402030a099c09f02b604a417982f10e0a1c04383897100223e6c256869b07423a1c30e8b7f087a08bc6ee8fc513fe1274099422f887a0e844b881291f8a27fc396887f0fea04cc4bf913d18fa2e4471c8b3684333874781415b88363314008409f98b2027a05ac62120cd027e05a82ff1bf6056c8308127045e027c93a83511dba27d46298af7059a021c708409f9dba0d4498b89db027e377404f82df0a7e0ed4677874f10060da20adcdfb05fe02d48308127002208bc04f801112e204a47e2827502b61a6435c8cab24c2096410882190ca21ba485a82d484333c4430e82a882b73f145c8874504ea25c43858869048220240ad409f9f361a6c25692f90316374c267809f1c361814977821885ab43c46ce42d3a1e221a2166ccbb1d9e2bda154c12913fe1cb414dc8810ffa3ed20b3c74519d228645ce821d1535056e5e78ad518ee0ecc62a8a4682671cc4440882b20ce1d144d58a9b19ee2e0205ac72905fe04cc14d80b520c2406c4b882d70022276c1698a76816b418417f872902660a6c1b6815b179a02d476e931713b62b9c4b88de905a9056e17d927506a225c412082a902521ca41e9815f02b6059c05a843b138e1874166906686db25c41b9429ba0c21ca417f813306a20a6c0088edd0c06243c09385e885371ca417f81330b8e3e6c38484cf05f64acc7cd84ad085e1a6c2e3815705364b5c2db85850bfd04ce099901911ca101a16aca4905aa0afc2f241678e523afc45886230cc20db47d38fa102ce100c7d543738c16276c1b9460b829e187c32e8de906a204a43978881048233d47e288688c070b7c09b853f0d5e3da22ffc54f253d14fe29f8a0485a730fc6f4887910b60b4c56945e99ebe402205fc0b3017e0b943f2443982aa10e22e9c6a70ba617a22f5d2b50b7114a629491708bcf0d0464645e59bd23f445e645e18b9a215229fd32917ce4ca429f45d5822e049c01645d3917e198a2e2c66b1b9116d62b08aba8b57477c6c9449d893a30ac34b8ad08b1f26cc33188b48b1b1c54175906c8b1332cc19d8c908a7f0b04556452f86720d044ad45239c26193474b451b843a097211ed12d0479144e12c900c893f4a9c8d3431f938e25ec18f441ba5160d7c7cd431f933e0c7c3a2874317150c7e833915b1b390b5654c87450a250b4e2798c7a85370a6c00882d285373e6c256866307720b547cd84ad0cc60ee40c5861d05be25ec39788811106106c18f829b13a1106e38589c712e2142c24f841b1a6a1d1450a441b8e8e106c52c8a03259e28e2289c971150a2a644c08aad129a2b7a285cfcf149113160088a48893f257c4b484a912c50c7e7cd831f0866022214dc70b138e2f0414d90e5093a1d14968449d8d221a3c55d4465898a431a1dac3b5158a1a3c579441b8d221a3c4fd43e587ca26f419e8b66865b106c17f42d3971e2cd45e68ad3190a0b4c196441b8d3a1c1c380870508962dfa15cd0431841082e15c820a88231c3437d440794560e6c2d5440584ca0b3a1f8c74519190f961a0833913510ed634b8691189d0d5601987d282330ed408c4275933609d2105c91706aa155a040c20b0102239448d802c87b71bdc12e43d18b7608da1e4c497253d0df601f837d17590f1e0d780fb02f21eec12f43b38e161de437a8e3e86ff1ae42e68dde86fb09640ba92c285af004465d4275988a1a5c574421b84ea2ab413a82d6813f171c10d809e86e7332c76e931719760dcc57b437b96d20bac58743778e5e22048338d1b0d1a2bd21b9ce7717d10dbe71a909d0cf10cb61618e0885c30cb4170436d880e0db46dc84111f3d0db620d84051b7507462ea81d086d3004457b801119922e945f4893916a90d8e772849e86bf0f242ff43438dea48ca0e8c8e503a2020410541bb837639fc75380fb0fb50cb619d833f16cd0bde066892685c32a6419c8aac85a732041f28b8e84d709ac1698cb685b72e645ed83471691074609b88e50cea19bc05f81d085af0d044c042cd859a1a4c34a8aba85ab31ac64284a918590b4e3468693189d0b3e9448288859b) (ReplayFast.packedGroup 6 0x30434e84c7226620a48b181cf08e2025411a8f9925e10d0e2de85fa854315ec65640178b9a1a742b582890896380c803915304ca00b400b8c790d81015e01082a10ad6030402b433b8dee1bd438a8a871692265c2c48a110d2a158c28d43178e8e1d241bb43078ae2356216ac5750982112c4cc92230742009c1e885da8567204c85242a18042387c00f428981360eec3e8427588961a7426090eb076e45648ea81cf0a2d095e22587030e0a0c5c17f42338b660e7a09ec5370fe10086012813d188a49cc09e802504ae08cc0c580210e162f7c4f683431939095e0c58025027a259a119c23303160cf2119d273027a00941198a65148108ce012813d0042095c5fa869904650086939868f00420cec13a813d004a27b45ce8b4d192632740ed85191fd908ce8c88c768043062c19e833b054249cc09e8025051200841198bed13910a26012813d14820084119c18b004a04f434f89670fba05a495282bb1f620a241838211056218741198a6680431cac498802085430b545b782d50e560094150861d126a1734159816685ab04f416a42a1804a062c09e833b0e960d7c4f687dd169a0a8464e435f8d1e09d609e802504ea064c65c43438fba0fc45ce433da4e6004219dc18b004a04f45ef41ef83de246209ed27302790cd62e680c6827b04f42d9813d03160e7a09ec33b027a0cd431c8b2b0e2a1cbc440888b0ffa204448f8b2b031600443958021067a2e0219dc13d03162efa09ec13d0aca0cec19a86390316004439589970e2a1cbc440888b0ffa204445e802113560cf634f8c5a827b1a4c19a863904260e841d1833d125a1d1409e927717210cf659b8afd0e8a419c094812b0a510cee0c5833b0aca26fa19dc3350d260cec38a86390316419c3a28b688677062c587433594760cd431b8a331772292a19ac3350aca25b219ac6931422070c49642138e16084c37b86f523c508b611687ee864b1474349922907460d0a18fc04700bd08e631285fc803300647f340bd85de08e200bc01701790b5e328837e83e31d8c0f842a590be21420e0c2a5038106060718d70817b02f40c04287850e23a2117c1af2365062e82a8cc5045e0c8c0c542d5804a31da117c22f208a0cac8ba91770e4d062e0c582cf8e2a2cda093c01f22ea41840938238859b354c1ed9066845f0c8c11742b387de185c15942a987462ff214dc07126310a1e03f80830ab1097e10e91dc845f24c439591750246008210ac0971df1023606c808c840f048481141ef809207ba100cab722fa1fc41c78a2a83871d1450c410d8896350c2b5929f092e032c08641499e063cd41218f5c8267112c6a18d230225030e2b28cf6804b030c0e180250ba2030c8fd80250292468c395820123d638bc63286a91c96004481887071d0e198c099872b18be15cc091822f0e42081a099c0250186004465e825918ca04cc14d8732840f024404b80818d82020208cc15306c9009601280c323f60464588801f1bba0bbc38291a306be097208cc0c3004a0bfc10a82fb040e030c01282ff042a377408c927304bb2e445e78c7d14961df459b4215803e41149288f931d8d081e192801083df0b3c76380b904d904667cd804d0d5247ec37584050231009606191fb004a468c38285c90b96175417f4025818600940e1c01f065626ca0c5cfc5172230bc4ee8a4b190e1d1419e8f24804b030c9398011095a171c12e864d03160f9c35491fb04de175c1a881c3042a07bc026824105f223440128da91e6a3c0c26f8206842b070c0618f6b04ba19343548011031607bc17c802506a2030c1f386a902661ccc1438241043107be08b804d1ed647ec98285d51c3640e430285f683871cac06183e71ed60974326922b038609041a882ff0d5247ec62f89dd13fe085402591c7051a229c0f7912b1be508563958c5f05e61c1c00882151fcd070e09980c30e6622043fe922b1ed600440c5844d05fe097432686a904be011c02591c7051a229c15382e504b202dc8958287038626ac4df8bad132d0a1e445881111021ff45088a1918b6289a12fc2f305e21c1c70d8fff04be307c65384a318a1097e12f84a9094a301a12fcbf1095630f212ec0c31ed61aa48fd872b0ba6198c2c783c1075e0c947f382cf0baa099400840c38e56030c2e881231f960cac49882ff002240c40a487070e020bcc7cd869b04020a1c025856d045f1d5c0d581f50ec908067f2800c82931c142e485cb15f1030e93980c2827f1d7c8dd40c392621cac01086a70186007c1dc832b24a9030e395893100421bac59b81330e5624c401086eb14961c54397888b1022090456a8c55179d008601080c3027e08bc0a4825f014505261008275045e0aa412e81488403080497589aa84bb33147e2414982921d1483386f70e2a097410e8a8682932bf454d8715043a0522154c2751346173c12bcb9d08da2d32117c01f0bde09d4533896d1476284450c85650e2a1d14833861d126a028c318837f14e904fe008813f04be08bc2af916b1f8908be4b8822f0e8a095a12fc61d126a190c31c863f097e0dfc65c425784ea419c37b871516562c3c4cb8b4d0bba2a1a117c27512e22e745b48afd13562e0454d86390bba1c5437c9066827f09d400889710e16281c5138a6712da28ec5088a190aca1c541a3874520ce38fc30e89350c6e29d41bf84be8267)) (q (ReplayFast.packedGroup 6 0x1f2c36180311e6a077c18186c51e7d00de01b8eea84bb062412dc5531d4108de3f98eea83cb475c6be411b811606148e540dd9afa05cc20b910d1e6d018641887c501ba167c0f282c50641006612e8b9100320b5412d82d10236382415f80610666291a030c11b0606018411b84c4866724cc35191a125d10b56168811b0606018411b801112664ba463f8e5d19010b465c8811b0d9e0064137823706060184008835104ba0b0c1a38e0904b6320416f82b7865e3d7212ec061179d08de499869d0236018400c826f25d20adc225848117222f3c63b837d04ba171c86d88010d5a08dc1a988db210a3864643865525990ade08d893300c2006422582b724c22e445e78c7d06fa1ffc42c84f314950ade5c88c87023624cc03080190e9a2f3c1618231868e1dfc1be414d8eb2482208dc49d166d026668b84f280330064030d05525d1006624e8061029a0adc78d8ad500324ba40c2874d00224a3433387150e5e220443f87fd0fea11c41a3858d175a00fc88d83c72159018604c82b7093a2cd45e692e915aa1d3476e8061171d026624f8ad480c30bac4a0806104b20aec3bf833280334ba41188f1b0aaa31d497482311e361aac498861d0abe006472c8e9114921894661872505de027416891030235006611892e91e36027435585551262420452486250c760b5445883eb0e6e3f1c04c8e1b02460062118c61d25d2127c1188e2f091508c624f86390461127e93992e90aaa03e463b42b7856e2b5224ec5d125d112060bf84cb23a90ade15b92e91266155463b8a4b190e4ba44998327179e122431a92e90e921d3412088071012215c24085bf190512262258fc6890323d42ed447197562e1215bc759056e157c94c42b7a5d243cc15b41bb9c0206ea236c56f22d10b5616a8a2318f511767bd8f7509c63de21bfcd9714ed079e0f3841f06fd055e17d815705fd11263c291d680b7016c535444589c6100c8b0881f10821482221c18d01ee01dc02c848905321daa14fc079053d106e1948f52880f1b4425944058f8e1edc92443f1803e0d421dac53507690da638e836887d31c74107c64f041d0f6e383901c87a7036c035431f81c6078425b84b103ca0d04347845d057a3f420e2c05900f612043cd411d89820c7c0e2802d08460472080c1010ba20f221e8c6df0db50f2609980108203040426085cd0e4a4af2080c10119561ae41e0c211260e392a080c5d701f2498435c8cab0422194469786990aee04c48c48f6f202e05942f090dd0dfe040426e43bb8a02226a1dccfeb1dee11ba1dbc3af1d9608aa1dac71f0e7d0ece30391c2875f11e422b8894849b1ea440c84eb090e093401840c981920eba02dd30900b50ebe05b82e4873f098c146437f881236ea1bdc0cd21450dde3ad8fc286e702dc895436d86da128c2528adc86db2af456143698c961cea1b2c35f0d523e6c48c435f8d52346212ec5c71a850446328811084671a7c228825d04650cee3868c6e866f151400f431f825e0efc9344317825e0c7a183c69d0176111408942d5993e158462342b78b6a2b2a154c2a9185d09de13b8ca5056e3072150d1631a86454c8ea8e51039e169a143c2b9198509d6654856118a504469308feb022109c604d83bb1fc5013e2bb8125009d07167718d8881f3015c0e280f90af204cc0088fc70106112403086dd226a110c16842398c46173413841c58266015c0088123065902662bc8099116503e602b80f90b3608e207cc2390266004436a805703ea03e40e28e4a84bb0f2433c42398266004434e80570e563962119c56d1e9a0a1a099d05500ad043630d84290c25040686692211f2d030634a851a80af175c0608bf501821cac02b802102021d94481833b0219040602b80110202173406080211a86454c8bd86ad04b204a43978881110e1ff41a9823904660df450c8133174508ce3fe823316d20dec19b8bcf02ea49b211ccb53161e2844099c68d1c45043602b80c10e5e22043fe88570042004408085cd22a60964119831705aa3ed2080c0570e5603040808765004215ac48181328203008402b80c1002215c434e844b021a1c0c382810105fd04ce02b8233018236cc397888110ae00440108239062e097439788810ffa1a74099837d0b762a6c6898a1884bb2d3c54384f314210306060802100ae004449582578d724c0a11ccbe3144e13cc55740c180ae0044010844b24c208e4060825c8473015c00880210896498411c8307012a175c25f8db30e5e221c43088810ffa015c008802104ae09d41be8b93173e416c50c427584ae175c25f8db30e5e221c430805717c6015c513905b17a5095e2eb84bf16822d3c2de805700220084225869d0bf61ab412b86788473015c0088021089649846d9872f1102215c11c835f12ae13cc39c423984ea015c00880210896175c39592610cc21bcc6d9872f110e21841b48ab9140e2b845768057002200841b28749130608e40ed86ad0542213a1b4c057155d0d7e22585d70e56498433086f30e5e222c408888110ae1a541af836513e229b471b8ca086cb401401e435f8d2a289c10e84f31aa62ec44db921117ad09d602b80110042112c2eb872b24c219843798db30e5e220442b8275150e36cc397888b1022220442b8a1109e641c44c981db168909d65858a7b09e62822060c7f90a6e09d204ac44b0ad6) (ReplayFast.packedGroup 6 0xc860788f2b01da35f406380bb08aa117c1c08f371e520e3c229866706420e6e22487e286b3051473a41c1820e01d402c847d018e034405d81b50382352c3cd907d1062079482b84b11afa115422c845f01de3cec79b83331e550706083847d038235f40778f2b05263ca41ac8833104a1e3c1cd8f3b0716116421f439b846e0e0622a845f09220e3c79b4359818e034425884b71a12115422c86cf1e820d6479d41c1836a0702083c1071e850d560f28834820f041c79580f11d9206d407781c11af90796063844883031e048eb410780ea016406382990da635540c088351d921e1407681e48157000479c80591e7e031c07580e91e563b240558f3b00f6041c7a182990da60602083cf3f1e7603ac0738d7d020e0d4e6be8d9706aa3baa083c47d018e03443c0878b103220e484d84b70be21b3c69140ab81d23b240da80eb1e56016423e80c701a202ac3c0878b0f0a206441c930d020e12c46aa8f29070211542488f42815703a476481b501d63cac02c847d018e034405584b1096e34246aa84550d9e3d047a183591e524c341a9881d020d0d6624884990c0a0e6a1a9c0e91d92039c6be80c70237001c7a74107818e03ac7958d551e8611f406884b70d9e039c6be88730be2348a055c0e91d92039c6be80c701a2041c0758f2b01760a641498f431e5219dc055845300563e02055c0eb01ce0d4c6be40019e7e11f4000811b1e760e540558e1701ce03ac6be8f2b05320a4c0348f431e5220d4248878506a711a479b8d97104502ae79f847d018e02ac3c887950f0a20e40348f2b01de0792055cf3f0002046c79d8395015635f40778f2b05320a4c7a18f290922115411b40ab8156070623e81c10f020c26422857e8383031c8eb411b88fa031c08d883510661e1440b88250f1e070479580eb01de079470b41c185320a4c0e08e1708b208da142d1cf1d31070606380e71afa070492c8f4083833d0c063861d044e3cdc01a845710460e146c583a7049e171208dc0c701a212c422c84571c2e3cdc0758f2b0532046a000cf3f08fa000470b80e701d603a479580691afa3b2406380d1020f014c41a88310f0a352c001806680d3031c06884b71aaa34243678f431e82181c69140019e7e11f406380d1017601d40008e7500aa06fc42987a110622134258845f1e6e15f427084e51cd63cf2000c0751e7e11f406380d1017602e405980011d9203b46e58d7d1e56014c01782852006442c7508f35020e01a444c878b08be20e479b8d55023734247a182271e81041e0838d7d005e3cac06380d1239e475c3c1878b0f1e20e408d8d5503810a1601780c701a21e044188069096235548e781c188be3d0c1138f3681af35f4017847d018e1164046cd971131000603a8f3f08fa031c06b84e10382352c02980011afa03bc79582851e76023413cc2791dd50a160298d7d00e23faa0e0c0c701a21e0441884b108be116479b8f3b1fd6109c9178d7c81af3cfc0da807508fa034468e81d7018e014c6be8071120a242427f85b0818f02ec1ff80c71e7a107c2098409083a35f479b8f391e8203bc07380ed071a089c7958e171d920fd47a1859f09c20a640e08f3f01ae06d444d82850a06015473a41c1818e3cf420f8d7d01de3cac2048f39083a3d042098f37044e3d0c14c847f07fe03b4764859f01ce385c03a86d301a2448c73a805503621ddc865845901bb097479d40d7818e3cf42098f37083e35f402384091e720e3405982f501da3b242cf80ef0b6207041bc82db1e69031e1ff80bb01660d4c06b8f41084210546be8f3701de039c0768047071a39ac2d28f2b1c2e3b241fb84e109fe13d479f8599036a39d402a828505323d0c30680c701b90a1623e807501a2347206ec2970ef63cd206bc35307fe02ec06b82270766181c79b84ff09ee037471a8e751e7e03bc07380ed1e76388414280551e56385c76482d50f1a204c6a58d8b0526199c8438f2881af0d4c1ff80d1017602cc7a183c71e7e0fac79b910d071a39ac2f8830909c213fc73a8055037e11c406b8f2b01d603c470b8ec90b32063c726804d1485063e0c790412095070605b80b901660bd41ac40d780aa3cfc7a180d1016e02e405982bb0da6035c70b804b01d20bd4764835906f23cd449d81c081af3d0c369829905763cfc0df805508fe034403a879f0382212c79a86b30cce2dc47948d9701ad11c623f80d101de039c0768f2b1c2e3b2414c807520a200da1f5c3c71e7e11fc06884171afa03bc07380ed1e56385c76486d308be0b542cc84b4878f11fc1a983ff01a2169493d8f371e76105c03d84571afa058c07780e702a23b247958e171cea0b5414c8055036241421a9c3ff01a205cc79c80ef01ce03b402c847b0802102c7958e171d923cdc7a08075006e1e3c0188f4305320f1a018c0ef1e56016423d80ed1d92039c70b80370f1a204c3ef878f06a600c479f83eb24ce3cea1f5c0ef1e5603b476480e71c2e01d46a88f3501a20df47948293078f41f40d881511ce900c60768ec9036a00c21bec67716e2153c300924486a702ec22a84591e760cce1c7849108a63ca4333832184123baa01bc04705aa115422c8f3b071e00dc1e684d31c990b563b382d182ba3932018c0e71c2e01d40768ec901de3cac23d805901a205740a88e4d1cea063c07a80370f221e343c987ad1aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x16470b808d1e7a001c6be80e91d9203ac7958001018e09a47a783d3000601841308f3480c3014c0d98d5100c109a602c8e17011a3cf40748ec90b3e03ac795800101a21e1c3e582611af23cd2130c0bb016e44842b385b90ec6424206ec0691e6e001c6be80591c2e03a476480eb1e56000406380bb071a443c1fa85f1084a3d0412886d724b21e243b988630ede19143238f3524e604cc7834069811a3cf40038d7d00b2385c0748ec90b3e03ac7958001018e0e8406b90e30f0e1e2c3e588391aaa0ebc7a18f3b072a01a4056852506b60d7479a8f07063a3fac88786070875016606e80b30176000405c80591d923a0c79580071afa08be063820b84f2149a0f2c4791e75037605980bb000202e402c8ec91d063cac0038d7d018e115422c845f1e763cdc8a4866701ba3d0c23f82990da6475c35a878081bb115400084591e76117c79b85531d424524333854f0a9202cc05d80b900b23b247418f2b000e35f406383810ce23ca4149827301ba0e6c13040dd86623cd41b8820a80b3001c6be802f011a3cf400080c70b3e3d3c3c187870f161e3c3e588391f5a3a8402c845903bd016606380d1011612c423c80dc800f023479e8001018e034407380ed1c2e3b242cf80071e6e117c02c825d03b33cec23c82b3045501660738e17000e3cdc22f808d1e7a03b4764859f018e03443e787930f2a1f2c41c84b1015a360a003c0071e7203bc7958001018e02ec1c68427206e0fd41dd85011e82447436b86ed183d001e0738e1700ea03b476480ef1e56023479e800101a2001c22c8f3b0aa63a840c481af00b209a40bc8e4d01f603da02cc47b00b2167c3de87af0f6a20e405887c50b460af40f1400788f603b476480e71c2e023479e8001018e33ec41a8833103a20943c787671c9a02ac00383e102f7139c07bc1471ce902ae0738e1701da0d14764408d8002023479c81d91c2e02ac0f28f3708be031c07b8ea10aa63cec85884e102f503de22f80ed1d9208bc07b82d083cb02ac0768ec901de3cac0ec8e1700ea023479c847b00b2000406880470862079422a84591e760e3c2a983cd1d42134c0d78e4d04d2110c3d78f4301620e0480541e5815610c40778f2b03b2385c0468f3908f6031c0688eeb0fe61e5441c90b909663d0c36b80311e8105ee0768ec908f6031c0688e510b2612c4419878f05a902ae0ec8e17011a3ce400080bb017202cc0798ec91d0602ac7958eeb06a641cc3f940ab816602ec00080b9011a3ce40ec80f31d923a0c05584550002076470b84591e76117c79b85531d4245242a780b3017602e40468f3901e63b247418f2b08f601643d884f909f61c2473a8673036e22147a140f39c2e35f4017847b018e03440eb81e501e61e443dc87c9104e20d415d91d70f0205ec2588fad08b20d2675081df8aa63cea0bdc07508f601640688ceb0b3a0d1422c84611e76154c7508189035e077c0bd8853069249fa1a2c0d10116499c06e428ba3ae1e0c40a802f08be22da0ecc08d1e72039c07583530002023479c80e71afa03a4764833301ae3cdc0758f2b08f6031c06880bb0f021e243c5877310720a2c25984b708aa164c0ec82510ede448479a433389c213ec190cd011ce907662c988190fbe03a476480eb1e56039c06380d1017602dc059842f183e0c847a18e8903b23cec1e780250caa3d820ecc29900b245140ec8bb28643031c05d83331e763944270915085172064000808d01ce03a406b8f371d9203ac7958d7d1e7211ec02c80c70d9e1b4c36b8f431e8210bc0e08f35218217c4300909b099a460479d41c1868a0d746a8837911e1035e0748ec901d63cac0738d7d1e7211ec02c80c701a202ec05c803501ae3cbc03385f10f021e2c3c288131072070436786d31e8643043638f350cce06cc6a28d8b1e5219dc79d41c181d23b240758f2b08f6016406380d106d63cec2a98ea100ee06bc6a88fd5261a3cd47a1837d1e51035e07383a101d6031c21b82511465023600080c70176169427b8f37011a3d0406b8e1701ce03ac6be82511e5644fc36b87890d76218c79d92010be219142ec8eea81af02ec000808d1e82169479b84f7018e034422f80d71e5603bc6be8355050a3d0c0e092011e763c2c1b5428588fe101a0e0cf3708be000406380d1223a153c79d84790962041e2c98e5081af00042d28f3708be02ec0468f4109ee031c15d86d701ae10ac6be8251020e1aec23f8f3b1e8648042a7911c81af461495c8c1f0c1e1bb2046c4f708520a2c8c24001817602dc05c8f3f08fa00042cc85951d923cf40768e5f01e235f470b8f2b011a3ce406b8107085207041d983fb15223fc20e0c42909fa13d41cc4107818e03447a082850dae46c206bc001011a3ce405b80b901763cfc2cc8ec91cbe385c2ca8f3d08aa116422f8f3b1e6e24fc735930f2629023605b80b901763cfc2cc8ec91cbe385c0768d7d005e03c479580c7011a3cec06b84a906423d0c14c81071b2e422a083c2791e55035e05b80b9017616647648e5f1c2e03c47958279016e02e405d85991d92397c70b80ed1afa03c4320879101571e141a9408d8b323b240788f2b016e02e405d8e5f1c2e03b46be847d0716116413c8a730f1a204c21f40019e7e000479c80ab1c2e070476480ed01e2023406b8f3a811b03b46be802f01e2041c23e80c7011a) (ReplayFast.packedGroup 6 0xc479a837906ba0a5c66087c50382442c2db88fc806306d46f284e10afa21343e681e08013000c79f80e91d9216640758f2b01ce35f406380d1017639d437187c90f8a1f343c2824d1072438c0048f391aaa3cdc88686071e85000e00080c70006011c764808d006e3cdc01c8d7d21c600d43c087830f6a1e3c0388ea100621f3c89480691c2d00c60188e17008e3b240388ea1030e39340248001006e3cdc01c80d71afa438c3c08813016608ac79d83951d6d01c601b8f37007235f4871878110260182018c0371e6e011c01c8d7d21c61e044098ec904ba00c201cc039008e3b2400080b701ce385c05580371e6e039c70b80390002000c0238ec9011a1f3c3c687b500e237949888e7524923a82038c0ef0072011c063807101e500e601b8f370002000c0238ec9011a031c068818500723a8406e80ef01ce3cac70b91ef0076117c3e780930f261e543e5883921723d0c20d8f3506f20d7414b88f303c62e9c37e859f08f63cf42158f3881bb00e47508185006e3cdc0008003008e3b2404680c71afa438c01a87990f0244a470b87b500d303ac795835d1e6a37940bc80fb1ce900e60c280371e6e000400180471d920234380870701a202e401c8d7d00a6438c3cc87851c2e03ac0488f2b248e154c7948f3b08f24c3201cc185006e3cdc0008003008e3b2404680c701a203bc0738f2b1c2e117c3e787930f2a1f2c41c90b91e86106c85b8f34806f011c0348d7d01ce3d4c0238ec900d235f40738e1700723cf406e843101de3cac0018001018e034405b80b901e637949888e751d42422401b40f39e563b2479a83791359037600080b701b900e60348d7d01ce385c00080471d9202dc01c80dd830a02ae0c4912b1d4100e60348d7d0072011c7648001000602342cf80691afa039c70b80ef1e5609e4448408d836606c479a8de51ce900e60738e1700723baa034c04700c601a40b880471d9201a473a81b100c6014c00080d10b4a3ce423d80f301d63cac0558785261a3ca410b808d00f601dc79d8ea102163e5a046c00100c6011c76485a51e7203cc0758f2b00a601a473a81b108f603440558785261a3ca410b80030e0e02dc0468f351faa3d0c5b88d67021648e47a340ab80c60d4a046c063008e3b242d28f3901e603ac795847b00d239d40d8805300060d746a887c5020e1492034c001000602dc08482ef0285011e0238f37016602ec05c8e831e5602dc72f8e1701da35f400080c723ae1e043ef822f08aa116479d838f0aa6382c750866704f21db40c68e4d0206013401682171dd608247944047816602ec05c8e831e5602dc72f8e1701da35f4063845f0415001600087010e0e02e4023400389c2000c79b80051afa438c3c088190f52204c7908f390a0e39d46ea8ea100c3154c018c22b1e7500160018f3709c2000406880b701ce03b40028e171d923ce427b85071e7a39d42cf81b1031e393401887910f261eb43e58dd50dc63a840c2912a80631f3c0c28189058e3a82002c0031e6e039c70b803b08be1384790881b104a1e3c055400389c2000c057847f08f611e47a18f391e76089c2838e75000a0c6c0188f35018e03bc076842706f22d5a018cf4100021c0438380c7017602dc05c80b31afa00c47648e5f1d06385c7958251005e1b5c845804784de09cc9238f28806300243c087a91baa096a004cd7d018e475c1e98e1701d60942002c00308f63ce42838e750b4a3cf423f8f4301a2011c6be8061000a3b243d6859f0f92398493986c480071384000800300d23cf427b84fb1e7239d40048d7d00b222347648ff71baa3a840f9931080133ce40008701018e034405d80b7017203bc07684311e563b240d8800905320a4c7a18f290062085c133915f255237fa034c00300d2011e28a80010e021c1c0598047011a143c1c682f50ef50236046800080d3000c0008d7d00d239d4046c3190ef501a60308ec90b3e138406380050f66210c28f400580c23b240d884e1018e0344950887d060600141a8835b000d01862708001018e02ec05b80b91cbe385c8eb87810f52018473a8dd51d424c440fb891680c3000418c81fd1e0d000e27080c7017602e40598f350006385c0308ec901da3a0c6be8f2b052e01a40dc81bd1d4239d42838f3923ae1e0440c915103bd01a66be805300ea031c06888530301018679a84e1018e03440eb81b300c235f40778f2b06f20a5c0348f3d09ee13ec79c80091ce901a60308d7d01de3cac1ae82970366000c70b80c70b3e01d40cc88f9053623ba030c1b30006385c03a84e1018e0344029802f00b23cf42cf80071e9e1e043c387a910a61f2c1a58fad10de04ec7508185226239d2001c0c701a2039c07580e91afa3cac764835d0366016479e888f000e000c030405989ee0ccc79c40078b3e429c7a74001818e0344000808d1e7a001c6be80591c2e03ac0748f2b1d92167c0348f3701ba0acc13082691e9e3cd43c3835d036648da159c47f08f611e47a18f391e7614042828469246909a606e80591c2e01a479b804b011a3cf40038d7d01d23b242cf80eb1e56000406380d104c23d3c18a878b0d9e1b4c36b88391e863d0425890c108aa47643004261800e09a46be40dd811a3cf40038d7d00b2385c0748ec90b3e03ac79580dd1e7211ec1308f430da60c54134c0331dd5098606e8f3908f6)) (q (ReplayFast.packedGroup 6 0x2e52063c08d00ce00540348d7d026a002479e859f01c60ffc00087c90f9a20743d6883922ae12c425c8f3908fe11e4367842d1e863cec7a08083072a1b5c7298f2b06363edc0e780c91d42375427081271d2502360d880091e7a06146c187c70f1e1f3c70b819f080a3a82034c1350012075c019c06302e1002600a83ff00021454299815902ba052c7648d7d1cea014c0198f39084610a479b8f4121c624c43c087890f0a204c3b9808d1e7e0184750807700d23cac12886d700121dbc70b8f3500920b2c7298f42811b438c3c588390f0e1f2c071859908fa1b8c44a8071830a019a034d0e30f0620543c087a9126200d479c81b100a6038c0008ceb19da01dc07d8dd5208e1c6c0348d4b10a63cfc23f84791e863cec729886d072a3cd418280710ed2081401681211dd6019c1104071870e0e242784069a1c61e043d490470f1620e43c387cb006a06c40008ceb19da0a4405780691e6a0c7c2cc8f3f092639c2034c00106960a7492181850312385c1418d4080670564764814b1cea06c40ae8d7d01c600541ff8d0109d63cfc034804d085e01c4750808d0f7200cc70b8189249100ce0ae8d7d02b23b240a58e750362038c00a8d0109d63cfc034804d085e01c4750807707fe03ec7a084e909de0f5c2a28515025633ac676824707a61e0440c87a9208e3bac01980c71e7611a41c785490a9e0e7437840c787160f8c3f685f305da1dd48e08a48811b02346be40719e8235f4029801507fe154c0e78f3b00e202363c2824700d501c6498847b000220d40e28291019e125c7a18285053e0a6422a84591e523cac8e68e1680d3052c73a81591d9205746be8d0109d63cfc23d83d701c600541ff800119d633b479b8437006a438c1c18f2f0c3a1e043c187850f520a2c70b80691d42067c2a585531a821e7476340699a0213a427781b100a6038c03b80fb208e1da417685c310ee20ec3fb8f65061501667fc8f208073038c2cc824d0f8a1b8a00ac039011a01a400a80c700b1005600a8f3700cf000422a8ec708be385a02cc03900b214d460080151e6e1384033838300e1019e01c815d1afa005479b803501b6019c3c18815074901a601c815d1afa016400a8f37030a01a43cc8e1680d301a40c281d70002067c0d18ea101ba01dc0d78c1f02ba038c0008d7d00a600d487191290f021e1c1ad87cb03c2128442980e785220af41728f2a81bb335c1ea40598072005479b812b0a8e05640ae8ec91afa037436780c7006a036c033878b107201643b88f3e81bb005479b8039025605746be803502b23b2406d814b1cea151c27080c700ce1e043c187a9102a21f400780410bae0ea2063c039002a01a479b40418cca002c7a04039825600e462f8f3c8073005479b80010072010453180ab9afa438c3c0881304563cec2478f851dca1642020c0390e563cf400a8f37000213848f2875d082602ac6be90e30f021e1c40c87a910823c842908f390b3e141c7648e7503923754101819b1d4100e639580011e7e00e438f804114c635f2020cf3d1e7e138400a8f37006a10640208ec9028a1432020c59723723d3a01cc72b1e7a005479b804100723b22020c155028a35f473a841909ca300201cc0151e6e165c2228f391fd63cec01c84831af900e600a8f37028e39d427284131801005600a80391e7a019479c84091802139c73a81451d92167c603401581ce1154095803902b23b240a58e75036205746be80db0a8e019479c817308f634042758f3f002a01041c88393071e3cec75782a124ce073c40985911062125c2598f43126e0f6200acf3908f6036c2a38015183e031c3258eeb249e1e043c187851032204c3c780dd1e7646042a98e17241e3a8206ec38b038a0f8c22086b10cce0372073c15d1afa04ac01c81591d92052c73a854700ca3ce41e581731a0213ac79f80151251031e7a086d70da23cac7a182ad092e441c8cd40158d42195467c80150eb2125c1b48cfc8073019479c84e1007205746be815902960c84764408d82b23b2201cc4e100ca3ce479e80e71afa00e422a888d1fee03a47648001018e0232074c47b081e33ec41a881d0f0a046c1f0403980ca3ce4207812b0002433c1c78f3b0072454470b881f22ee399c0cf87cb1d92061475081af1b05039e026800100e5037609b8f42816303fc73a81b7020a040c1c685e311363fc47c6847709260fe479f84e109fa375479e87b30b2a3782032c931009a0372011c78701b6014c2bc807700023bac0118065044e3cac7a182dd08fe0a4405840dd871a243206bc4d102e1031e0cd801f114502ae0008a62813f051c6be4093828a3b22046cea1028a375473a40719e720e147f58f3a80d3105c0ae8d7c808f45dc70b4039881e00de25e91d680630554764400988be1e4411b400588fe11f47a18ef31e7d000e22c84b08003000400280091d4200c470b818d1c9a062476480f101da000c38385570ea6027c1718701028a05646cb8f3d232a1cf428540318006000438380090aae15ac3aa855d1d4200140c280b301d23b240c38e4d009249d475b82f108a207ba004c001000a06141b940058012385c0188ec901e23cac0768d7d018e00143b6403180063cfc0da859901a207840018f3f036a166423e83090f8900260018f3f08fa000406380d101ce03ac0748d7d1e563b2402985990012) (ReplayFast.packedGroup 6 0x52011c0310046019479b4023804600c40ae8d7d001211f423c8f3f24f63cea018c00302ba35f42c98f39004605cc23d80df00123cdc269803108aa01aa018c0091e6e037c00380030b26000473390cf1c2e0e3c8eb8f3b0f16116479340238a82000a004c0070006164c03390e3212e2252003c0091e6e001c70b81a11d92067c75081af0006164c0c280e303c21f243c290e31afa1f1c3db924901ed00260038e1703423b240cf8ea1035e0614001859301c607843e487850012008c6be817300e1008e0048f3908f6001c70b81a11d92000c2c9818501c6057479e8409006d0026000800919fe35f2004c0071c2e0684764819f1d4206bc0018593030a038c0f087c90f0a0024038401588aa11a40f284b08013018c1c680071c2e0684764819f1d4206bc0018593030a038c0f087cb009201f41ff80310842107c3a88f411e7a134c75590cf0162069c011802c800f000c0c28593000e3cdc0048d7d002a3b240238ea100fe00e40b9838d20f100e606991d700721e1c79f87cb1199011e00a8085000615cc48a40318ae616e491685a502e5005600480071e6e01340c28003033607ac0fd8ea106b203ec0db8d7d01a6014c03a80151e82011c3d48031027211ec23c84e11e723cec2128fea808f35f401780d30f1a1e048da808b23ae3cec22a83ff083e05cc1c78f3d05ce3faa018c1b70f521ed4429904702ee0a441a68303069e3cd200ac1b70842475c3c087b5249100260188003000e3cdc004800102ba3cf40c2859303ae16c400a8f39081211ec01bc0f703621b8c273800f0f890056213912301ad002606a81f51d91001e00380d301aa00c46be4007800e3cf40ae81850f3235f2003c0091cea001c04f8ea10006164c20c91d70f0e1f2c7d68092800f002473a8185002a3ce4201845f0076001c04f401583363b2403f803b030a000c2c9800108be022c3c6879310261f2c0f080ad036a06cc79f8f350926154c35b8e531e76485c6bd40098076061400185930012139479f801503363b2437187c70f1e022c22d81de802b3a8407d81b70076061422f8ecc8013061400487930f9d00260c280030b263fdc3e58dd50dc63a840cd8ec8800f475c06991048007002479e80030b3e3b240a289311cea002479e80030b3e3b240038f3f00c23cdc00a83ff01463ce427380a9086635f44468ff71baa3a842a98f3b216200dc22a8046815339d40048f3d01460054001859f08723b22051c01500c23cdc00180091e7a167c76480a3000e3cfc24980e909c23e12051c3ff015e02a423d849b0942001479c8f2b084a109c7a082511afa49643c187890f1e1dcc11b82c910e2385a001c0071e7e018479b8009002a000400181451cea037423f847b08f23d0c79c8f3b084a109c0418fd91e82001479582510dae29647fa86bd0146296a06ec0071e7e000c0048f3d01ba13842738f3909263e1206ec00301d23ce406e81b701cd03ae22c8e1681d3001c79f81c900c23cdc00a8001084e124c6be893101be033c14890d901cf449475040dd80123cf400a83ff1ff6003c3c080dd17e635f206ec1550007018479b80091e7a00541ff8ec901c6000c2138433028e3ce47a08e7509ce11ec7d981b10522003c3e288311cc2168c684835b0d9e031e1ba8f2a801f20643d483e1001e04e2001cec901c6001c79f80611e6e00541ff8d7d0246023470b91d700721e2c41c825d1e7611e4001408d81c60004763845508d23cec23c806b815612c201cc0e323ae1e0c3c3878f0f9646d47d68348800f002479e801507fe001c0c280391cea051c6be80df00d63b248a5808d0f9101ae1ac803988fa002479e859500c23cdc00a80391afa03740354039800e06140308f37002a0ffc2138f39007200c2003c47d00123cf42ca80611e6e00540038ec9028a39d406e806900d713941ff80c700d63ce42128f4081bb13940df88450af901ae06f847d0b2a1e04418883f00d612dc31f8520818f037c0df8ffb049a129a003c00900c23cdc00a80071e7a39d427281d70b2a15ec1ff8171084e10cc79c85111e820934526883f0a4220c431f8770800f06d4071847d00123cf42ca80611e6e00541ff8001028e35f402980c70ee212c436784551cce385c03a802f23ae001c3c0835b01ce352a063c0e3015720d4046c78500e3493c775406180123cf400a83ff00c23cfc2ca847d011a3b240388e75028e35f4871905d0f16061441c8067112901c623e859509ca16040718849109a20dc3e684b100e21b8a046c0611e7e11f40048f3d0b2a051473a84e5037e15f40aa88471afa1e14871406982aa35f2030c0691d92055400480691d92051473a8d7d21c61e043d4881300c23a846ea84e1015501a61d08009002a01a473a81d3028e10d424985070b2101a60048f3d0b3e038c00a83ff011a019c0348ea10aa60762034c08d00ce00540348d7d00123cf42cf80e307fe04ac06384e11baa01643d98f391072210c21683ef097214847a086cf22d9031e06380091e7a167c7d68e1701c639840468067002a01a46be813507fe04ac074883519f612c425c8f3908fe11e4367842d1e863cec7a083292402456c18d80dd0ca62d1a074c08d018e002479e859f1f5a385c0718e6100d235f400a881d0f5a455c8238f39092610b489080dd9e82000476383a11e6a0d1c775926b0bb2))) (q (q (ReplayFast.packedGroup 6 0x54051813301f2175c26d83c923f2130484780c30a3a4334910869f1c36239433c867f0d5a09640638343177e034c5bd900d164d034e05180570aee0f2400e81330e5602d2063cbb716ee403459040c3814618dc07c84db1ac21cbc443886118622c8c061905b146d030e09980570792028c07c872b0aee007461b80b582021d92051cc6d016a005407c803701862fac58f80a316ea1df451a40a38a3a03e458f8fbf1116204443f87f511021ff438a83c90cce309c0638c2b01462dd2063ccab0a262dd2061c0c70c6e030a063c0150bae12fa061c0b500322cec19240b5802a03e409984bb18d9005600a80b501a9005600a80b59a56015a051c339175a446c4ba87d6802b005405180b501f218e451a40b58c7200643858693147a31b495f888105a60ce450a40a3802a2cec00c80f90252034c61740158792005405180b5018e030c16b8b371676175c5fa87150032034e34990f120cd031e1e4803712a2220444587fd10222b5459b869f0b81030e63e80b59016015a051c057202e035200ac13301f22efc02b880b016a0f2433380f9006e00640618db3165631244a8888110fe222c3fa881117021ff43a28339068e446c71c8bad014600541168360818703e401b8ac70e5604cc1e482d70eca0f2434f91e900ad02d607c8c3c806f00dc054d27301f100de01b80a9006e02d406180c7189215840698881162e2e7a069d2bf202e3252063c0370202030c01b869504de175c5fa80c70742034c44088570bb6234c37c8a3b0676062c45c40d38e661cbc28a90270ba204a2063cd93006d030e05a8037187a32840808ca7094a34ac60340b5806e270c69f4037806e09bc45c80c704de49cc02b83c901f202d406980c30d7232ac1088e4b0e02044498340c7a4e6006434a826f0bae1cac02b83c901b21a6406380d7016a173435c8cab21da392c0b38211148604b4196821304be0b3206cc0c301f2034c06bc33f01ab04cc5e740d38c62006434a82cd043a29742548a3a818f0f2416b80b58266006434a80c7016a340c40282cc816b04cc0638db300321a542eb821d038602d2063c695067e2f1c681821d1439030e09980190d2a09bc53a8639043a3ef416640bda4e6015a058c1e7184102be512896b03b6296a056c1ff240d02ae0958cc524560042054cb6f00ad02965198c1f05822a72051c70d2125026604c8c54813f14e48c940939442076c4b2406b8ba201aa046c69f073d022e2b88306810b16ac05240838d2e030a03fc30301f101f635f909e80e310cc5e5406b8ae607a2034c5d110d5019e38682a480cb17340e840638a8641d2030c5351ef1016619792c680ab08e400540538ba203e2026c351056d01267aa8b46808f0b7c7b84041865e3f2a01dc5bf082100e66958020806f0c8c0994035877a193487e40338d4204fa018c025184100be77d8da880472fa465481db13e900560ee80e506cd003e3ac91e4801308f400040078ae215cc010400580a6106406d902d005d000e327814c80030c04011800f1e6e005479c80011cea051c6be800908fa3cfc0a2850724e60d8a000c117026a00c475081b7000a00cc6be80451d92005479c800f1e6e008c00380030b260004039842d1e82019c07180351c2e00ec0c490e0806b0114039842d200235047638c9b1806187c05e82fa8067008c0194005801e3cdc0038003000200dc79f85a900ce05546be8005006a385a01bc0311d42008c79e93131fee1e1c034800f21c63cda01acd411f863b1a018c00f1e6e00c479f803502aa35f423e8008806b00c401185b1000500c603f8055002a3ce40078f370002124c0e78553019e3cec148807b00623b240d8847901c63992018c00f1e6e000c2c98155076e35f2017c0351e9d00561eb800f0046001c0018001005e005470b80491a8200c473a80ff028e05146018c9b06ee10d40204031805e000400380151c2e350435580030ae2008c79e800f1e6e100c1eb84e700623004237843500b23a840aa902a8063008c09a83d70006160c288402f8002001c7638e17002b008c79e800f1e6e100c00380030b2611ec03380d9001212c46be8835028e20748ab8e74801f000c2b3802f1e72008c79e8007000211ec2048015106a20c43c280311e7600dc70b91d71afa051c0aa8e751d92139c0d8800e806f11a47634015805e3ce40118f3d081211ec00380030b2600e46be80df002a00dc2588e171e7611548eb87870f962104010852109c6139c79f8e750aa605147508fad1d9100e60178f3900463cf4204847b0006164c0a381551cea3a6c76485b909ce3ecc0d880e30b461d7c148800f0f8a398415e80c6806f000c2c980df002a03ac258403180463cf420480070006164c40e878522a2139c0bd8e751afa05148eb8ec9011a385a017c02f006235f2017c0371c2e00bc1c680231e7a001c0018593083e475c3c58839000a115422c8f3b0106123449f8039062a1b3c0238f430da23d0421282b507e9011e2c98001044e3d046848f2b055a033c0f880c88073000423e847f1e7e3d0c2c185870d820ff2002c0231e7a107c8eb878b10721e1c3e587830f1e034c0018593096211f423c8f3f1e76154c04182371d423cac7d680051d9100de0118f3d006235f406f841f01560052018c04d0002109c0394015800e000476380231e7a000c2c980df083e) (ReplayFast.packedGroup 6 0x1fd41a8830b061a088c1218135000e3d7410c837b01920a9c6b540078ae6356405f8e4b05e60bc417c854103ea462c9928007005600b2021c3031c960ba41a882df0f460c2c1118245048605246cc82f90086058489d406b8606015c00a806f172200fe29b9192802302c463b8b91068e006438a8011015e00fc0ba908315aa027c0358030815f1ff440480ae80230c0c0088cbd015e096445440b18e2a18c4397888b102202be3a68a4b12ea2e42052c12b011a1192009c027002500d65f48a7713ea0d04481844b174a02940118765006a498464b8cc307be49cc5aa8edd05d63692052cba517d20d04355813f25da08c49398b5481470b3c397406f8e5600c400f809d00ae18dc00a80a500de199407c80a307960aa47c381f5024644ec77085ad1b9e3c6472582f106223e847b3835d04a641a47b640a5813a005402b904f003e2f3a051c09d00ae04c404e801500ae15cc29d901503ea06942a885b0813f18f44629264813b31dc00f80110e56015404e80970aee04c480b917d0252145439788810ffa2d3404f81d71fda2e7204fcdaf0349027600f8bde812f01945a640558c3a015204ac3a1074604f4018408982564bfa038c05717bd0196181805717be0c0c02b806514ce1df45ce40658606004403280710042095c5fa40718606015c65740658e2a0c0c02b872f1116204403289670fba0d82032c7150606015c39788810ffa00445338caf058a32e46558259175a2e7201ec2290079013662b8c74809715b4355809d088e0eac239404982ba058c2d689248063012c01880490eb60cbc2a1873d0e3a3052024d273003e2ecc02680310e3a083c032804918221c345198b1d183e0b14346928116e501260268049055e00c2032c0710031013660a804b8be249cc5198b1d045249cc0328030809328cc02580310eaa4a6460f801f00920b145d9404980961aa400f927316ae00c43aa9299183e304438686ab0d0601345b9927f0092271404f8bfc809b007c5d9404b8096007c5d98ab90d32306c519804d18222dcc018825507d23052038c0750061012e00f804a809b007c3aa80311a9a012e16f80a524e6007c0188b57009901265f884a9180d00c60188c2124e612fa01ad17b012900ce53b821d1975007666d816519c5003600686a9003a01241468217006611340af82fa80670124354801d03da1924006828f1fb60a3410b8313006a155432b8655012e00cc012927302ae3b741a88c5f1db63c4c6df8f45048a02ba024c01d001a025c35491c7120e0d9416c821f0dce09242fb4035801a1aa42ba83c308e9007601a9273003900d60068f9b08d611a41e885f6803b195c2d6800d0d5200743738da70145007632486a9003a47848fa8f5a803b195404b8011001a00cc32b801d06fe057c226401d80223c0462f808914ed003693986570caa028c00683e7121e007436f86e723ea471c0258e67230202e4913826c803b00cc32a8657012e02d400683e7121e028c00e82d91cce3a4410f86a900e2178c012864912320d4476e85f706de00d4669854d05fe1c0408c80b0803b1aa405180970caa01c432480250cae003401980c3238e399c8d68f071dba29dc6ab80491dda00747964049998601241148b0d03b6265205ac6a90c9202d4061d1e10c1213b48fa86ee816b195c01980250caa19240008049016a000466182291636128c59440b5804a195453b40a3828217241af91fb0baa25ca04bc01f0cae4aa2035c54100d501be93983c90d3249cc7e68056800f001c037809704e2008204bc207042900761278d7e800b00740024081803a1c5a03dc01d209101e617b912080ef1d646854075865e4742032c32f001100f61958008806b1a6c47f401da4e6233c01e888100ca007497d894900ea239c38a8fbf0e5e18e4321894f128a244c16b8033006a42d203ac01d007a22048f988e6807b24bc47687fd007a01dc01f808080cb007401e835b067900f6480803d003a04cc0128944807b0c8c480401d807a240400e88d5119e01941a0807700ea01e415f807b012e09f43a481970f86203c838407b857e01ec032895300f2076c05180b51c122e6205ac05912a5028e46f80598eb6150c02c40978fd22034838407b864e254a032c0651175007647680651176254c032807b125e15a44a1875b0a720ddc00e820080f701ec03b80750f7e24bc040cb6f11cd01ee01e890080cb254c01e858b00ca174447688d5120222e403b88e7068e48943fe880918aa233a032c0b500ca1554051807b00f20064040890111da25144a5833910c90206355844b1c8501964a1856d2532025a015c69f02fe01940be802b010208ca05ac4c11cc5028e05186a52341028e4a1894f013a12a448e4097923a12a44a7408d85e20bfa01ec95300370cdc96440158bae1cac00a801b1162128c2eb80150e5604cc1e4808d0146015c26d84c1211e22c431b801b0d260e8401e869f1ac22e64397888111161ff4408809717ae316c5a240978e5604cc1e4808d0146015c2bb80b50039023600d8693006e015c051801501f2023455a83a3007a2b64080836c811b006c01b801509462ae200dc03701f22b1c00a85d70e5622c402b83c9014604cc8fc84c10aee007434f872b002a030c00d8097025e0c5c73c808d051e06ac4708165089e456406990370eca1b9c23340c380ae)) (q (ReplayFast.packedGroup 6 0xd4200ac12503ea4054992805d0aa216da006c01500120084006813123f215dc04681a909b200340108d9301ce02bc9398351003a288c91080710072035401a4039a232364c02784d1026247e404681a91d8a15dc0c283d707a21b9c0698d991b52347c6e280e50f2e05940a98f9701b634e46de81b101ea07143d28114806b00846c9804f09a2034c6e1401d801a413c010401580420034098826f23f20054028801380423dbc26d904f026247e42bb919302ca06ac0428e51011e1304009908f219a386c8ac40159a560082006c015006e007401a80e700d2001c386800d004202bc53780a8806b0054018c02b01ce024403780ab004200c45b7804c8063039c03480070e1a015c7e8402b81ce00f200ec015003a002407380070e1a019416f8017006e00cc06f401d8056005402980e700fe02ac0038021007a00dc00b80090066021c00e803b006a028c2de84630bbe395421e885d06ba15a42608038803b005c0048037010e00cc073803d000e1c3401083a1012a008c00e8281057e00fa00ec0210ad21304053801d09ad00ae00a805301ce01fc0558007004200c401e8037002e0024043803300960e8404a802b004646fc404805f0f82043c05a404b81ce00f4003803b006a028c04c803e80731f0c634855a806b021c9308cab087a0964417808280630054073807f007a00dc00b803900120b0c1b088090fce00cc18740158156039c01a807f015e005400480e700420224003803d00720b0c1b08031102200cc0334015806a002401a80150022012c00385bf01ce01fc0108089015600fc06180c0802b0084044800709b6025c0048257014602f42798014812f216402580e700fe02ac003870d15120022025c0210112136c0258257013d00d605780970042022433280e700d2001c386803501ce064c05440af81ce02ba04bc3d7012e028c01092730c2e37ea04bc0210112136c04b40eb8016396a03ec07d0aea136c260844b1e9203a6225915881cf331401040b186721d140588c4b20a5031605180c5007d038e3498036801b1a4c34480070022003425640df99ce0a0206ec55b1c16155a01dc011009600ea06dcd5f01a63b6206cc12b00860aaa01ac687006a004206bc4c908a2156a019c033001100c6200803081ab102c01840d3881a00c2067c4170061031e2108030818718ec01840bf883e00c205ec3dd006102d62b18341119102c63a2887a815f49cc02640ab804229940158563002d02a6015803d0bce005a003c007197500d600380348067001c0194023800e008a051c0071985027e0038286813b001c13a4097800e0ae2048c00707c901fe003821a80e3001c13b406f800e09aa035c00705c101a6003931680cb001c29f4057800e4bb2029c00715cd01360038edc8097001c7064043800e255201fc00714ed00f60038be88073001c6654037800e314a016c007174900ae0038ca8804b001c5aa4021800e322200bc00713e900560038a508023001c664400995ee001e0128011000e005465792fb10fe1fd45ce80170ba22d34114871900120cac3ee4017a4e6009400a8011000e2d34657803d00c9005600a8021004a001c939809d005614ac0128017002a001c939809d00561504034402b804a005c00a802b000e49cc04e802d05ae053c1f7818b004205a46958e4b0032185c75d861d056100b600a8025000e49cc04e8039004a001c00a92730e56013400c8df9013a00ac010802d19561ae432883c0805b00540c58017004a001c0a781691d76367200ac025000e49cc04e80890029005e0128007005649cc04e802d1dd2122400b402d831600ac7748025000e49cc04e85cd006e454c144802d002d00de0129273000e1f7401580370d5a1ae4008800719722e745ef8bf525e60ce436c4037804a001c939802b1dd21a7c04e85cd002244d4125867904b2098c1088451089e00dc37f870f0e4600fc30a804302b6012c032811d18ae486c5ce404b800e2d32021d273004a00dc37f8007012e00ac2e6869f0cf2113c228824b04c644d4774872b008500fe00387dd013a1cac30e86510e5e222c408803f008715b48f4876503f21c8406780911d6100de01585cd0d3e19e4227845124e6092c1088263004a001c3ee8ee9013a0044309861b021a187432883ef1bf21cbc4458811006e159c01f81f90b62153c2a98ff125623ada01fc00700ca01c44b38807169500de395876523d20082015c025015600560038c768023001c0128a66800f001c26080070bae00fc03789e300ad001e0159273002a015c0ce8e29002202a49398133006e2c040038a1a806f0044939802b07921a7c0548b2b0e2a1cbc440888b0ffa18a2008c03724e6015c0158015033a38a49398133179e0ce43a2869300ae00ac00a819d0e16028c4408869166e00446434037a4e6175c0358afa805b012c1328481005900ae01f8043006e03e401540438086164c9398014808702f45708053005702f4015803f8ba202f2015c5d700de150407e8068800f175c31c8715060601bc099801500ae1cbc43f87f5000e00fc0c2830306a2392c174823b1e063c5418682f9026a15040fa8e4902d63c4c76180f5086606c48198f0e800f1c5431c83030266015c00a857307923564397887f0fea01fc10e8d2b008609042b98d59017e1a7c1818e4b0e0a0ba438a872f10fe) (ReplayFast.packedGroup 6 0x7065e444c00980070002001400b800f001633c46798003047e002403a80110a8a3f2c00c8659001a05241ba8218801b295453a8a210a5e297c04990988013001c03b80008007001c3298001802e49f4003801b001a000c1f8800f001236a400f8001002a3dcc010802f06f6343c00e401587e2003c00a4021800e000c53a800f001236a400f80bf018e034c7bc8f7d1eea0ecc735837b25c9006e00383f1001e002400d8da8801b001c00783f1001236a40068f750042006e05f8060801b0fc4007800901a636a2002c00f0be2001400483f11b52003400d80219dee033c7b9400d800a0fc400480170be208fc000800f00423dfc89b85f51c6a3df4011865f0bee08640064023a596001a010c0070be2006c24a92cb0d95006e0078009003a36a2002c007002e17c411f8001001e002c00284e1201e482c7348e730ea6006c80f8021230e3dfc89b82a307da10b48868507046a36a47b98e7f01a2438c23f90d90f023a9c409855304563dda010c5f1001e032c0d681cf03a6072406486cb1d4e39fc7688f5d1efe03ec070829508fe01ea00dc007000a403c1a88007000a14c426d800f00163de47bd859518d9001600385f1002e003c01080232592344400286cb05ee125c24a845c800b001c01192c90042005c2f8823f0002003c005801b2402009403c84930b223e147bf8f791eee42ec0d68ed1054617d42428f73000a3df42168da8804b001c2f880210046006c9008025039615742ac86ff04f500960108023003617c400780251ef239fc2728f7a804b001c00b920125920bdc1ab83fd039a0e5a00dc0072592005c2f8823f0002003c0059137032201e400d4021800e17c40108545000e005c007800b259234443658c8f05ee125c0154021800e005c007800b0042008c9648025032200ac6474021800e00842a28025800e005c2f8823f0002003c00592c900f2323c89b84931f0a3352010c00b0042008c64780250b32167c7ca4025800e4b2400b800f004e3dfc0128ed6804f001c68892c9002e17c411f8001001e17d4013842d08fe00a4015cf7b0b2a3de2014c0072592005c783835705ca06b40e388c71cda02046ae4027802e003c7be8ed5004b071c1ab40238a8a001a010c007002e17c411f8001001e002c7ce8c8f226e15140038001259216842cb8357038e3b4c2fc8ed6803700042d08f9d09ca3a0200bc007002e0fc44618350802f001c066800f003600246d480171ef214d406780d31ee639ac7ba401d81a63dd200dc01100163f2c6b98007001e151403a800b19aa31b200bc00f001202fc6d440158012033c6d4401386a2004600d8006801f001c00d9273000e01d4120400d9fae29b2005c059000d0026004800700820284003800b00ea16b405980b9016e03b4036800d0a6a4b043a983c5001e0054008814703a9004600385350a5a1c7c93983db05fa48fc2848eb707e6004a007c007016e0f14007852d0e3e03b42d6801f017602e405992732186131c91f801124c6051c17e87051d6e035c364893700260904939801f06a23352009d273003e0d4416d8df313ca0002008c3951d6e225a006c00701da0034728856700c50036003800d01da02dc03a85ad24e6007c1a885b10022051c8c6801505b6004c7f581ba802b49cc00f8351048235d2009d273003e0d4416d805b1c02277a008c0ed001a01b405b80b324e605b40a180270051003600380ed01a202dc05c800b0e6a05742a18e51001a0bf40ae927302a216b400f83510e0e44ac91f80111be6004c0b78d87090e25b40008ea71cfe08947f94013a4e6265a008c01f24e60124973400d800e394439a80bb016e3fac95c870722561572005c301000e0ed48cc8045022e057403987410e7e02dc72887530dfe060c2ab4009865e001e01080d9004200342b484c1000e14f426b40078042039c0088017001202ac003870d0122002c01b869300d2224c3e18023001a004c0ca810f225d004e015800b006e001c3498011001202ac07380910e1a01a4010856909820e8400683ad077e008c829804d10f2216c021817501ba0cd406240098022005c07380910156001c00580370d260034015870d0042004c51881d700d200b444990530f8600540048033010e09fc1988196802b008453780138022002c0184011804234ac006c01100d20034057800b000e1c3407380e301510046010800d001649cc09880af005a027401085690056002c003870d006e009434980b0801b0034008875f004215bc29d85ae801b002c008875f004215bc073927306a23a4400984db015e003400a84c30aa24354756853b025617ac72b8e27031a005a00ad0d100410046008800b004200540184011815e01a4005806f01ce00ac003870d002601ac03280ab1fa1002e003870d006a039c034800b003a004434380af015100760108089015e002c2ba800d01ce136c34e80e900fa408431183b90cc23e9a005c01d1f8200e435580e7004202242ba84db00160834925809b01490076073801c80170034057800b0cca3e9a01cc03501ce01fc05580210112001c09590d108da0e8401d801101d614ec2ba80388077008409583b1011249cc01a84db011601541fa8fc1001a039c0328665008d00e6351875f1a1a02b42a78112806b047c010401da4e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30190 : (runProg 6 (evenMask 217) (s30190,get4 s30190 0) p30190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h40 h42 h63 h64 h76 h82 h84 h90 h93 h94 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z803 76),(R Z5069 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u40 Z1819 40),(R (R Z5679 u63 63) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2640,Z6923,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1102,(R Z5212 u42 42),Z1102,Z1102⟩,⟨(R u7 Z1990 7),(R Z5784 u42 42),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2771 u125 125),(R Z7250 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4467 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5432,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2226,Z6718,Z2226,Z2226⟩,⟨(R u121 Z2957 121),(R Z7520 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u109 Z638 109),Z4935,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1659,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1659,Z1659⟩,⟨(R Z2426 u63 63),Z6810,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3351,(R Z7741 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R Z5122 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u40 Z1837 40),(R (R Z5707 u63 63) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2668,(R Z6993 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z295,(R Z3903 u84 84),Z295,Z295⟩,⟨(R u7 Z1146 7),(R Z5237 u42 42),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2038 40),(R (R Z5846 u63 63) u127 127),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u126 Z2809 126),(R Z7322 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4554 u42 42),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1393,Z5455,Z1393,Z1393⟩,⟨(R Z2267 u12 12),Z6740,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z3048 121),(R Z7550 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z689,(R Z4972 u93 93),Z689,Z689⟩,⟨Z1712,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1712,Z1712⟩,⟨(R Z2477 u64 64),Z6835,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3390,Z7774,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R (R Z5151 u42 42) u84 84),Z969,Z969⟩,⟨Z1894,Z5740,Z1894,Z1894⟩,⟨Z2685,Z7069,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z326 71),(R Z4146 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1195,Z5264,Z1195,Z1195⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5867 u63 63) u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2864,(R (R Z7401 u28 28) u82 82),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4670 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1516 62),(R (R Z5480 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u76 Z2286 76),Z6760,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3123 u122 122),(R Z7595 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4992 u42 42),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,(R Z5608 u42 42),Z1754,Z1754⟩,⟨(R u57 Z2518 57),Z6853,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R Z5179 u84 84),Z1047,Z1047⟩,⟨(R u40 Z1940 40),(R (R (R Z5760 u42 42) u63 63) u127 127),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2716 u84 84),Z7155,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z342 7),Z4350,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1231 u84 84),(R (R Z5297 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2189,Z6059,Z2189,Z2189⟩,⟨Z2911,Z7466,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4911 u42 42) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5516 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2362 62),Z6785,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3305 126),(R Z7693 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z780 u12 12),Z5023,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1787,Z5644,Z1787,Z1787⟩,⟨Z2586,Z6873,Z2586,Z2586⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5089 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1823 40),Z5693,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2646,(R Z6936 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z268,Z3863,Z268,Z268⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5222 u93 93),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1996 7),(R (R (R Z5788 u42 42) u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2780 62),Z7261,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4485,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z5437,Z1358,Z1358⟩,⟨Z2236,Z6724,Z2236,Z2236⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7525 u28 28) u82 82),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z654,Z4954,Z654,Z654⟩,⟨(R u1 Z1669 1),(R (R Z5546 u42 42) u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2432,Z6815,Z2432,Z2432⟩,⟨Z3357,(R Z7748 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R (R Z5128 u42 42) u84 84),Z926,Z926⟩,⟨Z1852,(R Z5713 u42 42),Z1852,Z1852⟩,⟨Z2673,Z7007,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z306 7),Z3931,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5243,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2044 40),(R (R Z5852 u63 63) u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 Z2816 126),(R Z7355 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4578 u42 42),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),Z5462,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2272 76),Z6745,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3069 u127 127),(R Z7568 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4977 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1736 u42 42),(R Z5588 u42 42),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2490,(R Z6839 u28 28),Z2490,Z2490⟩,⟨Z3422,Z7791,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R (R Z5155 u42 42) u84 84),Z976,Z976⟩,⟨Z1903,(R (R Z5746 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2693,(R Z7086 u82 82),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z330 71),(R Z4170 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1205,(R Z5268 u42 42),Z1205,Z1205⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5871 u63 63) u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2875 u127 127),(R Z7413 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4707 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1555,(R (R Z5493 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u109 Z2323 109),Z6764,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 Z3191 62),Z7610,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z740 71),Z5006,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,(R Z5613 u42 42),Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6857,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3471⟩⟩,⟨⟨⟨Z164,Z3806,Z164,Z164⟩,⟨(R Z1073 u93 93),(R Z5184 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1957,(R Z5771 u42 42),Z1957,Z1957⟩,⟨Z2735,Z7181,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4382 u42 42) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R Z5302 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2204,(R Z6367 u82 82),Z2204,Z2204⟩,⟨(R Z2925 u104 104),(R Z7490 u82 82),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4918 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1637,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1637,Z1637⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6790,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3319,Z7704,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5041 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1793,(R (R Z5652 u63 63) u127 127),Z1793,Z1793⟩,⟨(R (R Z2608 u82 82) u122 122),Z6881,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,(R (R Z5697 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2660,(R Z6950 u82 82),Z2660,Z2660⟩⟩,⟨⟨Z287,Z3873,Z287,Z287⟩,⟨Z1129,(R Z5229 u93 93),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5804,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2787 62),Z7275,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4510 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1368,(R Z5444 u42 42),Z1368,Z1368⟩,⟨Z2240,Z6730,Z2240,Z2240⟩,⟨(R u57 Z3020 57),(R Z7532 u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z664,Z4960,Z664,Z664⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5550 u42 42) u63 63) u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u127 127),Z6821,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3375,(R Z7753 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5136 u84 84),Z940,Z940⟩,⟨Z1859,Z5718,Z1859,Z1859⟩,⟨Z2677,Z7046,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z317 7),Z3963,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5247,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u40 Z2052 40),Z5857,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2832,Z7368,Z2832,Z2832⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4588 u42 42) u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1461,(R Z5468 u42 42),Z1461,Z1461⟩,⟨Z2276,(R Z6750 u82 82),Z2276,Z2276⟩,⟨(R (R Z3094 u28 28) u64 64),Z7584,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4981 u42 42),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z5593,Z1743,Z1743⟩,⟨(R Z2502 u104 104),(R Z6844 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3428,Z7801,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z983,(R Z5163 u84 84),Z983,Z983⟩,⟨(R u109 Z1914 109),(R (R Z5751 u63 63) u127 127),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2698,Z7111,Z2698,Z2698⟩⟩,⟨⟨Z334,Z4206,Z334,Z334⟩,⟨Z1212,(R Z5274 u42 42),Z1212,Z1212⟩,⟨Z2173,Z6003,Z2173,Z2173⟩,⟨(R u40 Z2884 40),(R Z7444 u28 28),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4730 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5505 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u109 Z2334 109),Z6775,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u126 Z3201 126),Z7628,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5014 u42 42),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,Z5618,Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6862,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3829,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1077,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1077,Z1077⟩,⟨(R Z1974 u104 104),(R Z5775 u42 42),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2748,(R (R Z7205 u28 28) u82 82),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z368 71),Z4423,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5309 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2210,(R Z6533 u28 28),Z2210,Z2210⟩,⟨(R Z2929 u104 104),(R Z7497 u82 82),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4923 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1642,(R Z5529 u93 93),Z1642,Z1642⟩,⟨(R u126 Z2388 126),(R Z6795 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3325,Z7716,Z3325,Z3325⟩⟩,⟨⟨Z794,(R (R Z5050 u63 63) u127 127),Z794,Z794⟩,⟨Z1803,(R (R Z5662 u63 63) u127 127),Z1803,Z1803⟩,⟨Z2613,(R Z6891 u28 28),Z2613,Z2613⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,Z5703,Z1833,Z1833⟩,⟨Z2664,Z6965,Z2664,Z2664⟩⟩,⟨⟨Z291,Z3877,Z291,Z291⟩,⟨(R u7 Z1139 7),(R Z5233 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2031 40),Z5839,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u126 Z2800 126),(R Z7297 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4526,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1379,Z5450,Z1379,Z1379⟩,⟨Z2248,Z6735,Z2248,Z2248⟩,⟨(R u57 Z3033 57),(R Z7544 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z678,(R Z4966 u93 93),Z678,Z678⟩,⟨(R u65 Z1701 65),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u40 Z2463 40),Z6830,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3384,(R Z7765 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z5145 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1869 u104 104),Z5734,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2681,Z7055,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z321 71),Z4094,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5257 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 Z2056 40),(R (R Z5861 u63 63) u127 127),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2852,Z7379,Z2852,Z2852⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4618 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1504 62),Z5474,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2280,Z6755,Z2280,Z2280⟩,⟨(R Z3118 u122 122),(R Z7590 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z719 7),Z4987,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,Z5601,Z1750,Z1750⟩,⟨(R Z2506 u104 104),Z6848,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3445,Z7830,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5175 u84 84),Z1023,Z1023⟩,⟨(R u40 Z1928 40),(R Z5756 u42 42),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2706,Z7143,Z2706,Z2706⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4330 u42 42),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1224,Z5293,Z1224,Z1224⟩,⟨(R Z2185 u122 122),Z6023,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2900 u64 64),Z7454,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4906 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5510 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6780,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u126 Z3301 126),Z7669,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z768,(R Z5018 u42 42),Z768,Z768⟩,⟨Z1767,Z5635,Z1767,Z1767⟩,⟨Z2576,Z6867,Z2576,Z2576⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3839,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5208 u93 93),Z1088,Z1088⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5780 u42 42),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R Z2766 u125 125),(R Z7228 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z395 1),Z4441,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u90 Z1317 90),(R Z5418 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2221,Z6714,Z2221,Z2221⟩,⟨(R u57 Z2942 57),(R Z7508 u82 82),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z621 u45 45),Z4931,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1653 u94 94),(R Z5536 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2394 126),(R Z6804 u82 82),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3333,(R Z7737 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z799,(R Z5060 u84 84),Z799,Z799⟩,⟨Z1815,(R Z5669 u42 42),Z1815,Z1815⟩,⟨Z2632,(R Z6918 u82 82),Z2632,Z2632⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,(R Z5070 u84 84),Z808,Z808⟩,⟨Z1820,Z5687,Z1820,Z1820⟩,⟨Z2642,Z6925,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z5215,Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R (R (R Z5785 u42 42) u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2772,(R Z7253 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z421 65),(R Z4474 u42 42),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z5433 u42 42),Z1341,Z1341⟩,⟨Z2230,Z6720,Z2230,Z2230⟩,⟨(R u121 Z2961 121),(R (R Z7522 u28 28) u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4936 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1663 1),(R (R Z5542 u42 42) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2428 109),Z6811,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3352,(R Z7742 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5123 u84 84),Z917,Z917⟩,⟨Z1846,(R Z5710 u42 42),Z1846,Z1846⟩,⟨Z2669,(R Z6994 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z296,Z3915,Z296,Z296⟩,⟨(R u7 Z1148 7),Z5240,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2041 40),(R (R Z5849 u63 63) u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z2812 126),Z7325,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4562 u42 42),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 Z1421 90),Z5457,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2269,Z6741,Z2269,Z2269⟩,⟨(R u121 Z3058 121),(R Z7551 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z696,(R Z4973 u93 93),Z696,Z696⟩,⟨Z1724,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1724,Z1724⟩,⟨Z2481,Z6836,Z2481,Z2481⟩,⟨Z3413,Z7778,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R (R Z5152 u42 42) u84 84),Z971,Z971⟩,⟨(R u109 Z1899 109),Z5741,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2686,(R Z7072 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4150 u42 42) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,Z5265,Z1197,Z1197⟩,⟨(R u121 Z2117 121),(R (R Z5868 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2872 u127 127),(R Z7402 u82 82),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z545,(R (R Z4671 u63 63) u127 127),Z545,Z545⟩,⟨(R u62 Z1520 62),Z5488,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2287 76),Z6761,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),Z4996,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,(R Z5610 u42 42),Z1755,Z1755⟩,⟨(R u57 Z2522 57),Z6854,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨Z1053,(R Z5180 u84 84),Z1053,Z1053⟩,⟨Z1949,(R Z5768 u42 42),Z1949,Z1949⟩,⟨(R Z2717 u84 84),Z7156,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4358,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1232,Z5299,Z1232,Z1232⟩,⟨Z2194,(R Z6063 u28 28),Z2194,Z2194⟩,⟨Z2913,Z7470,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z590 76),(R Z4914 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5517 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2364 62),Z6786,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3306 126),(R Z7694 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z782,Z5036,Z782,Z782⟩,⟨Z1788,(R (R Z5646 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2589,Z6878,Z2589,Z2589⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R Z5092 u42 42) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1824 40),Z5694,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2647,Z6937,Z2647,Z2647⟩⟩,⟨⟨Z269,Z3864,Z269,Z269⟩,⟨(R Z1126 u94 94),(R Z5224 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),Z5796,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2781 62),Z7262,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4486,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),Z5438,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2237,Z6727,Z2237,Z2237⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7529 u28 28) u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z656,Z4955,Z656,Z656⟩,⟨(R u1 Z1672 1),(R (R Z5547 u42 42) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z6816,Z2434,Z2434⟩,⟨Z3359,(R Z7750 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,(R Z5132 u84 84),Z928,Z928⟩,⟨Z1853,(R Z5714 u42 42),Z1853,Z1853⟩,⟨Z2674,Z7014,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z314 7),(R Z3935 u42 42),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z5244,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2047 40),Z5854,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z2818 126),(R Z7358 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4582 u42 42),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5463 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2273,Z6746,Z2273,Z2273⟩,⟨Z3071,(R Z7578 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1739,Z5589,Z1739,Z1739⟩,⟨Z2493,(R Z6840 u28 28),Z2493,Z2493⟩,⟨Z3424,Z7792,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z977,(R (R (R (R Z5156 u42 42) u63 63) u84 84) u127 127),Z977,Z977⟩,⟨(R u109 Z1905 109),Z5747,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2694,(R Z7088 u82 82),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z331 71),(R Z4178 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,(R Z5270 u42 42),Z1206,Z1206⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5872 u63 63) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2876 u127 127),Z7416,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4719 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1558,Z5496,Z1558,Z1558⟩,⟨(R u109 Z2325 109),Z6766,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 Z3192 62),Z7614,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z742 71),Z5008,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,(R Z5614 u42 42),Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6859,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3472⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3818,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1074 u93 93),(R Z5185 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1968,(R Z5772 u42 42),Z1968,Z1968⟩,⟨Z2741,Z7185,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4384 u42 42) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5304,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z6409 u28 28),Z2207,Z2207⟩,⟨Z2926,(R (R Z7491 u28 28) u82 82),Z2926,Z2926⟩⟩,⟨⟨(R u76 Z594 76),(R Z4919 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1638,(R Z5521 u93 93),Z1638,Z1638⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6791,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3320,Z7708,Z3320,Z3320⟩⟩,⟨⟨Z788,Z5043,Z788,Z788⟩,⟨Z1794,(R Z5653 u42 42),Z1794,Z1794⟩,⟨(R (R Z2610 u82 82) u122 122),Z6882,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z5102 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1829 40),Z5700,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2661,(R Z6952 u82 82),Z2661,Z2661⟩⟩,⟨⟨Z288,Z3874,Z288,Z288⟩,⟨(R u7 Z1132 7),(R Z5230 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R (R Z5806 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),Z7276,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4511 u63 63) u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1369,Z5445,Z1369,Z1369⟩,⟨Z2241,Z6731,Z2241,Z2241⟩,⟨(R u57 Z3021 57),(R Z7535 u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z665,Z4961,Z665,Z665⟩,⟨(R u65 Z1695 65),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6822,Z2454,Z2454⟩,⟨Z3376,(R Z7755 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,(R (R (R Z5137 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨Z1860,Z5719,Z1860,Z1860⟩,⟨Z2678,Z7049,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3971 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5248 u42 42),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z2053 40),Z5858,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2848,Z7370,Z2848,Z2848⟩⟩,⟨⟨(R u90 Z486 90),Z4594,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1469,(R Z5470 u42 42),Z1469,Z1469⟩,⟨(R u76 Z2277 76),Z6751,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7586,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4984,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R (R Z5597 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2503,(R Z6845 u28 28),Z2503,Z2503⟩,⟨Z3430,Z7813,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R (R (R Z5164 u63 63) u84 84) u127 127),Z986,Z986⟩,⟨Z1920,(R (R Z5752 u63 63) u127 127),Z1920,Z1920⟩,⟨Z2700,Z7121,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z335 7),(R Z4214 u42 42),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,(R Z5275 u42 42),Z1217,Z1217⟩,⟨Z2177,Z6005,Z2177,Z2177⟩,⟨(R u40 Z2888 40),(R Z7446 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4731 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5507 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u109 Z2336 109),Z6777,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u126 Z3202 126),Z7639,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5015 u42 42),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,(R (R Z5624 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6863,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3495⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3830,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R Z5190 u84 84),Z1079,Z1079⟩,⟨Z1975,(R Z5776 u42 42),Z1975,Z1975⟩,⟨Z2757,(R Z7208 u82 82),Z2757,Z2757⟩⟩,⟨⟨(R Z386 u104 104),Z4425,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5310,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2216,(R Z6535 u28 28),Z2216,Z2216⟩,⟨(R Z2930 u104 104),(R Z7499 u82 82),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u76 Z598 76),Z4924,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1649,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1649,Z1649⟩,⟨(R u126 Z2390 126),(R (R Z6796 u28 28) u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3326,(R Z7733 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5053 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1805,(R Z5663 u42 42),Z1805,Z1805⟩,⟨Z2616,Z6892,Z2616,Z2616⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z859 u82 82),(R Z5116 u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1834,(R (R Z5704 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2665,Z6978,Z2665,Z2665⟩⟩,⟨⟨Z292,Z3878,Z292,Z292⟩,⟨(R u7 Z1141 7),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2032 40),Z5840,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u126 Z2803 126),Z7298,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 Z472 90),Z4546,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1388,Z5452,Z1388,Z1388⟩,⟨Z2250,Z6737,Z2250,Z2250⟩,⟨(R u57 Z3034 57),(R Z7546 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z679,(R Z4967 u93 93),Z679,Z679⟩,⟨(R u65 Z1703 65),(R Z5573 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2467,Z6831,Z2467,Z2467⟩,⟨Z3385,(R Z7766 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1870 u104 104),Z5736,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2682,(R Z7058 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4119 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5258 u42 42),Z1182,Z1182⟩,⟨Z2083,(R (R Z5862 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2854,Z7381,Z2854,Z2854⟩⟩,⟨⟨(R Z518 u12 12),Z4654,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1509 62),Z5475,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u76 Z2281 76),Z6756,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3119 u122 122),(R Z7591 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z720 7),Z4988,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,Z5602,Z1751,Z1751⟩,⟨Z2507,Z6849,Z2507,Z2507⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z5176 u84 84),Z1032,Z1032⟩,⟨Z1931,(R Z5757 u42 42),Z1931,Z1931⟩,⟨Z2709,Z7145,Z2709,Z2709⟩⟩,⟨⟨(R u7 Z339 7),Z4334,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,Z5294,Z1228,Z1228⟩,⟨(R Z2186 u122 122),Z6043,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2905,Z7457,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4907 u84 84) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1606,(R (R Z5511 u42 42) u93 93),Z1606,Z1606⟩,⟨(R (R u109 Z2346 109) u125 125),Z6782,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u126 Z3302 126),Z7672,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z774,(R Z5019 u42 42),Z774,Z774⟩,⟨Z1770,(R (R Z5637 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2581,Z6870,Z2581,Z2581⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1098,Z5209,Z1098,Z1098⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5781 u42 42),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2767 u125 125),(R Z7238 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4442,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5421 u42 42) u93 93),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2222,Z6715,Z2222,Z2222⟩,⟨(R u57 Z2948 57),(R (R Z7512 u28 28) u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z623 u45 45),Z4932,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1654 u94 94),(R Z5537 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2401,Z6807,Z2401,Z2401⟩,⟨Z3335,(R Z7738 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z800,(R Z5062 u84 84),Z800,Z800⟩,⟨Z1816,(R Z5670 u42 42),Z1816,Z1816⟩,⟨Z2634,Z6919,Z2634,Z2634⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5071 u84 84),Z811,Z811⟩,⟨Z1821,Z5691,Z1821,Z1821⟩,⟨Z2644,(R Z6932 u82 82),Z2644,Z2644⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1118,Z5220,Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R Z5786 u42 42),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2774 62),(R Z7254 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4477,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨Z2232,(R Z6721 u28 28),Z2232,Z2232⟩,⟨(R u121 Z2962 121),(R (R Z7523 u28 28) u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,(R Z4952 u93 93),Z652,Z652⟩,⟨(R u1 Z1666 1),(R (R Z5544 u42 42) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2429 109),Z6812,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3353,(R Z7744 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z5125 u84 84),Z922,Z922⟩,⟨Z1847,(R Z5711 u42 42),Z1847,Z1847⟩,⟨Z2670,(R Z6995 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z297,Z3923,Z297,Z297⟩,⟨(R u7 Z1149 7),Z5241,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2042 40),Z5850,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u126 Z2813 126),Z7346,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4566 u42 42),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5458,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2270,Z6742,Z2270,Z2270⟩,⟨(R u121 Z3059 121),(R Z7553 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4975 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1734 u42 42),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2486,Z6837,Z2486,Z2486⟩,⟨Z3415,Z7779,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3750,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R (R Z5153 u42 42) u84 84),Z973,Z973⟩,⟨Z1900,(R (R Z5742 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2689,Z7073,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z328 71),(R Z4154 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1200,Z5266,Z1200,Z1200⟩,⟨(R u121 Z2119 121),Z5869,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2873 u127 127),(R Z7404 u82 82),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4691 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨(R u76 Z2288 76),Z6762,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7601,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5001 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,(R Z5611 u42 42),Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z6855,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3469⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3801,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1056,(R Z5181 u84 84),Z1056,Z1056⟩,⟨Z1955,(R Z5769 u42 42),Z1955,Z1955⟩,⟨(R Z2718 u84 84),Z7157,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4366 u63 63) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1233 u84 84),Z5300,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2196,Z6067,Z2196,Z2196⟩,⟨Z2917,Z7471,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z591 76),(R Z4916 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5518 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),Z6787,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3315 u127 127),(R Z7695 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z783 u12 12),Z5037,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,(R (R Z5649 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2598,Z6879,Z2598,Z2598⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z5093 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1825 40),Z5695,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2651,Z6939,Z2651,Z2651⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5225 u42 42) u93 93),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u71 Z2016 71),Z5798,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2783 62),Z7265,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),Z5441,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2238,Z6728,Z2238,Z2238⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7530 u28 28) u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z657,(R Z4956 u42 42),Z657,Z657⟩,⟨(R u65 Z1689 65),(R (R Z5548 u42 42) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2438 109),Z6817,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3372,(R Z7751 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,(R Z5133 u84 84),Z932,Z932⟩,⟨Z1854,(R Z5715 u42 42),Z1854,Z1854⟩,⟨Z2675,Z7018,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z315 7),Z3939,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z5245,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 Z2048 40),Z5855,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2825,Z7363,Z2825,Z2825⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4586 u42 42) u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1433 90),(R Z5466 u42 42),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2274,Z6747,Z2274,Z2274⟩,⟨(R Z3092 u64 64),Z7579,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z705,Z4979,Z705,Z705⟩,⟨Z1740,Z5591,Z1740,Z1740⟩,⟨Z2499,(R Z6841 u28 28),Z2499,Z2499⟩,⟨Z3425,Z7799,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R Z5158 u84 84),Z980,Z980⟩,⟨(R u109 Z1908 109),(R (R Z5749 u63 63) u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2695,(R Z7097 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1207,(R Z5271 u42 42),Z1207,Z1207⟩,⟨Z2164,Z5955,Z2164,Z2164⟩,⟨(R Z2877 u127 127),(R Z7434 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4726 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1564,(R (R Z5498 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u109 Z2326 109),Z6771,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 Z3193 62),Z7615,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5011 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,(R Z5615 u42 42),Z1760,Z1760⟩,⟨(R u121 Z2544 121),Z6860,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3475⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3823,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1075 u93 93),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1969,(R (R (R Z5773 u42 42) u63 63) u127 127),Z1969,Z1969⟩,⟨Z2744,(R Z7192 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1250 57),(R (R Z5306 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2208,(R Z6411 u28 28),Z2208,Z2208⟩,⟨(R Z2927 u104 104),(R Z7492 u82 82),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1640,(R (R Z5522 u42 42) u93 93),Z1640,Z1640⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6792,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3321,Z7710,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5046 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1796,Z5659,Z1796,Z1796⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6887 u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5105 u42 42) u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1830 40),(R (R Z5701 u63 63) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2662,(R Z6955 u82 82),Z2662,Z2662⟩⟩,⟨⟨Z289,Z3875,Z289,Z289⟩,⟨(R u7 Z1135 7),(R Z5231 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R (R Z5810 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),(R Z7293 u82 82),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R (R Z463 u12 12) u26 26) u42 42),(R Z4514 u42 42),(R (R (R Z463 u12 12) u26 26) u42 42),(R (R (R Z463 u12 12) u26 26) u42 42)⟩,⟨Z1376,Z5447,Z1376,Z1376⟩,⟨Z2242,Z6732,Z2242,Z2242⟩,⟨(R u57 Z3022 57),(R Z7537 u82 82),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z675,Z4964,Z675,Z675⟩,⟨(R u65 Z1698 65),(R Z5566 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u40 Z2459 40),Z6825,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3380,(R Z7763 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R (R Z5138 u42 42) u84 84),Z943,Z943⟩,⟨(R Z1866 u104 104),Z5732,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2679,Z7050,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z319 71),(R Z4082 u42 42),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5251,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 Z2054 40),(R (R Z5859 u63 63) u127 127),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R Z2849 u63 63),Z7375,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z493,Z4610,Z493,Z493⟩,⟨Z1470,(R Z5471 u42 42),Z1470,Z1470⟩,⟨(R u76 Z2278 76),Z6753,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3105,(R Z7588 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z714 7),Z4985,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R Z5598 u42 42),Z1746,Z1746⟩,⟨(R Z2504 u104 104),(R Z6846 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3441,Z7827,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R Z5173 u84 84),Z989,Z989⟩,⟨Z1924,(R Z5754 u42 42),Z1924,Z1924⟩,⟨Z2703,(R Z7130 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4251 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R (R (R Z5276 u42 42) u63 63) u127 127),Z1222,Z1222⟩,⟨Z2180,Z6007,Z2180,Z2180⟩,⟨(R u40 Z2894 40),(R Z7451 u28 28),(R u40 Z2894 40),(R u40 Z2894 40)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4732 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5508 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6778,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u126 Z3207 126),(R Z7645 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5016 u42 42),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,Z5632,Z1764,Z1764⟩,⟨(R u121 Z2551 121),Z6865,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1080,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1080,Z1080⟩,⟨(R Z1976 u104 104),(R Z5777 u42 42),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2758,(R Z7217 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),(R Z4430 u42 42),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z5311 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,Z6595,Z2217,Z2217⟩,⟨(R u57 Z2938 57),(R (R Z7502 u28 28) u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨Z1650,(R (R Z5532 u42 42) u93 93),Z1650,Z1650⟩,⟨(R u126 Z2391 126),(R Z6799 u82 82),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3327,(R Z7734 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5056 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1813,(R Z5665 u42 42),Z1813,Z1813⟩,⟨Z2620,Z6894,Z2620,Z2620⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,(R (R Z5117 u42 42) u84 84),Z877,Z877⟩,⟨(R u40 Z1835 40),Z5705,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2666,Z6988,Z2666,Z2666⟩⟩,⟨⟨Z293,Z3879,Z293,Z293⟩,⟨(R u7 Z1143 7),Z5235,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2035 40),(R (R Z5842 u63 63) u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z2806 126),Z7300,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z473,(R (R Z4551 u63 63) u127 127),Z473,Z473⟩,⟨Z1391,(R (R Z5453 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2259,(R Z6738 u28 28),Z2259,Z2259⟩,⟨(R u121 Z3046 121),(R Z7548 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z680,(R Z4968 u93 93),Z680,Z680⟩,⟨(R u65 Z1704 65),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u40 Z2469 40),Z6832,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3386,(R Z7767 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R (R Z5148 u42 42) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R (R Z5737 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2683,Z7059,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4120 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1191,Z5261,Z1191,Z1191⟩,⟨(R (R Z2105 u42 42) u45 45),(R (R Z5865 u63 63) u127 127),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z2855,(R Z7398 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z519,Z4662,Z519,Z519⟩,⟨(R u62 Z1510 62),Z5476,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u76 Z2283 76),Z6757,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3120 u122 122),(R Z7593 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z722 7),Z4989,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,Z5604,Z1752,Z1752⟩,⟨(R u57 Z2509 57),Z6850,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1041,Z1041⟩,⟨(R u40 Z1935 40),(R Z5758 u42 42),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2714 u84 84),Z7152,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),Z5295,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2187 u122 122),(R Z6047 u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2908,Z7458,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z587 76),(R Z4908 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1614,(R Z5514 u93 93),Z1614,Z1614⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6783 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u126 Z3303 126),(R Z7688 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z778,(R (R (R Z5020 u42 42) u63 63) u127 127),Z778,Z778⟩,⟨Z1773,Z5639,Z1773,Z1773⟩,⟨Z2582,Z6871,Z2582,Z2582⟩,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1100,Z5210,Z1100,Z1100⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R (R Z5782 u42 42) u63 63) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2769 u125 125),Z7241,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z405 1),Z4443,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2223,Z6716,Z2223,Z2223⟩,⟨(R u121 Z2955 121),(R Z7515 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u109 Z629 109),Z4933,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1655 u94 94),(R Z5538 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2423 u45 45),(R Z6808 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3339,(R Z7739 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5063 u42 42) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1817,(R (R (R Z5671 u42 42) u63 63) u127 127),Z1817,Z1817⟩,⟨Z2635,Z6920,Z2635,Z2635⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R (R Z5692 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2645,Z6933,Z2645,Z2645⟩⟩,⟨⟨Z267,Z3862,Z267,Z267⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5221 u63 63) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1995 7),(R (R (R Z5787 u42 42) u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2777 62),Z7258,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4478,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,Z5436,Z1355,Z1355⟩,⟨Z2233,Z6723,Z2233,Z2233⟩,⟨(R u121 Z2963 121),(R (R Z7524 u28 28) u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,Z4953,Z653,Z653⟩,⟨(R u1 Z1668 1),(R (R Z5545 u42 42) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u109 Z2431 109),Z6814,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3355,(R Z7746 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R (R (R Z5126 u63 63) u84 84) u127 127),Z924,Z924⟩,⟨Z1848,(R Z5712 u42 42),Z1848,Z1848⟩,⟨Z2671,Z7002,Z2671,Z2671⟩⟩,⟨⟨Z298,Z3927,Z298,Z298⟩,⟨(R u71 Z1158 71),Z5242,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2043 40),(R (R Z5851 u63 63) u127 127),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u126 Z2815 126),(R Z7353 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4570 u42 42),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 Z1424 90),Z5459,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2271,Z6744,Z2271,Z2271⟩,⟨(R u121 Z3060 121),(R Z7563 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4976 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1735,Z5587,Z1735,Z1735⟩,⟨Z2487,Z6838,Z2487,Z2487⟩,⟨Z3417,Z7780,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3753,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,(R (R Z5154 u42 42) u84 84),Z974,Z974⟩,⟨(R u109 Z1902 109),Z5745,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2691,Z7075,Z2691,Z2691⟩⟩,⟨⟨(R u71 Z329 71),(R Z4162 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,(R (R Z5267 u63 63) u127 127),Z1203,Z1203⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5870 u63 63) u127 127),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2874,Z7412,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z574 76),Z4698,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1554,Z5492,Z1554,Z1554⟩,⟨Z2289,Z6763,Z2289,Z2289⟩,⟨(R u62 Z3181 62),Z7605,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5002 u42 42),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,(R Z5612 u42 42),Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z6856,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3470⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3803,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1070 u93 93),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1956,(R Z5770 u42 42),Z1956,Z1956⟩,⟨Z2719,Z7179,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4367 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1234 u84 84),Z5301,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2198,(R Z6359 u82 82),Z2198,Z2198⟩,⟨Z2922,Z7472,Z2922,Z2922⟩⟩,⟨⟨(R u76 Z592 76),(R Z4917 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5519 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6789,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3317,Z7701,Z3317,Z3317⟩⟩,⟨⟨(R Z784 u12 12),Z5038,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1792,Z5650,Z1792,Z1792⟩,⟨(R Z2607 u122 122),Z6880,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R Z5095 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,Z5696,Z1827,Z1827⟩,⟨Z2656,(R (R Z6949 u28 28) u82 82),Z2656,Z2656⟩⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5228 u93 93),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z5801 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2786 62),Z7274,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z440,Z4506,Z440,Z440⟩,⟨(R Z1365 u28 28),(R (R Z5442 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2239,Z6729,Z2239,Z2239⟩,⟨Z3018,(R Z7531 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z663,Z4959,Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R Z5549 u42 42) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2440 109),(R Z6819 u28 28),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3373,(R Z7752 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3679,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R Z5135 u84 84),Z938,Z938⟩,⟨Z1858,(R (R (R Z5716 u42 42) u63 63) u127 127),Z1858,Z1858⟩,⟨Z2676,Z7019,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z316 7),Z3947,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5246 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2049 40),(R (R Z5856 u63 63) u127 127),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2826,Z7367,Z2826,Z2826⟩⟩,⟨⟨Z484,(R (R (R Z4587 u42 42) u63 63) u127 127),Z484,Z484⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5467 u42 42),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2275 76),Z6749,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7581,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4980,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,Z5592,Z1741,Z1741⟩,⟨(R Z2501 u104 104),(R Z6842 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3427,Z7800,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3760,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z982,(R Z5162 u84 84),Z982,Z982⟩,⟨(R u109 Z1911 109),Z5750,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2697,Z7100,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R Z5273 u42 42),Z1210,Z1210⟩,⟨Z2171,Z6001,Z2171,Z2171⟩,⟨Z2878,Z7437,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4727 u63 63) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1600 u93 93),(R (R Z5502 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u109 Z2332 109),Z6772,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7616,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5012 u42 42),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,(R (R (R Z5616 u42 42) u63 63) u127 127),Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z6861,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3488⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3824,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1076,(R Z5187 u84 84),Z1076,Z1076⟩,⟨(R Z1971 u104 104),(R Z5774 u42 42),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2746,Z7195,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z366 71),Z4421,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5307,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2209,Z6497,Z2209,Z2209⟩,⟨(R Z2928 u104 104),(R Z7494 u82 82),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u76 Z596 76),Z4922,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1641,(R Z5526 u93 93),Z1641,Z1641⟩,⟨(R u126 Z2386 126),(R Z6793 u82 82),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3324,Z7714,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z791 76),Z5048,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1799,Z5661,Z1799,Z1799⟩,⟨(R (R Z2612 u82 82) u122 122),Z6888,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z5111 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1831 40),Z5702,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2663,(R Z6961 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,⟨(R u7 Z1137 7),(R Z5232 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R (R Z5816 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),Z7294,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4518,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1378,Z5448,Z1378,Z1378⟩,⟨Z2247,Z6733,Z2247,Z2247⟩,⟨(R u57 Z3032 57),(R Z7539 u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z676,(R (R Z4965 u63 63) u127 127),Z676,Z676⟩,⟨(R u65 Z1700 65),(R Z5568 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,(R Z6829 u28 28),Z2461,Z2461⟩,⟨Z3382,(R Z7764 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R Z5141 u84 84),Z958,Z958⟩,⟨(R Z1867 u104 104),Z5733,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2680,(R Z7054 u82 82),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z320 71),Z4086,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5254,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 Z2055 40),Z5860,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2850 u63 63),Z7377,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z514 u12 12),Z4614,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1472,(R (R (R Z5472 u42 42) u63 63) u127 127),Z1472,Z1472⟩,⟨Z2279,(R Z6754 u28 28),Z2279,Z2279⟩,⟨Z3117,(R Z7589 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z716 7),Z4986,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,Z5599,Z1749,Z1749⟩,⟨(R Z2505 u104 104),(R Z6847 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3443,Z7828,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),(R Z5174 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u40 Z1925 40),(R Z5755 u42 42),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2704,Z7138,Z2704,Z2704⟩⟩,⟨⟨(R u7 Z337 7),Z4322,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5292,Z1223,Z1223⟩,⟨(R Z2183 u122 122),Z6021,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u40 Z2897 40),(R Z7452 u28 28),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4904 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1604 u127 127),(R Z5509 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6779 u82 82),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7656,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z758,(R Z5017 u42 42),Z758,Z758⟩,⟨Z1765,Z5633,Z1765,Z1765⟩,⟨Z2560,Z6866,Z2560,Z2560⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1082,Z1082⟩,⟨Z1977,(R (R (R Z5778 u42 42) u63 63) u127 127),Z1977,Z1977⟩,⟨Z2761,Z7220,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),(R Z4432 u42 42),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R Z5312 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2220,Z6713,Z2220,Z2220⟩,⟨(R u57 Z2939 57),(R Z7505 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z620,(R Z4927 u42 42),Z620,Z620⟩,⟨Z1652,(R Z5533 u93 93),Z1652,Z1652⟩,⟨(R u126 Z2393 126),(R Z6802 u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3328,(R Z7735 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z798,(R (R Z5059 u84 84) u93 93),Z798,Z798⟩,⟨Z1814,(R Z5668 u42 42),Z1814,Z1814⟩,⟨Z2623,(R Z6907 u28 28),Z2623,Z2623⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R Z5120 u84 84),Z887,Z887⟩,⟨(R u40 Z1836 40),(R (R Z5706 u63 63) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2667,(R Z6992 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨(R u7 Z1145 7),Z5236,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2036 40),Z5845,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u126 Z2807 126),(R (R Z7310 u28 28) u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4552 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1392,(R Z5454 u42 42),Z1392,Z1392⟩,⟨(R (R Z2264 u12 12) u42 42),Z6739,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u121 Z3047 121),(R Z7549 u82 82),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z683,(R (R Z4969 u42 42) u93 93),Z683,Z683⟩,⟨Z1706,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1706,Z1706⟩,⟨(R u40 Z2472 40),Z6833,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3388,Z7769,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R (R Z5150 u42 42) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1893 u45 45),Z5739,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2684,(R Z7068 u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u71 Z325 71),(R Z4142 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,Z5262,Z1193,Z1193⟩,⟨(R u121 Z2112 121),Z5866,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2863,(R Z7400 u82 82),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z526 76),Z4666,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1515 62),Z5478,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u76 Z2284 76),Z6758,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3121 u122 122),(R Z7594 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4990 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,(R (R Z5607 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u57 Z2512 57),Z6852,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3451⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5178 u84 84),Z1046,Z1046⟩,⟨(R u40 Z1937 40),(R Z5759 u42 42),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2715 u84 84),Z7154,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4343,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1230 u84 84),Z5296,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2188 u122 122),Z6051,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2909,Z7461,Z2909,Z2909⟩⟩,⟨⟨(R u76 Z588 76),(R Z4910 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1620,(R Z5515 u93 93),Z1620,Z1620⟩,⟨Z2348,Z6784,Z2348,Z2348⟩,⟨(R u126 Z3304 126),(R Z7690 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z779 u12 12),Z5022,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1779,(R (R Z5642 u63 63) u127 127),Z1779,Z1779⟩,⟨Z2585,Z6872,Z2585,Z2585⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1101,Z5211,Z1101,Z1101⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5783 u42 42),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2770 u125 125),(R Z7248 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4466 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5431,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2224,(R Z6717 u82 82),Z2224,Z2224⟩,⟨(R u121 Z2956 121),(R Z7518 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u109 Z632 109),Z4934,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1658 u94 94),(R Z5539 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2425 u45 45) u63 63),Z6809,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3341,(R Z7740 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z802 76),(R Z5068 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨Z2637,(R Z6922 u28 28),Z2637,Z2637⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30190 ok30190)
