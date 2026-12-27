import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s36360 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539297) (lf 1044926383752790048) (lf 155653)) (node (lf 53330676293657) (lf 963853888912687128) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 8486466138791496826924) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 87970057289736) (lf 7181492323) (lf 7181492323))) (node (node (lf 614411) (lf 954848891969896476) (lf 7305793449980110340134) (lf 614411)) (node (lf 1035927981061849222) (lf 6715389547731715719196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 9150449853951027707962) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857655943338) (lf 828747003226963980) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14161191059) (lf 918834388602028086) (lf 108864402407486) (lf 14161191059)) (node (lf 16040583343) (lf 9150666010240467468316) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 8855446067257749012544) (lf 1712209) (lf 1712209)) (node (lf 1949918) (lf 1044923084412551188) (lf 1949918) (lf 1949918))) (node (node (lf 828746454143238280) (lf 1053954472051294284) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855785096552431766) (lf 1117010363385823272) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12618104419007622332438) (lf 8634058128869695373398) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3457321) (lf 12349259798) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3424633) (lf 7674728328156437577760) (lf 1335435)) (node (lf 106113677861009) (lf 7379517368183718068248) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734143692867) (lf 9150638997438796218412) (lf 46734143692867) (lf 46734143692867)) (node (lf 15571108036) (lf 93467615510536) (lf 15571108036) (lf 15571108036))) (node (node (lf 7527046286980775231620) (lf 105562176487464) (lf 12349423658) (lf 7527046286980775231620)) (node (lf 102815948431523) (lf 8264961085922410414108) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314800843) (lf 8486457139288823463994) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090799) (lf 6272640659568023879692) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268876933) (lf 900822189115768890) (lf 15570878534) (lf 10268876933)) (node (lf 132503030849709) (lf 900819985864507432) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556937) (lf 8855392028460266979400) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178761) (lf 12349243412) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 981902375571374166) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629402) (lf 8264961094718503436332) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 8634112177562782056544) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359035) (lf 130851950936086) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 702645113813434392) (lf 6272640672762163413028) (lf 11074084997)) (node (lf 15235063971) (lf 8633977029991542095896) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 8043699250522946633782) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 1044943974328483848) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842271574581133446) (lf 819749693805658119) (lf 104465416306736) (lf 7600842271574581133446)) (node (lf 3020251149) (lf 8486367050803601473564) (lf 3020251149) (lf 3020251149)) (node (lf 5436448781) (lf 8855473085556978401338) (lf 5436448781) (lf 5436448781)) (node (lf 132507192074449) (lf 12349177868) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782161559) (lf 954868683447631936) (lf 118209782161559) (lf 118209782161559)) (node (lf 1532083) (lf 918839882200645672) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 8855392030659290234956) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 5903651740395191353366) (lf 3195157) (lf 3195157))) (node (node (lf 10537361557) (lf 1117015861950873696) (lf 10537361557) (lf 10537361557)) (node (lf 11732412989545260630046) (lf 7379562415175108132908) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034775) (lf 7231754255613330292744) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162439) (lf 828753601236353050) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 1053925882802143239) (lf 15570599972) (lf 1630343)) (node (lf 11611185285) (lf 8855446045267516456984) (lf 11611185285) (lf 11611185285)) (node (lf 8486466154191170060422) (lf 8855419040162426601526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 7305577262904345001996) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715081) (lf 963864884028997639) (lf 13154844740) (lf 10805715081)) (node (lf 7449485359) (lf 8486457122796149047324) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 9150503900445091135552) (lf 5302214727) (lf 5302214727)) (node (lf 15168323762) (lf 6125012668180596998164) (lf 15168323762) (lf 15168323762))) (node (node (lf 1261021641035644936) (lf 963880280480464968) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1499191) (lf 1117002666804314152) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 8855401042256591503444) (lf 1744981) (lf 1744981)) (node (lf 3375389) (lf 90170020102166) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 7379400274593406222360) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 7822338316140471222316) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 1044917586049024008) (lf 14967070879) (lf 14967070879)) (node (lf 3490133) (lf 7674737332057157451802) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 7305703374689027883040) (lf 286739)) (node (lf 87046201075363972919787536) (lf 1053925882802274328) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 8486484153190006341676) (lf 13356277955) (lf 13356277955)) (node (lf 1925347) (lf 828752500516749320) (lf 1925347) (lf 1925347))) (node (node (lf 1663115) (lf 1008892087498440732) (lf 7453376409769309945894) (lf 1663115)) (node (lf 22542605918217) (lf 7527046286976412385308) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 8633977048683239768122) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 876621) (lf 84671790792716) (lf 876621) (lf 876621))) (node (node (lf 12013756563) (lf 981884783385329718) (lf 130854635290686) (lf 12013756563)) (node (lf 26941055115281) (lf 900814488306286632) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843418185) (lf 9150620994035402981440) (lf 62127843418185) (lf 62127843418185)) (node (lf 15973728446) (lf 1044926382947483668) (lf 15973728446) (lf 15973728446))) (node (node (lf 32437673631771) (lf 1080976068271767563) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622839) (lf 1080987063388209192) (lf 16711622839) (lf 16711622839)) (node (lf 122060220809366) (lf 8855473100950141190230) (lf 122060220809366) (lf 122060220809366)) (node (lf 3260715) (lf 7674728322658879438870) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3539321) (lf 108862389141536) (lf 1597603)) (node (lf 7084274890716363292816) (lf 8855274908481676066840) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13758931139) (lf 9150422830154240180278) (lf 13758931139) (lf 13758931139)) (node (lf 15570862244) (lf 1044931879700398088) (lf 15570862244) (lf 15570862244))) (node (node (lf 1302673) (lf 112159514787880) (lf 108863060230186) (lf 1302673)) (node (lf 129205167055019) (lf 7379535384781250838556) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478226456714) (lf 8043744288718243676218) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194287) (lf 6494019602851450667020) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408773) (lf 963872583899070522) (lf 15570960464) (lf 14295408773)) (node (lf 132503030833297) (lf 1053942375476805672) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 9150566955237920948296) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293449) (lf 107762072190996) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539877081226) (lf 1080981567373705302) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 9150404810258172526636) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843419) (lf 9150639026026098540640) (lf 1843419) (lf 1843419)) (node (lf 3522875) (lf 6493974574551758274586) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 774702708119928856) (lf 6494019616045590200356) (lf 13221601413)) (node (lf 12013887651) (lf 8265060162915189489688) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 9150503894947532996662) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 8191291192222633558024) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 837764098019508268) (lf 1044943977012838448) (lf 3288473613)) (node (lf 97318390292645) (lf 7527172387765978988572) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 9150666026733141884986) (lf 13758980293) (lf 13758980293)) (node (lf 132507124957392) (lf 108861046964236) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118209782210711) (lf 1008911878707740736) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 1008911876090232872) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 8855419052257054507084) (lf 6107619411) (lf 6107619411)) (node (lf 3211543) (lf 6493947550754970746902) (lf 3211543) (lf 3211543))) (node (node (lf 10537312397) (lf 1117019160485757030) (lf 10537312397) (lf 10537312397)) (node (lf 12953575611) (lf 8043645201829859950636) (lf 12953575611) (lf 12953575611)) (node (lf 105784551419033653416149022) (lf 1044912088490803208) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293511) (lf 828755800259641370) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 1116976279532273688) (lf 7674611237864660615206) (lf 79791760533807327459983364)) (node (lf 30239321546787) (lf 9150638986443679940632) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120453701) (lf 9150593966940080570422) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803273) (lf 5682272791614206427148) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027071633) (lf 1008900883591462956) (lf 936859785516154954) (lf 14027071633)) (node (lf 4228243495) (lf 9150548916650155622428) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 8486457142587358347328) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 7231817312605183361044) (lf 7986798679) (lf 7986798679))) (node (node (lf 84122774184073) (lf 1035937874518523976) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578646) (lf 1080976068271767592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531270608053633044) (lf 9150566961834990714964) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522845) (lf 91269531746326) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 8043483061248158040088) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 8486421102795223040044) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 6272586614173472079880) (lf 1843297) (lf 1843297)) (node (lf 3490135) (lf 15570518042) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 855785095008075808) (lf 1138821)) (node (lf 106113677910169) (lf 7084324427007554584600) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624729795) (lf 8486511174787770613804) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 828753600028393480) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 1080949681804935196) (lf 1044946175365038118) (lf 81000833945388945089052676)) (node (lf 1333088032240467976) (lf 8264916049926136627228) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 50033081294923) (lf 7896125300132025040954) (lf 50033081294923) (lf 50033081294923)) (node (lf 630829) (lf 828750301761896460) (lf 630829) (lf 630829))) (node (node (lf 46731190509587) (lf 1035927978913873974) (lf 114362363281476) (lf 46731190509587)) (node (lf 35737416572945) (lf 981879282806915112) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750363153) (lf 7822338331533634011208) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227907) (lf 7305676346494193844244) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 963886877550231636) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526425) (lf 1117021358502264872) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 1044943975268007958) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 111061412429856) (lf 2483101701)) (node (lf 8265006124671624741008) (lf 8855301930079440338968) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490495621) (lf 9150449851752004452406) (lf 13490495621) (lf 13490495621)) (node (lf 13208400242012121219142) (lf 936849886690279432) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433739) (lf 119856096297000) (lf 130853293113386) (lf 1433739)) (node (lf 8633913991695816810634) (lf 8633913981795782049820) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921925) (lf 8855401027962940342330) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943823) (lf 828759097855049740) (lf 16040943823) (lf 16040943823))) (node (node (lf 47832446984211) (lf 1053944576715079738) (lf 47832446984211) (lf 47832446984211)) (node (lf 1080961229026328720) (lf 900822184887795752) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353681) (lf 9150620998433449492552) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260685) (lf 108861583835156) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 1035947770391609434) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 7822257251347178405932) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843413) (lf 9150666050922397696102) (lf 1843413) (lf 1843413)) (node (lf 3408193) (lf 7305631313796454940698) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 900803497418096664) (lf 828759099465662500) (lf 1105927)) (node (lf 24741763391493) (lf 8634031073187070640152) (lf 24741763391493) (lf 24741763391493)) (node (lf 118211393167559) (lf 8855392018564662329398) (lf 118211393167559) (lf 118211393167559)) (node (lf 1044962122311188646) (lf 1044957168468213768) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5435957257) (lf 900814492534374444) (lf 122057602613296) (lf 5435957257)) (node (lf 96768634470564) (lf 8855337961075482624028) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912724033677) (lf 8855337980866691924032) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506722107568) (lf 122055186694156) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 7896026205551489900678) (lf 1053947873035026443) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416606373) (lf 918844280247222312) (lf 12416606373) (lf 12416606373)) (node (lf 14295916739) (lf 9150593979034708475980) (lf 14295916739) (lf 14295916739)) (node (lf 3326231) (lf 6493974572352735019030) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 1117021359777448042) (lf 4228128799) (lf 4228128799)) (node (lf 12953575583) (lf 8855301941074556616748) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162959) (lf 81372987424776) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457353) (lf 1044928582373425178) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7379382255801213173892) (lf 774704907143184412) (lf 96768163708966) (lf 7379382255801213173892)) (node (lf 30239724199971) (lf 837755296490520604) (lf 30239724199971) (lf 30239724199971)) (node (lf 1477224663142137864) (lf 8855491097756464660534) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7181459531) (lf 7231799293808627335180) (lf 7181459531) (lf 7181459531))) (node (node (lf 1543675923) (lf 1053936880133685292) (lf 127557308973136) (lf 1543675923)) (node (lf 11879702695) (lf 8634085118581622439964) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 8043744292016778559552) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 6125039689778361270292) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715094462601) (lf 1080973871060746312) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 1008922871206674472) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 9150593983432754987092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195173) (lf 8781415873493153955862) (lf 3195173) (lf 3195173))) (node (node (lf 14966579351) (lf 8855139800492854706200) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 7896161321232462676012) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 6051252706886319079432) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490139) (lf 7305649331493499338784) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 7305766425083811184672) (lf 1204359)) (node (lf 106113677893785) (lf 8486276976612030644248) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235375299) (lf 8634112148975479734316) (lf 15235375299) (lf 15235375299)) (node (lf 15638225093) (lf 91268592222216) (lf 15638225093) (lf 15638225093))) (node (node (lf 112711552966797) (lf 94567328481320) (lf 7010555475006696325162) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 9150359765465805717532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 8855355991966666555450) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143398363182) (lf 87970325725196) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10268876947) (lf 1080963975456096310) (lf 111063962566726) (lf 10268876947)) (node (lf 91882494582086001678942224) (lf 1080958476085461032) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595533) (lf 8855355999663247949896) (lf 132505178595533) (lf 132505178595533)) (node (lf 3449251) (lf 96766955749396) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776339) (lf 1053958870366240852) (lf 102815008776339) (lf 102815008776339)) (node (lf 1116998273120780440) (lf 7379517379178834346028) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1558295504352788506) (lf 9150621008329054142554) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359031) (lf 114359276273686) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 100064618266635) (lf 8781587015776552484896) (lf 4630618117)) (node (lf 2886000675) (lf 7896107267041817853976) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 8633977046484216512566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777123) (lf 7453367386077380771848) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695879) (lf 131950455947304) (lf 12349472816) (lf 1695879)) (node (lf 26941055131685) (lf 7527136358968959959068) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 8634085135074296856634) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 855785093665898508) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517546408279848181766) (lf 900825487650652224) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 1053944574500093992) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 7896161338824648720460) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3244303) (lf 114359142055956) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305586188) (lf 1117012563684425818) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356211759) (lf 8486340038001930223660) (lf 35738356211759) (lf 35738356211759)) (node (lf 1745053) (lf 5903588682303826657288) (lf 1745053) (lf 1745053)) (node (lf 3547567) (lf 6272631660065350516762) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 981868290710913048) (lf 107763145932836) (lf 581639)) (node (lf 1315075282931302404) (lf 8265123213309972791320) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 127008023044291) (lf 8634040096878999814198) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016103) (lf 6272559594774731063308) (lf 16712016103) (lf 16712016103))) (node (node (lf 9731940489) (lf 918828887084204043) (lf 12752191550) (lf 9731940489)) (node (lf 1433647) (lf 8855355975473992138780) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 8043699256020504772672) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 828744804740546580) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13745439023113) (lf 1116998270033264704) (lf 13745439023113) (lf 13745439023113)) (node (lf 12349489316) (lf 1008916274136809512) (lf 12349489316) (lf 12349489316)) (node (lf 14430134419) (lf 8855491109851092566092) (lf 14430134419) (lf 14430134419)) (node (lf 3162395) (lf 8191075027137100775446) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 6346382606463792283672) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 8486403088396713525292) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 6272568599774962565128) (lf 15101321375) (lf 15101321375)) (node (lf 3178833) (lf 12349292570) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138699) (lf 864776899690758172) (lf 909828290939273254) (lf 1138699)) (node (lf 127005875298467) (lf 1008892084880736284) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147913) (lf 7822284280641524072506) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411962027) (lf 6051225687487578062860) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5570256915) (lf 1116987274916986924) (lf 130857454469230) (lf 5570256915)) (node (lf 12819226795) (lf 8855473069064303984668) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 8634058116775067467840) (lf 14966972615) (lf 14966972615)) (node (lf 16712007864) (lf 7231844334202947633172) (lf 16712007864) (lf 16712007864))) (node (node (lf 101715631349897) (lf 981896878281670732) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015642742935) (lf 1117009263874179112) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 8855491114249139077204) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 1044931880639922198) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293663) (lf 864774695634141208) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115624206496) (lf 8634031084182186917932) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025113761) (lf 828750301493461000) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408225) (lf 6494001599448057430048) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 7305676353091263610912) (lf 286725)) (node (lf 53330676293649) (lf 981868287690604568) (lf 53330676293649) (lf 53330676293649)) (node (lf 6644342851) (lf 8634040091381441675308) (lf 6644342851) (lf 6644342851)) (node (lf 6913024067) (lf 1044923083607244808) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155211) (lf 963856091224653852) (lf 7453367402570055188518) (lf 1155211)) (node (lf 1035927981531652230) (lf 6862963500321660567580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249747652) (lf 7527172404258653405242) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 129207784521898) (lf 7010456379322219577356) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10403111059) (lf 918834388870463542) (lf 1044943977952362558) (lf 10403111059)) (node (lf 1450033) (lf 819749693805658152) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 9150593972437638709312) (lf 53331750412365) (lf 53331750412365)) (node (lf 1949886) (lf 7231871355800711905300) (lf 1949886) (lf 1949886))) (node (node (lf 828750302635278472) (lf 1053954470104891403) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855784546461073558) (lf 1080983764853276712) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631495) (lf 8855419057754612645974) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162411) (lf 1044939577221431318) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3449251) (lf 107762877497376) (lf 1597579)) (node (lf 123705863905425) (lf 8633895965198249279512) (lf 123705863905425) (lf 123705863905425)) (node (lf 46734412161093) (lf 9150666019036560490540) (lf 46734412161093) (lf 46734412161093)) (node (lf 15571108004) (lf 828759097586614280) (lf 15571108004) (lf 15571108004))) (node (node (lf 81605370723245044590002182) (lf 109960223064104) (lf 127555698245674) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 8633895967397272535068) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 8634031091878768312378) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194343) (lf 7453232280287582666764) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295441557) (lf 900822189384204346) (lf 130855172161606) (lf 14295441557)) (node (lf 132504104607919) (lf 954863182198259752) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579145) (lf 9150539933640156676168) (lf 132505178579145) (lf 132505178579145)) (node (lf 3211529) (lf 7305793440084505690132) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 1008923973335646294) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 8486322023603420708908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 8855473106447699329120) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391803) (lf 6051252716781923729434) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 702645114081869848) (lf 828753601907441700) (lf 13221568645)) (node (lf 11476983971) (lf 8855337958876459368472) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 8486421108292781178934) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 7674755336560062316552) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 819749699241558060) (lf 107763951239216) (lf 1187857)) (node (lf 26941055082509) (lf 8633941003393546321948) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 9150620990736868098106) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074417) (lf 7305793435686459179020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615985488019) (lf 963875882433953856) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466531) (lf 954868679756480552) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 8265105227498765598796) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 6051225692985136201750) (lf 3227925) (lf 3227925))) (node (node (lf 88521223348365) (lf 1117015862219309152) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405495) (lf 7527136367765052981292) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034767) (lf 7453115184498247565320) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211591) (lf 7674593216869081333786) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 1053925884748972056) (lf 6494019617145101828134) (lf 1122313)) (node (lf 1417381) (lf 9150593950447406153752) (lf 1417381) (lf 1417381)) (node (lf 8486466157489772093574) (lf 9150566945342316298294) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712081641) (lf 7453151215494289850380) (lf 16712081641) (lf 16712081641))) (node (node (lf 11879456905) (lf 963864887317676076) (lf 936857586492899398) (lf 11879456905)) (node (lf 3154468903) (lf 8634031075386093895708) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 7896161332227578953792) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 6272586620770541846548) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261025489527685128) (lf 981894678989979720) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 30239992635415) (lf 954875276826345512) (lf 30239992635415) (lf 30239992635415)) (node (lf 186922681647172) (lf 9150548947436481200212) (lf 186922681647172) (lf 186922681647172)) (node (lf 3391773) (lf 6272640665065582018582) (lf 3391773) (lf 3391773))) (node (node (lf 10805829783) (lf 7526974227183351070744) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 7896125292435443646508) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967038159) (lf 5903651732698609958920) (lf 14967038159) (lf 14967038159)) (node (lf 3539285) (lf 108861986488346) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 96767761055776) (lf 548899)) (node (lf 87046201075363972785569808) (lf 1080947480969150488) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13624713411) (lf 8634058105779951190060) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 90169080578056) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 1035913685262712860) (lf 7674737338654227218470) (lf 1155085)) (node (lf 26940786663433) (lf 7822194192156302082076) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249747592) (lf 8855337977568157040698) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 876589) (lf 6051252709085342334988) (lf 876589) (lf 876589))) (node (node (lf 14161240211) (lf 981884783653765174) (lf 108864805060676) (lf 14161240211)) (node (lf 62125695672361) (lf 918828887084204072) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535388905489) (lf 8855491103254022799424) (lf 44535388905489) (lf 44535388905489)) (node (lf 3162371) (lf 6494019607249497178132) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 1080976070084001868) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719513) (lf 1117015860944044072) (lf 106115288719513) (lf 106115288719513)) (node (lf 118211594469526) (lf 9150621006130030886998) (lf 118211594469526) (lf 118211594469526)) (node (lf 3309867) (lf 107762206408726) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 8191246169420499304480) (lf 7158066364012550996100)) (node (lf 8264866511433774596240) (lf 9150422813661565763608) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14295802051) (lf 7822284278442500816950) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 855785093397463048) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 116557292929064) (lf 1044943976610185258) (lf 1433745)) (node (lf 129205167022243) (lf 7527109337371195686940) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058123378647646346) (lf 8265105217603160948794) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943847) (lf 7010528436916257636364) (lf 16040943847) (lf 16040943847))) (node (node (lf 7822122132367603810436) (lf 981886982677020730) (lf 130855843250256) (lf 7822122132367603810436)) (node (lf 132504104607889) (lf 1080963973643681832) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353737) (lf 8855446071655795523656) (lf 132506252353737) (lf 132506252353737)) (node (lf 3178765) (lf 1044942875622146068) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 1117010364392734806) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 7084387488397454164012) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794261) (lf 9150666047623862812768) (lf 1794261) (lf 1794261)) (node (lf 3309887) (lf 828750302701420570) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074183301) (lf 819738704125280280) (lf 7010528450110397169700) (lf 11074183301)) (node (lf 15235113123) (lf 8633995044390051610648) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 8265096208204882935862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 122054918258696) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 864785695515344940) (lf 111062486171696) (lf 5435957261)) (node (lf 97318390292621) (lf 7822320292945868685340) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 7822320312737077985344) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124957360) (lf 1044943974596919308) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 6715326495144419672198) (lf 1008911878976176192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 1053947873035026472) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 9150566957436944203852) (lf 5839151123) (lf 5839151123)) (node (lf 3227927) (lf 828747003898052630) (lf 3227927) (lf 3227927))) (node (node (lf 720662262378037388) (lf 1117019160754192486) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691372703) (lf 8265006130714777223212) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913153249393488019486) (lf 5682263782215928414216) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342663) (lf 7010528444612839030810) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 1116976279800709144) (lf 1044928583178731558) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 9150666008041444212760) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 8634112154473037873206) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465800) (lf 6051207673089068548108) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14027202705) (lf 1008900883859898412) (lf 13557497930) (lf 14027202705)) (node (lf 7449468967) (lf 8634058096983858167836) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 8634031095177303195712) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 7305604288900155785236) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094462613) (lf 1053952273028038728) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512780695877238806) (lf 1117004865827602472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 186922681532436) (lf 8486511196778003169364) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211553) (lf 6494019608349008805910) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 8264843990133075312664) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 8633995055385167888428) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 828747002958528520) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359067) (lf 6125057710773940551712) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 891813892027105312) (lf 1204357)) (node (lf 123705863954585) (lf 7379472332187444281368) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161600707) (lf 8634085127377715462188) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7231871349203642138632) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 1116978478555529244) (lf 114360350015526) (lf 81000834017446539126980612)) (node (lf 1333091880732491784) (lf 8486276978811053899804) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 58829979623499) (lf 8265060181606887161914) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 7010483400919983849484) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 1053942377423388726) (lf 122058944790596) (lf 46731190542357)) (node (lf 62126769446953) (lf 1008900880973791272) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901283135817486237712) (lf 7896125307828606435400) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260675) (lf 93468420816916) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 1008922873824018516) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 1117024657037197352) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 8634085152666482901082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 7674755344256643710998) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 83571943604235) (lf 1044946174962384928) (lf 4630585349)) (node (lf 8265006124671490523280) (lf 9150449835259330035736) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14295867589) (lf 7527172402059630149686) (lf 14295867589) (lf 14295867589)) (node (lf 13208400242012121219110) (lf 12349145096) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695883) (lf 123154362794024) (lf 855785096081817648) (lf 1695883)) (node (lf 8633913990596238000266) (lf 8855274910680699322396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436448843) (lf 9150548933142830039098) (lf 5436448843) (lf 5436448843)) (node (lf 16040943791) (lf 7305703363693911605260) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 1080966174210916410) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497320592) (lf 954865381221548072) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609906966728) (lf 8855491107652069310536) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3293453) (lf 1044943975133790228) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1053962168901124186) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816283967642) (lf 7896044227642150830124) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843405) (lf 9150666053121420951658) (lf 1843405) (lf 1843405)) (node (lf 3440961) (lf 7674566195271317061658) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73735) (lf 918817895927611416) (lf 96768029491236) (lf 73735)) (node (lf 10773096719422698307588) (lf 8855392002071987912728) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127007486189767) (lf 9150539923744552026166) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071984270166769830) (lf 5682263784414951669772) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 3288604689) (lf 900814492802809900) (lf 15570698288) (lf 3288604689)) (node (lf 96768634470540) (lf 9150485866255372320796) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027432077) (lf 9150485886046581620800) (lf 14027432077) (lf 14027432077)) (node (lf 974931) (lf 15570403340) (lf 974931) (lf 974931))) (node (node (lf 7896026205551422750854) (lf 1053947875249963072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416606357) (lf 954873077803057192) (lf 12416606357) (lf 12416606357)) (node (lf 14295916691) (lf 8634112166567665778764) (lf 14295916691) (lf 14295916691)) (node (lf 3424537) (lf 828750302432985110) (lf 3424537) (lf 3424537))) (node (node (lf 6375612447) (lf 1117024658043895920) (lf 6375612447) (lf 6375612447)) (node (lf 12819325111) (lf 9150449846254446313516) (lf 12819325111) (lf 12819325111)) (node (lf 15101321431) (lf 1044916486537379848) (lf 15101321431) (lf 15101321431)) (node (lf 3195211) (lf 96767358402586) (lf 3195211) (lf 3195211)))) (node (node (node (lf 900799099506311300) (lf 819740903148535836) (lf 8191147093527231856678) (lf 900799099506311300)) (node (lf 56628540137507) (lf 864776894657396764) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614661) (lf 9150639002936354357302) (lf 114912455614661) (lf 114912455614661)) (node (lf 7181459499) (lf 7453160222693544607756) (lf 7181459499) (lf 7181459499))) (node (node (lf 1812111379) (lf 1080958477629521964) (lf 14899675230) (lf 1812111379)) (node (lf 12819243183) (lf 8855446047466539712540) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 8486466149786613104704) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 6272613642368306118676) (lf 25233924214) (lf 25233924214))) (node (node (lf 88520954912905) (lf 1117002667811340360) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107859607) (lf 1035944469373550632) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 8634112170965712289876) (lf 14295802005) (lf 14295802005)) (node (lf 3227941) (lf 828759098526138390) (lf 3227941) (lf 3227941))) (node (node (lf 14966841503) (lf 774702701744554008) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 8043735273822407524396) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 193520556703776) (lf 6125039683181291503624) (lf 193520556703776) (lf 193520556703776)) (node (lf 3318163) (lf 90170691190816) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 7674701306558673305632) (lf 1335431)) (node (lf 123705863938201) (lf 8633850929201975492632) (lf 123705863938201) (lf 123705863938201)) (node (lf 8338874188302428700867) (lf 8855473077860397006892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638225061) (lf 1044926382142177288) (lf 15638225061) (lf 15638225061))) (node (node (lf 6346382602072256233604) (lf 100064618266664) (lf 7305703380186586021930) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 7084369465202851627036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 9150503897146556252218) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 1044923083875680268) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10537312403) (lf 1116992772206690358) (lf 1044946177512521798) (lf 10537312403)) (node (lf 91882494649641645491191824) (lf 1116987273641295912) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085573321) (lf 9150503904843137646664) (lf 123709085573321) (lf 123709085573321)) (node (lf 3514795) (lf 1044931880505704468) (lf 3514795) (lf 3514795))) (node (node (lf 120407194820755) (lf 1080980467862077524) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 7527091331768779194412) (lf 1531963) (lf 1531963)) (node (lf 14967070923) (lf 8855491117547673960538) (lf 14967070923) (lf 14967070923)) (node (lf 3408183) (lf 1044949472826228758) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 117656804573195) (lf 122056528871456) (lf 4630683653)) (node (lf 11208532131) (lf 8043681219631762702360) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 8855337975369133785142) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608643271) (lf 7674728314962298044424) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433759) (lf 131950724382760) (lf 127555698294832) (lf 1433759)) (node (lf 26941055131661) (lf 7822284264148849655836) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996941) (lf 8855446063959214129210) (lf 5167996941) (lf 5167996941)) (node (lf 1974385) (lf 882806691430170636) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834835) (lf 918839886160166976) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959873587) (lf 1080966172666970152) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906933904) (lf 8265096220299510841420) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3260687) (lf 1044949472692011028) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 1035951068658057312) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211743) (lf 8633913990591875072044) (lf 35738356211743) (lf 35738356211743)) (node (lf 1679517) (lf 6051162634893771505672) (lf 1679517) (lf 1679517)) (node (lf 3178821) (lf 6493992588950267789338) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 1008889888475185176) (lf 7674737337554715590692) (lf 1122439)) (node (lf 11611185315) (lf 8634058094784834912280) (lf 11611185315) (lf 11611185315)) (node (lf 127008023109831) (lf 8855401025763917086774) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 828743704692031500) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805715085) (lf 918828891312324652) (lf 891820490707484740) (lf 10805715085)) (node (lf 3288719403) (lf 9150503880653881835548) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 8486421113790339317824) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 7231799298206673846292) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 918844284206678088) (lf 18143619768329) (lf 18143619768329)) (node (lf 12349489300) (lf 1035937872303685672) (lf 12349489300) (lf 12349489300)) (node (lf 14698569923) (lf 9150639015030982262860) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 1044923084546768918) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 6715317487938654404632) (lf 4228112407) (lf 4228112407)) (node (lf 12819292319) (lf 8633977040986658373676) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099727) (lf 828744803935240200) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375445) (lf 7674701303260138422298) (lf 3375445) (lf 3375445)))) (node (node (node (lf 106507) (lf 900805696441352220) (lf 936849888703545382) (lf 106507)) (node (lf 127005875364007) (lf 1053928081825529884) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 7896071256936496496698) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411765419) (lf 6125012663782550487052) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10134659219) (lf 864791193073483830) (lf 7305793463174249873470) (lf 10134659219)) (node (lf 16040452267) (lf 9150620974244193681436) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 8855419045659984740416) (lf 16040714439) (lf 16040714439)) (node (lf 2039992) (lf 7305631310497920057364) (lf 2039992) (lf 2039992))) (node (node (lf 6789122479188201341064) (lf 1008918475777507404) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855785096552530086) (lf 981902372551442472) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 65426780905495) (lf 9150639019429028773972) (lf 65426780905495) (lf 65426780905495)) (node (lf 3309863) (lf 8781442895090918227990) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732825) (lf 900803493189976088) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115221553312) (lf 8855392013067104190508) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101206689) (lf 7231844327605877866504) (lf 15101206689) (lf 15101206689)) (node (lf 3440993) (lf 828753601639006240) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 93469226123296) (lf 548869)) (node (lf 87045020344130017658339344) (lf 1008889885857480728) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 8855401020266358947884) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 6272631650169745866760) (lf 6913024035) (lf 6913024035))) (node (node (lf 1269899) (lf 981870489734168604) (lf 7674728331454972461094) (lf 1269899)) (node (lf 8486322024707295297670) (lf 7084324429206577840156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 7822320309438543102010) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071985919098699946) (lf 7231817308207136849932) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013723795) (lf 954863185621057590) (lf 111063425695806) (lf 12013723795)) (node (lf 35737416622121) (lf 837764092583575592) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412361) (lf 8634112159970596012096) (lf 53331750412361) (lf 53331750412361)) (node (lf 1818814) (lf 7305658332095684329492) (lf 1818814) (lf 1818814))) (node (node (lf 828750302635262088) (lf 1053954472319729740) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526455) (lf 1117012562409111592) (lf 12953526455) (lf 12953526455)) (node (lf 122609976631447) (lf 9150566962934502342742) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195179) (lf 7305793441184017317910) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1044942876427452448) (lf 1335443)) (node (lf 123708011454617) (lf 7379535382582227583000) (lf 123708011454617) (lf 123708011454617)) (node (lf 11953832472922519257092) (lf 7822257256844736544822) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 127558517031076) (lf 96766150443016) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 1187979) (lf 109960491499560) (lf 7453340383171314171946) (lf 1187979)) (node (lf 129205167038635) (lf 8855256896282189807644) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043708269824413548682) (lf 8855392020763685584954) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192058063) (lf 91268860657676) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10537312389) (lf 918836587893719098) (lf 15570911306) (lf 10537312389)) (node (lf 106114751766673) (lf 981884780365135912) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 9150548940839411433544) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227913) (lf 7453367392674450538516) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539944263818) (lf 1035945571099918422) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276715) (lf 8633895976193365557292) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 9150621011627589025888) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440955) (lf 6125039693076896153626) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 83571943735320) (lf 91270471270436) (lf 10000375941)) (node (lf 12013854883) (lf 9150485864056349065240) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 8633995060882726027318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 111059801817096) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1140957193) (lf 819749693805658123) (lf 7674737344151785357360) (lf 1140957193)) (node (lf 3288702989) (lf 8855301932278463594524) (lf 3288702989) (lf 3288702989)) (node (lf 14027432139) (lf 8855491099955487916090) (lf 14027432139) (lf 14027432139)) (node (lf 132507191877809) (lf 107761535320076) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118208171532435) (lf 981890280943468608) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466515) (lf 963875879145439272) (lf 1466515) (lf 1466515)) (node (lf 5704933443) (lf 8855401037858544992332) (lf 5704933443) (lf 5704933443)) (node (lf 3277077) (lf 6125012669280108625942) (lf 3277077) (lf 3277077))) (node (node (lf 10805813397) (lf 1053968765702455398) (lf 10805813397) (lf 10805813397)) (node (lf 106115691405487) (lf 7822284272944942678060) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690001999) (lf 7674476113383164837896) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227975) (lf 91269800181786) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926082057) (lf 1053925885017407512) (lf 7010528451209908797478) (lf 40134926082057)) (node (lf 11611185285) (lf 8634112137980363456536) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489704943750) (lf 8634085132875273601078) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145161) (lf 7674512144379207122956) (lf 16175145161) (lf 16175145161))) (node (node (lf 14026940553) (lf 981879282806915079) (lf 13289062470) (lf 14026940553)) (node (lf 4228243499) (lf 9150539909450900865052) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 8043735284817523802176) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 828747003763834900) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261025489527668744) (lf 981894679258415176) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638307581975) (lf 1008918473160097832) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681647124) (lf 8634058127770183745620) (lf 186922681647124) (lf 186922681647124)) (node (lf 3440925) (lf 828753600967917590) (lf 3440925) (lf 3440925))) (node (node (lf 12819112095) (lf 7822122132363240767512) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 8043699245025388494892) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967038111) (lf 6051225685288554807304) (lf 14967038111) (lf 14967038111)) (node (lf 3359063) (lf 111061009776666) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 8191147090228696973344) (lf 77978150488493595035746308)) (node (lf 88521357631641) (lf 1116976278524985368) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161584323) (lf 8855419034664868462636) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1044925282630533128) (lf 1859747) (lf 1859747))) (node (node (lf 42334217805837) (lf 1053928084040663068) (lf 108862791794726) (lf 42334217805837)) (node (lf 26940786647049) (lf 7895981168451274506268) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249731208) (lf 9150485882748046737466) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 925773) (lf 6125039685380314759180) (lf 925773) (lf 925773))) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 8781541999571487998020) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 954857684640038952) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 9150639008433912496192) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 7010528441314304147476) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 1117004866834595916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 1117019159478976552) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060220711062) (lf 8855491115348650704982) (lf 122060220711062) (lf 122060220711062)) (node (lf 3326251) (lf 7674737329858134196246) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3219847) (lf 1044943975939096608) (lf 872488965)) (node (lf 8265006124671624773784) (lf 7379562404179991855128) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13758963909) (lf 8633941017687197483062) (lf 13758963909) (lf 13758963909)) (node (lf 61029808136231) (lf 882806691161735176) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 117656804573224) (lf 111062083518506) (lf 1695889)) (node (lf 6862972516324592599178) (lf 7896044218846057807900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 8486466146488078221370) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 7453250294686092181516) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237015) (lf 1008908580172857402) (lf 15571075166) (lf 1237015)) (node (lf 864788446912544912) (lf 1116992771199516712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085524113) (lf 9150593976835685220424) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195149) (lf 8781532965983954173972) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 1117010364661170262) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 7379535393577343860780) (lf 104466155454634) (lf 104466155454634)) (node (lf 1794253) (lf 8855491124144743727206) (lf 1794253) (lf 1794253)) (node (lf 3350935) (lf 7010483408616565243930) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 837753102634795032) (lf 93469494558756) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 8855355973274968883224) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 8486457137089800208438) (lf 118210990497987) (lf 118210990497987)) (node (lf 1071984270166999238) (lf 15570370568) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2214731785) (lf 864785690750451723) (lf 114361021104176) (lf 2214731785)) (node (lf 97318390243469) (lf 8265042150715703230492) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980237) (lf 8043681241621995257920) (lf 13758980237) (lf 13758980237)) (node (lf 132507124760752) (lf 8781541968785162420236) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7895918115861830975622) (lf 1035933476472012864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 1080969471201902632) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 8634085144969901506636) (lf 14430150867) (lf 14430150867)) (node (lf 3277079) (lf 7010456384819777716246) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 1080992562758418538) (lf 2214846491) (lf 2214846491)) (node (lf 12953575607) (lf 8486367059599694495788) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195735) (lf 5903624711100845686792) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408201) (lf 7453250302382673575962) (lf 3408201) (lf 3408201)))) (node (node (node (lf 110511187435657) (lf 85770966990876) (lf 8781415882289246978086) (lf 110511187435657)) (node (lf 56628003282983) (lf 774704900767809564) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453641) (lf 8855473083357955145782) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 6272568601973985820684) (lf 1925227) (lf 1925227))) (node (node (lf 7674638256168252833928) (lf 1053936877918584839) (lf 127556906319946) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 8855419025868775440412) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 8855392024062220468288) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 84672327663636) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954929289) (lf 1053952273296474184) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957911) (lf 963886874261880872) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916741) (lf 8634085149367948017748) (lf 14295916741) (lf 14295916741)) (node (lf 3244321) (lf 7453250300183650320406) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 8486204919017992585240) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 8855355984270085161004) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818512) (lf 7010456377123196321800) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391835) (lf 6272631663363885400096) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 936849888300892192) (lf 1335429)) (node (lf 123708011454623) (lf 7527046284777389129752) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 8855446056262632734764) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 7305658325498614562824) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552868493) (lf 1116978478823964700) (lf 122056931524646) (lf 112711552868493)) (node (lf 1400875) (lf 8633850931400998748188) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 8486421110491804434490) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 7231844329804901122060) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46731190509573) (lf 1053942377691824182) (lf 15570862148) (lf 46731190509573)) (node (lf 62125695639569) (lf 1035922479140667432) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858317001) (lf 8486421118188385828936) (lf 114912858317001) (lf 114912858317001)) (node (lf 3318163) (lf 7231916391796985692180) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 1035944471588290644) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 6863008545114027376684) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275530) (lf 9150593986731289870426) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244337) (lf 111060741341206) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 85770966892555) (lf 114359947362336) (lf 1409392645)) (node (lf 2617548835) (lf 7527172385566955733016) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 7822320307239519846454) (lf 13758931077) (lf 13758931077)) (node (lf 13208400238163494748198) (lf 127555697967112) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1302663) (lf 126452897726504) (lf 882806693846089776) (lf 1302663)) (node (lf 8633913991695749628042) (lf 9150422815860589019164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 8634058113476532584506) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 96766418878476) (lf 16040911055) (lf 16040911055))) (node (node (lf 84022336846697872777953286) (lf 1116994971229945914) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080969475564880016) (lf 963872580610506792) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8265082710607389065360) (lf 9150639012831959007304) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162383) (lf 8781541973183208931348) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635348) (lf 1080983766396960858) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 8043618180232095678508) (lf 1564735) (lf 1564735)) (node (lf 1843357) (lf 5460866824533992112136) (lf 1843357) (lf 1843357)) (node (lf 3506497) (lf 87971265249306) (lf 3506497) (lf 3506497)))) (node (node (node (lf 188423) (lf 954846692946640920) (lf 1044931881579446308) (lf 188423)) (node (lf 10773096719422698307588) (lf 8634040080386325397528) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127008023060679) (lf 8043744286519220420662) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071983720075411622) (lf 6051198665889813790732) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436088337) (lf 918828887084204039) (lf 130853695766576) (lf 5436088337)) (node (lf 95119165653132) (lf 7822338307344378200092) (lf 95119165653132) (lf 95119165653132)) (node (lf 13758931085) (lf 7822338327135587500096) (lf 13758931085) (lf 13758931085)) (node (lf 974899) (lf 5682272796012252938260) (lf 974899) (lf 974899))) (node (node (lf 1253401) (lf 1080969472745799744) (lf 1253401) (lf 1253401)) (node (lf 12013838485) (lf 963880277192015912) (lf 12013838485) (lf 12013838485)) (node (lf 14698602707) (lf 8855473095452583051340) (lf 14698602707) (lf 14698602707)) (node (lf 3490073) (lf 7305631311597431685142) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 1117024658312331376) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 7527172396562072010796) (lf 12819325103) (lf 12819325103)) (node (lf 123710025162911) (lf 5682272789415183171592) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244363) (lf 855785094605422618) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900803497552822404) (lf 819740903416971292) (lf 1044931881713664038) (lf 900803497552822404)) (node (lf 88858040197222780681601030) (lf 900805692213231644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147973) (lf 9150666024534118629430) (lf 128106595147973) (lf 128106595147973)) (node (lf 61030076604459) (lf 7674521151578461880332) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 1080958477897957420) (lf 1900728) (lf 1812127763)) (node (lf 16040468655) (lf 9150593952646429409308) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 8855401031261475225664) (lf 14966972619) (lf 14966972619)) (node (lf 3080313) (lf 828750302298767380) (lf 3080313) (lf 3080313))) (node (node (lf 101715631349909) (lf 954875280248963148) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642841255) (lf 1053958868151468072) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112082825364) (lf 8855473099850629562452) (lf 117112082825364) (lf 117112082825364)) (node (lf 3309861) (lf 7305703369191469744150) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 819738698689347608) (lf 1318945) (lf 1318945)) (node (lf 106115624272048) (lf 8265096202707324796972) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321425) (lf 6272613635771236352008) (lf 15101321425) (lf 15101321425)) (node (lf 3342687) (lf 1044925284241145888) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 104464342564896) (lf 1597575)) (node (lf 106113677893777) (lf 8855211858086892765208) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 9150620983040286703660) (lf 1613893) (lf 1613893)) (node (lf 15235326117) (lf 6494019600652427411464) (lf 15235326117) (lf 15235326117))) (node (node (lf 7526974222789667537028) (lf 100064886702120) (lf 96768432144426) (lf 7526974222789667537028)) (node (lf 102816082665643) (lf 7527091322972686172188) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314784459) (lf 7896161328929044070458) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 6272631652368769122316) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408787) (lf 1116992772475125814) (lf 114362497499206) (lf 14295408787)) (node (lf 91882494649641645491159056) (lf 837769590141796392) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178595529) (lf 7896161336625625464904) (lf 132505178595529) (lf 132505178595529)) (node (lf 3547567) (lf 855785094202769428) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 1117009264881107028) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 7822239236948668891180) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070875) (lf 9150639022727563657306) (lf 14967070875) (lf 14967070875)) (node (lf 3424567) (lf 122055857782806) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 123154362793995) (lf 15570567200) (lf 9463472261)) (node (lf 11476967587) (lf 8265042148516679974936) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 9150485880549023481910) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643239) (lf 107761266884616) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695903) (lf 136348502523944) (lf 1071957878195994672) (lf 1695903)) (node (lf 3288703019) (lf 7896071240443822080028) (lf 3288703019) (lf 3288703019)) (node (lf 5436448837) (lf 9150593969139103825978) (lf 5436448837) (lf 5436448837)) (node (lf 62129856716849) (lf 909828289194442764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118207768879251) (lf 918839886428602432) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405347) (lf 1116994970222805032) (lf 3691405347) (lf 3691405347)) (node (lf 8855446076609772716176) (lf 8486457149184428113996) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3293455) (lf 122055723565076) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 1053965467167572064) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 8855274919476792344620) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008926177527169180) (lf 6272523563778688778248) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3195205) (lf 7010501423015074758682) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 1008889888743620632) (lf 108862657576996) (lf 1237127)) (node (lf 11611185315) (lf 8855419023669752184856) (lf 11611185315) (lf 11611185315)) (node (lf 7896134315035445444742) (lf 9150548930943806783542) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 7010429357724455305228) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879456909) (lf 954857688062918700) (lf 909834889216999492) (lf 11879456909)) (node (lf 3288719399) (lf 7896161312436369653788) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 8633995066380284166208) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 82473304375316) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 918844284475113544) (lf 18143619751945) (lf 18143619751945)) (node (lf 11946721428) (lf 1053952271081603112) (lf 11946721428) (lf 11946721428)) (node (lf 14698569875) (lf 9150666036628746534988) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 6272631657866327261206) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 6862891440528599253016) (lf 6375596055) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 8855337969871575646252) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070935) (lf 82472499068936) (lf 14967070935) (lf 14967070935)) (node (lf 3391829) (lf 7305793443383040573466) (lf 3391829) (lf 3391829)))) (node (node (node (lf 221195) (lf 900805696709787676) (lf 12349390886) (lf 221195)) (node (lf 819750800901554310) (lf 1080949679992406044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 8633941019886220738618) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857656139978) (lf 6272586616372495335436) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10403094675) (lf 864791193341919286) (lf 107764890763326) (lf 10403094675)) (node (lf 12819226791) (lf 8855491083462813499420) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 9150566950839874437184) (lf 16040845519) (lf 16040845519)) (node (lf 16712007864) (lf 7674566191972782178324) (lf 16712007864) (lf 16712007864))) (node (node (lf 720660063086346376) (lf 1035940073541779532) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855785096552530070) (lf 1053959967663112232) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12618104422856248672326) (lf 9150666041026793046100) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326247) (lf 855785094336987158) (lf 3326247) (lf 3326247))) (node (node (lf 53328528777241) (lf 918817891967893528) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 123709957996704) (lf 7305631303900850290696) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490145) (lf 7305658338692754096160) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155659) (lf 3162479) (lf 828759099197227040) (lf 155659)) (node (lf 87046200935750735069642768) (lf 1035911484024356888) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6644392003) (lf 9150548925446248644652) (lf 6644392003) (lf 6644392003)) (node (lf 1892579) (lf 6493992579054663139336) (lf 1892579) (lf 1892579))) (node (node (lf 1400971) (lf 981870490002604060) (lf 107763280150566) (lf 1400971)) (node (lf 26940786663461) (lf 7379472334386467536924) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 7896107285733515526202) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 925803) (lf 7305604284502109274124) (lf 925803) (lf 925803))) (node (node (lf 14161207443) (lf 963870384875814966) (lf 15570812990) (lf 14161207443)) (node (lf 35737416605737) (lf 864785690750451752) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 8855473088855513284672) (lf 53331750395977) (lf 53331750395977)) (node (lf 15973728446) (lf 91269397528596) (lf 15973728446) (lf 15973728446))) (node (node (lf 1269787) (lf 1080976069815566412) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 1053965465221333032) (lf 12416639129) (lf 12416639129)) (node (lf 122060220809414) (lf 8855446079352376918102) (lf 122060220809414) (lf 122060220809414)) (node (lf 3244331) (lf 7453367393773962166294) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3506553) (lf 7674737335355692335136) (lf 1597587)) (node (lf 123708011454609) (lf 8633913979596758794264) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490495683) (lf 8633913996089433210934) (lf 13490495683) (lf 13490495683)) (node (lf 15168209060) (lf 8191147077034557440008) (lf 15168209060) (lf 15168209060))) (node (node (lf 1187975) (lf 112159246352424) (lf 7674737340853250474026) (lf 1187975)) (node (lf 129204361715875) (lf 9150404801462079504412) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634004080183119200394) (lf 9150539925943575281722) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194319) (lf 1044926382410612748) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295474325) (lf 954865384644313146) (lf 122059750096976) (lf 14295474325)) (node (lf 132504104607917) (lf 1008906378532012072) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 8855419050058031251528) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260681) (lf 7674728321559367811092) (lf 3260681) (lf 3260681))) (node (node (lf 8043618171440365453450) (lf 1053959969609433174) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276699) (lf 8855256905078282829868) (lf 105015911276699) (lf 105015911276699)) (node (lf 999919527894007962) (lf 8855491120846208843872) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506491) (lf 6272613645666841002010) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 774702707851493400) (lf 1044926384021225508) (lf 11074117765)) (node (lf 15235080355) (lf 7822338305145354944536) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 8855355989767643299894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 114358336749576) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731789) (lf 819749699509993516) (lf 108863462883376) (lf 2214731789)) (node (lf 11068262641749675245580) (lf 9150449837458353291292) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082829) (lf 9150639005135377612858) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789224625) (lf 7674737324360576057356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118209782145171) (lf 981890281211904064) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 981890277923356712) (lf 12550856883) (lf 12550856883)) (node (lf 5704933395) (lf 8634058123372137234508) (lf 5704933395) (lf 5704933395)) (node (lf 3162391) (lf 6272586621870053474326) (lf 3162391) (lf 3162391))) (node (node (lf 10805813389) (lf 1080990363466727526) (lf 10805813389) (lf 10805813389)) (node (lf 106115691405471) (lf 7896071249239915102252) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001951) (lf 76974940848136) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260743) (lf 6494019610548032061466) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79790579942186610048679940) (lf 1080947482513244184) (lf 7453250308979743342630) (lf 79790579942186610048679940)) (node (lf 1351813) (lf 8855491081263790243864) (lf 1351813) (lf 1351813)) (node (lf 1646665) (lf 8855446061760190873654) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 81373255860236) (lf 16712016073) (lf 16712016073))) (node (node (lf 11879587985) (lf 981879286095626284) (lf 127556637884486) (lf 11879587985)) (node (lf 7449468971) (lf 8855401011470265925660) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 8265096213702441074752) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 7010456383720266088468) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954929301) (lf 1008916276754251848) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578662) (lf 1053954470104891432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531270608053633044) (lf 8855419056655101018196) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3490077) (lf 7674593214670058078230) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 7895909108658213191704) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 8265060173910305767468) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8265145767599913156766) (lf 6125012661583527231496) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3424599) (lf 122056126218266) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1044931881311010848) (lf 1106053)) (node (lf 106113677910173) (lf 6715389545532692463640) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 9150566939844758159404) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 6272640657369000624136) (lf 15772475619) (lf 15772475619))) (node (node (lf 80999653353768227677749252) (lf 1080949681536499740) (lf 111061815083046) (lf 80999653353768227677749252)) (node (lf 1333091880732508196) (lf 8043555121041219354652) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1663051) (lf 7822338323837052616762) (lf 1663051) (lf 1663051)) (node (lf 925741) (lf 6272613637970259607564) (lf 925741) (lf 925741))) (node (node (lf 1220629) (lf 1008906381418037302) (lf 111063828348996) (lf 1220629)) (node (lf 62125695672337) (lf 963864884028997672) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192777) (lf 9150666030031676768320) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195139) (lf 7231889370199221420052) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 1117004867103031372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614297241) (lf 1080992560946429992) (lf 136901614297241) (lf 136901614297241)) (node (lf 999917328870719638) (lf 9150639020528540401750) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3391789) (lf 108861718052886) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 8781541979780278698016) (lf 1409359877)) (node (lf 8265006124671624773776) (lf 8633941001194523066392) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295834821) (lf 8855301946572114755638) (lf 14295834821) (lf 14295834821)) (node (lf 65427854647335) (lf 891813890416492552) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302667) (lf 119855827861544) (lf 15570649130) (lf 1302667)) (node (lf 8633859947400709554314) (lf 8486340029205837201436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 8634040099078023069754) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 93467883945996) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 47832447000599) (lf 1008908580441292858) (lf 15973810286) (lf 47832447000599)) (node (lf 1080969475564880044) (lf 864793387331960872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178546321) (lf 8855473093253559795784) (lf 132505178546321) (lf 132505178546321)) (node (lf 3244301) (lf 7674737328758622568468) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 1008926172358901850) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454618) (lf 7527109346167288709164) (lf 104466155454618) (lf 104466155454618)) (node (lf 1794205) (lf 9150639029324633423974) (lf 1794205) (lf 1794205)) (node (lf 3375425) (lf 7231844337501482516506) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 864774700399067160) (lf 1044928583044513828) (lf 13221798021)) (node (lf 1351717) (lf 8265096191712208519192) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 8634031089679745056822) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071984270166999206) (lf 130851011411976) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473609) (lf 864785695783780396) (lf 1044949474571059248) (lf 3288473609)) (node (lf 792728653582860428) (lf 8633977032190565351452) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432133) (lf 8633977051981774651456) (lf 14027432133) (lf 14027432133)) (node (lf 1085498367650955440) (lf 114358605185036) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7896026202252887867526) (lf 1053947873035026439) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824083) (lf 1116998268757737512) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 8855446073854818779212) (lf 14698586323) (lf 14698586323)) (node (lf 3293463) (lf 7674539171474529533974) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 1117021359509012586) (lf 2214846487) (lf 2214846487)) (node (lf 12953575599) (lf 8633941012189639344172) (lf 12953575599) (lf 12953575599)) (node (lf 15101321435) (lf 828743704423596040) (lf 15101321435) (lf 15101321435)) (node (lf 3424585) (lf 93468823470106) (lf 3424585) (lf 3424585)))) (node (node (node (lf 684626317392527492) (lf 85771235426332) (lf 828759099599880230) (lf 684626317392527492)) (node (lf 56628540153895) (lf 819740897712603164) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 9150620988537844842550) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 6493929530858903093260) (lf 7449960523) (lf 7449960523))) (node (node (lf 1204243) (lf 1053936879865249836) (lf 13960151120) (lf 1204243)) (node (lf 11879702699) (lf 8486511165991677591580) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 9150539929242110165056) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 6051252713483388846100) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349911) (lf 1080973870792310856) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 981901273039798312) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916693) (lf 8855446078252865290324) (lf 14295916693) (lf 14295916693)) (node (lf 3277089) (lf 93468555034646) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 8633778871607937433624) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 9150503889449974857772) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818464) (lf 84671522357256) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440987) (lf 6493992592248802672672) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 12349341728) (lf 1597573)) (node (lf 88521223381137) (lf 8264916047727113371672) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161633475) (lf 9150593961442522431532) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 7674593206973476683784) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552835717) (lf 94567060045864) (lf 15570616358) (lf 112711552835717)) (node (lf 58827831877675) (lf 8855211860285916020764) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 8633995063081749282874) (lf 113813212455107) (lf 113813212455107)) (node (lf 110620845065368920025317422) (lf 7305631306099873546252) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182728842672787832836) (lf 1080963975187660854) (lf 130855037943876) (lf 10182728842672787832836)) (node (lf 91880723694654925561987088) (lf 1053936877918584872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085573325) (lf 8633995070778330677320) (lf 123709085573325) (lf 123709085573325)) (node (lf 3350935) (lf 7305703368091958116372) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 1053958870097805396) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184537) (lf 7084369473998944649260) (lf 136902151184537) (lf 136902151184537)) (node (lf 1558297154224275482) (lf 8855473103149164445786) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 1044946174291296278) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 9060024331) (lf 8191291205416773091360) (lf 2483134469)) (node (lf 2885984291) (lf 7822320290746845429784) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 7896107283534492270646) (lf 14295801989) (lf 14295801989)) (node (lf 13208400242012120989734) (lf 104462731952136) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1433735) (lf 128651921014824) (lf 936849889374634032) (lf 1433735)) (node (lf 1417261) (lf 7379562406379015110684) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 9150566947541339553850) (lf 5167996997) (lf 5167996997)) (node (lf 16040911023) (lf 1044931879968833548) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517438318590189256710) (lf 1116994971498381370) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080969475564863632) (lf 1008908577555300392) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855378520966094717072) (lf 9150666034429723279432) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3211535) (lf 7674755343157132083220) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635340) (lf 1117012563415990362) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244535) (lf 8264979109117012951084) (lf 35738356244535) (lf 35738356244535)) (node (lf 1745101) (lf 5682227753418909384712) (lf 1745101) (lf 1745101)) (node (lf 3522881) (lf 8191075029336124031002) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 963853892201398296) (lf 12349374500) (lf 319495)) (node (lf 1315073083908046852) (lf 8855401009271242670104) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 118211393151171) (lf 8486466144289054965814) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175145191) (lf 6124985642184786214924) (lf 16175145191) (lf 16175145191))) (node (node (lf 5436219409) (lf 918828891043889196) (lf 909831590682116158) (lf 5436219409)) (node (lf 96768634421388) (lf 8633995046589074866204) (lf 96768634421388) (lf 96768634421388)) (node (lf 936861435992506508) (lf 7896125303430559924288) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 6124994653782087483412) (lf 811059) (lf 811059))) (node (node (lf 18143619768341) (lf 1116998269764829248) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416491669) (lf 981894675969933352) (lf 12416491669) (lf 12416491669)) (node (lf 14430134467) (lf 9150621000632472748108) (lf 14430134467) (lf 14430134467)) (node (lf 3522841) (lf 87970996813846) (lf 3522841) (lf 3522841))) (node (node (lf 4228112411) (lf 702645107438092312) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 7896107278036934131756) (lf 12819325087) (lf 12819325087)) (node (lf 15101321423) (lf 5903633718300100444168) (lf 15101321423) (lf 15101321423)) (node (lf 3293515) (lf 936849887898239002) (lf 3293515) (lf 3293515)))) (node (node (node (lf 900803498022609030) (lf 837755301926486044) (lf 8781442903887011250214) (lf 900803498022609030)) (node (lf 88859811084653856798556166) (lf 954848888546983964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 7527136375461634375738) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962059) (lf 82472767504396) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5570224147) (lf 1116987274648551468) (lf 15973417070) (lf 5570224147)) (node (lf 11745452199) (lf 8634112140179386712092) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 9150548936441364922432) (lf 16040714443) (lf 16040714443)) (node (lf 2040040) (lf 7010483405318030360596) (lf 2040040) (lf 2040040))) (node (node (lf 101715094446217) (lf 963882479503720524) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841239) (lf 1080980466318344232) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 9150621005030519259220) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 96767089967126) (lf 3162407) (lf 3162407))) (node (node (lf 18144022470681) (lf 837753097467265048) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115624272032) (lf 8486457131592242069548) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321377) (lf 6493974564656153624584) (lf 15101321377) (lf 15101321377)) (node (lf 3375457) (lf 6272640670563140157472) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 7305793446681575456800) (lf 1204363)) (node (lf 123708011454621) (lf 9150359763266782461976) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336097181763) (lf 8855491092258906521644) (lf 42336097181763) (lf 42336097181763)) (node (lf 15637979301) (lf 7010528434717234380808) (lf 15637979301) (lf 15637979301))) (node (node (lf 7527046280383705464964) (lf 102263641554984) (lf 909828291207708714) (lf 7527046280383705464964)) (node (lf 129204361732267) (lf 7822239228152575868956) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509461699) (lf 8265096210403906191418) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090831) (lf 90169349013516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10537345173) (lf 864793392365174842) (lf 122059079008326) (lf 10537345173)) (node (lf 106114751783085) (lf 864791188308672552) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353743) (lf 8634031099575349706824) (lf 132506252353743) (lf 132506252353743)) (node (lf 3383707) (lf 936849887495585812) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 1117009265149542484) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 8043600165833586163756) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14698504347) (lf 9150666044325327929434) (lf 14698504347) (lf 14698504347)) (node (lf 3522871) (lf 15570485270) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 126452897726475) (lf 130852622024736) (lf 10000343173)) (node (lf 12013838499) (lf 8486403077401597247512) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 7822338321638029361206) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 108860778528776) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695919) (lf 136348770959400) (lf 7305766433879904206896) (lf 1695919)) (node (lf 24741897609229) (lf 8043645193033766928412) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8634112156672061128762) (lf 44535388872717) (lf 44535388872717)) (node (lf 7583965233) (lf 936849886958714892) (lf 7583965233) (lf 7583965233))) (node (node (lf 100615985504407) (lf 954868683179196480) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499315) (lf 900825483422728232) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 8634031101774372962380) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 15570468884) (lf 3326223) (lf 3326223))) (node (node (lf 10805813403) (lf 1080987064931844192) (lf 10805813403) (lf 10805813403)) (node (lf 96111964126363120197550110) (lf 9150422824656682041388) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 6493884492663606050824) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 6272640667264605274138) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 1035911486239457304) (lf 114360215797796) (lf 1368199)) (node (lf 1351843) (lf 8634085116382599184408) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 8634058111277509328950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 7231790286609372577804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14026940557) (lf 954857688331354156) (lf 936856486981271620) (lf 14026940557)) (node (lf 4228259887) (lf 8265096193911231774748) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 8855355995265201438784) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 6051225691885624573972) (lf 1728691) (lf 1728691))) (node (node (lf 1261025489527685140) (lf 954873081225707592) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12349374612) (lf 1080973869248479272) (lf 12349374612) (lf 12349374612)) (node (lf 8043744303020015894674) (lf 8634040113371674230868) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293467) (lf 6493992586751244533782) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 7084252369413516525592) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 9150485875051465343020) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 8191029983444245594120) (lf 14967070927) (lf 14967070927)) (node (lf 3424597) (lf 107762474844186) (lf 3424597) (lf 3424597)))) (node (node (node (lf 352267) (lf 918820095219302428) (lf 127555698212902) (lf 352267)) (node (lf 1035923583015338118) (lf 1116978477548240924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595131529) (lf 8855301948771138011194) (lf 128106595131529) (lf 128106595131529)) (node (lf 130857656139946) (lf 6493947545257412608012) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12013707411) (lf 900819990092513334) (lf 7674737351848366751806) (lf 12013707411)) (node (lf 16040452263) (lf 9150638988642703196188) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 8634085138372831739968) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040845503) (lf 87970862596116) (lf 16040845503) (lf 16040845503))) (node (node (lf 828750302635278484) (lf 1053954470104891399) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 828762948696850582) (lf 1080981565829988392) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12618104422856248672278) (lf 8486484176279750525014) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3424553) (lf 936849887629803542) (lf 3424553) (lf 3424553))) (node (node (lf 53330676293661) (lf 954846689523728408) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 8265105209906579554348) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 7674566185375712411656) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 91270202834976) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p36360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eac1e0446580c21192939c69d0e0d1eae3f987aaa31701048c5406f807e01ba3acc82b0eb149c603d80c9058600dc047526f81e2055c09a526d810a07b4932526b83c60302934c4550b15452604391488e77016c020807281471cec0515267808245a23bbc4b501961dda932c0eb0fb313bc06047178e2e024a037c16900dd1d1640487448fa71f04390470d80a6020438687d88e6f028c39b882d0fa5498e04382ef018112a604484a8a4c30ca4060525f81ce08aa907c0a3241e04da256c0890959497602f82f1018109d61b28274a4af495c256525b805a024a92cc7250f0d1f6626c8053080a11b422345138fb2144a92bc01d018147ee8fd80a28e7f1cfc051525586ae0df2929c05302b604da928c4290c4d1cd639a80a2a3f347e413b4813905e204c36c524f8d8e0cd2909c053051200c403347958e4a1e52900c15b019a0a2c16e82748ef70e1c1be427580a6484c3f9877b04ea00240019200a427014c394874f242549363638330a4970adc196475b8e961d6a903c00d0146481c387478b8fe61e2a3dfc81b0f7d49263619158a48f03ec90f47cb8f5a1f2a922c6c306691c5e38b80a2a4871cdc051524185ea1b223a0c02f00a603340d680690e82045a91fd22d07d148f6213914aa43b4874102520d8476483291dc053018a023c03487250e5d0a661ce8298a47315242e08596a3df017c8f7523780fe0a6291ac28f0f022092919c30707d11e8e41787a2a4630e141be522f8f161fcc3995217810603741669216a45b20843d9522b85e209f23c0c80f0f0148a62a191e28e371c6c3f051ef85e247ba3f6c53d0bdd1ebe41787ec8f431e8441887ae9043208c410473d8e7a028a913c10f06b51f7641787dca44b047c1ad471f87c61c7c3d0522387f647ce06d91f28e831d044168722a44313c4060471581b21c5290fc05d03de0dc40a547858536028c90387848f0720ac3c1521d8eda1c9640d87248f23015c1458790a437056c102521990621e828bfc03f22fd1e4601780668e5b20b439643198f220c6290bc04701351de603f80570472485c14d87790f9320b43c24777839a06bc05180910e2f1cd4415872a8e2b020c01e809a8e1b1f2c05187170e7d00163bb877b0e1a1c5439087c900091ce639c80a2800b001403547c590361f1290bc23904ed48565c782971675484e03380010269458e020916286370c6c0515211811e0c5c396882d0f251e5e3cb80a28e97206c3a5520f8e96206c39c47978e761d3409a431b8e7a0c6c38a8796800b001422351f38106070c8f9474790561d1a8fac055006203340ad8067014647d4390520d85fa017c1b7827c8ebb20243ae520b86de0d62904c05b00dd1f0641587c0a40f20b439b51fba3f61cf20d2c08503494816054832ca40703ec0a55201826a019c3a3882b0e4147fe10291fd822e1dac4168740a3ef021c8fb5177811245da8fdc2750e2a1dea8fcc77b01461c5439e51f785f20ac20d4c085020606a23c8c0a30f2247d64158734a3e7011404d51f180be0bf48f7c23b04f901d602d8074a3db017c17e823b04fd11f6021847ca3d702140d4479f8d461c0a38ec71d0f3d47a612282470dc1479e097826f1ed1479633086f6a3c71594379c7e10de61c6e38d8826a3c307f42f747af8f5e0f928efc14106fd477637186f0a3b7062c0da51d9823e05f28d7d1af0f411c6641087190f660f8a8ebc30307c54756374843f0af9474e19f835aa3a30e2437d51cf871a1bea8e6c7fd0e361ed41f2423f847e00aa38fc71f0f5d472e1f2836923931ebc3ccc8310f31471e1379092a38b17b48e1c7dd105e1fe28dfc391237d47061a091bf82460d6a8dec12f06d1205640a86d8a37714a436651b98eca1f7e41187dea36f03a41fd47558e361d528dac0651bb946ce3f887ff0f4d46c63ed87eb90621faa8d7c8311039197632e86f6a35b039c19651ab8cd21bda8d4c7190f3a0da28d3c7db0fcb20c43f251a5875e0ec41a682aea3470cac19180c0a343092c17d82aea33f1bb4097857ea33b0be4156519b85ee0aba8ccc6f1232f17b429ec82110461fea299c533015a14f28cac5410ac5464e0098027087146461d783b3231f021c11e82f9055d46361e483aea317016c071806ea31316cc116822b03ca0fd28aac41122a9461e04484f3082212b28c2c0a9015a162c2f35183815a02f411551818b1645b28bfc05b01c205cc03847c78f8e1d36404874c8c77117c31d86e0a2fb0d041ac517b816602e4015423f847e0904370517980c213cc22e517789ea12b28bac6c90da20bd427e80c0a2e704042af51718db616228b7c4ef22db079c2f3516b881a103c1aa86e0a2d3038402d817900dd459e0b3916581f604aa119c0a7016a08ba116c233015208b28b1c05b090201ca8b0c5f922bf13bc29d515d80b6038c039515b80b611fc039515981ce0fc419a51578232096c0155155811213cc252515383ce17dc115514f8112102c8a7515189da0184239840908bd11f602d80e508fa01ca8a7c4c309d612928a6c5570ab21b7c1ac914b84ce097c015514985f60ac28a3c243055945162498598a287146c29680c0a2831b94379513f871e1bea89ec10b034544ee36d86510c9a0bfc13e51398dce1bca89bc5510aa600aa89ac33b076e0e7a899c5c10a921652898c26f051d3546284850f1aa1) (ReplayFast.packedGroup 6 0x461a9b9c2fd04f9483e02a920ea4b3496491b5371847248da9b7c04f00554db630886e0a6d707a40818152a6d313e4231535d89e64d729b3c3a923394d9699985ec866f037404f432f866e02ac19753638a8215929b0c0fd03414d7e3b187f8a6bb104422f535b81be027a9acc04909964d5e2058438a6ab1b743135353872a1bea9a8c3910df54d3e131835ca69b1994310534b86820d729a4c39106bd4d1e0a0858ea68b10bc9a1c54d0ae94d0636d86230c42013c2068438a67f10cc313533d8fbe1e9299dc6090cf94ce629e86f0a66f18340155335903e1bc2999c7f90ff61f7441085650da61bc2998c60d0c1600aa930c32124c14cbe35480c0a65b1b94995c6f1265348b41f25327824e0d72992c3010d714c8e1da83e4a6430c9c1fc4761a4321d8298fc2a50cfd4c763048622a6370d041d65319864e1b3298bc23d055d4c561a083c90e0a1c0c1d682fb09fa1ae20dbc1ff036d4c4e91c9311a6161fba987c3a3261b1e94985c8210de14c26277853101814c1e27b86b8a60b150c2cc53038102139439a53018106036c06052ff80920272957c0e9255d1f0e39687c28fa7111c3e980528fb3079c07487d8a5f700d402a80c725f6202c97ec7470e554bee0d9808ea5f3183c33e52f7a18e4bd623590c2a5e70bcc1f5924ea5e300f404e52ef85ea1b1427886b8a5db02142eb85cf018200640d152eb83d2040c0d052e98b4644f2973c10906820682972c0e322b7010c8ad52e383b60d9409a52e186860d6a96fc0cb007212fc04952dd866202fc29b52778c2e49da96dc6450dc14b663628334a5af49fc0e5436d86da4b5620a84130dc14b4e26981c701394b462078438a59f13b422f52cd8d4e1c02965c5c1040d494e06e9252a5930cfc1ac524f81d6493a963c47508bd4b1602e81ef01814b0e2e98704a58307c40a552bf813a16dc09552bda3920f8a929d217059a011c92952bb8d621c02948c0e325214ae63048620a56f07bc17983eb06e20f7295ac69d0d014a4601f9290a5670bd43618330a4d7017493552b18b660272957c5f9045d4ab60f983dca5570f1c06052a98d061b741ad52a785e607cc93252a5825603fc1ac52a38c1e1a0a950c3ff08894a7e34f80c0a53b03ec0a9527d83de017493e476b8e5a1daa94dc3770dc14a663048682a52f1fac3fb85eca52b13b422e400d8e9a0032949c4ed0a6920ae0f2882a8f53037c0e484d30139144e39a85128db31ea436c529182ee48228fed1fd040d1d6e09b875b031d4a3e929809aa51b1024232528b86820eca944c4fb0812117a3f4c7e902954a1e1ee83010e013f961b88fe4a50b0ffc223528389da1192940c1ef24eb03ec0a5526f8a561b4292dc5230da1494e2dd809e8fd304141ad47598fd22042102c0f5039a1cbc39587310e961d643b78135031a08141b0839b07be0f7291dc08f0e5e1d0c08b521181be134404f5201845247e62da8230a3eb03a411551898f6e0f928abc5b3045d103e207840d0dc120ae0ba882a9fcb487c0a88105076620c61ee8301105f174c380417381c205cc01f920890370b7414380c9006e0b0c40d482d81d214d2415c045038649d2411c39d1fc9206e03d92108e2f01ec38b481980ae47e231dc0610c751c36270870c800b01640024817839e47d240ac12122ad0a6603f82988e8303cc3a0480f80f648ea406c5bb2311202e0e7926e9013073c9294807839e48023bcc07b24b501ae171877880a7014c035406780a6019a034c05300d1063603e818c812701ec049429b80fe0a6a0c7c07d031d111e02c8446811f01ec047449581021252222c0590889112e02c844a88930164224427780ae09da09bc055026d04e602a8138826b015409a409180f60242037c05d00dd200e41188148fff208c40147e790461f9a3e7c8230f9d1e76411879c8eff208c3bf475390461d4a3c7c82f0f1d1d8e41787628e23206c388477390361dca3a1c81b0e851cd641587348e1720ac38547b99056201a3dbc7b90f6d1ea63dc87a88ed31ee43b447578f721d5a3fec7ff0ff91fc63ff87f08fd31ffc3f447e18ffe1f823b3c7ff0ecd201640788048fa3203c3e8471390621c4a3d6c7ad10191fd63d687f48fe71fcc40547758fe61dd23b7c8090edd1c3e416870e8f7b20b43de4771905a1dc236cc8190db1204640b86d88e27204436c400d8e260032388c71100191c3e387800c8e171c2c006521d80a60734067815d051600bc0d6921ca4ff036401e9208a457017c91551a1810e46828cdc08723354676043919ca2c303a48b044a581121292050c0830141027e041809e84fb017c13e44a78112129a255c08909550a1602f82848503017c140427f80be09fa141c05f05050ad604382b4855b021c15642af810e0aba158c0870561451e04391468567021c159445f80c2117a0a5c05d0295054602e815082a701740a9407180b601c203bc05b00ed0276041809c8137020c04d414f80ba053a0a6c05d029901ce02d8072a27b021489e41a3810a068a0d0c0850341069e04281a688c30184230446380c2118a22ec06108b9491e0b59246a2f310448bc515d808245728b1c0e522c549f61809220a4f71db4102527980ba078c0b7814aa43b4874033520383c601740b39202a4ef18540154791819e1e4293ac0db010602742d9822aa2df17e48b743c18e9e)) (q (ReplayFast.packedGroup 6 0x247405880a5010600440438021010a21ac1cb82cf07e2482413e88bf10463e946f3815b1e89208e1b28dd505123d0a1cbc0b1004209f41da81ab123a020c0428357072e0fc425dc82306ca3b547a081b31cd10e5e45f80a50022482443580af010a0fe411592c3135a04bc7a28dd505163d22199c0a5010600440438085072221ac16983eb07e23d349048fad02b637b2142c0af003e052c1cb8391015e21dc25d8333050a007c0a98e5d0df6225448e89b90676062c1d087a70fe2240c36986eb0b2e272c2df87010d561a8c4e8868713a9240e43b828509760ccc057801f02a61bec44a891d0676397449789b890f300b40334397850a0ccc25d8877003e02bc0a5815301620f7443c8397072a225247ec6630ded18e631c86e090f31bec44a80851cba26e40c58fd4872f05bc0b5892a850b0ccc43b801f015e052c1429353072d208e04180851f4a3b840d98e7a872f24741db8958850b02bc00f833302964d4443b891d076a208c1cb84bb10f2062c05880870042021477193b512061e7c14289cb117e23f41378fbe920702bc00f814b076a4ed449248fd8162029447c8331052e233e4e689d090f321d444a83b726a221e2411c01f015e39740a943979372242c1db86fb072e251a199c4bb10ee007c057814b02a6240c1da90d7276a23f4199818b1cba208c7898e92866702bc00f8153076a02c40528083010e021496189b1066608bc7e98fcf1d123ed415d83e1119d26c6057801f076a052c492c0b1014a0cc477148fda76a21dc057801f0976240c86b83b5029623f47898ee3076a02bc00f8153010e021472e8703139a1b0c49288c7122a242c14b818b1fa1249601080b1015e007c0a983b50f3e0a1472e8087124a0e740c588b1255226c2771c3f502de0fe2487c083010e021473e8fa703663b8a47ed3b510ee02bc00f81530976240c86b83b5014a397496189cd104608bc487818b11fa0edc4a9868b119d23f60438085118e23f448a81ff052e3e9a9dbc2d30162029419a53b5810e020c9da50d78106021c86b8871276b098c16a50d7a1ae46a275cc68b1119240e25d8877025a240c75c52a984de41aa75cceb910e946a63478890a20b3c7443890d78d1627344464f1d8106021c19382d29207007c057814b120605ac90193ba9def4a644c249b3831626ca72ec089010a4eca475c8e70b5223aa481c8771cba3bdc0968eb91205273604480872569246636e835c91eb23d44e6868f11e123d6343868b11e9240e0448083010e240c46382d3064e4adc48c92a90d0e245277bc01f015e052c77b8f1382d6480c1fb4ef7803e24ac93c8083010a3c7272ece5d11fa020c0438903118e0b4c1818ee787c61ecc741c8210de9397625d8877025a020c043833b0dce397443c83690f361e743d187b3226a0f8c18182bd05a621c272ec0af01620f7425d8877003e052c05280831dce208c2d4822f125605ac9da80851fa924ae04180851cba3a0a411c82312553b9e373833b125f04b449749259dce2492749c083010e0e7475781b11e25397672e8ef703623a4a495c8770976221c48586e7067604b405880af01060f744a383b712560da472e83a1215b1e8c3cd4e839d063eb2773c01f24f23b9a492c083010a24947764eb98676252e37383690de21c7638e8828927b45741fd492f83160e848d487a4924b3ed40d98e88923f1f84413913892070224043868b25322452411d203003e02bc0a5816b0976054c4858887125e251a25dc877003e02bc0a5812d124a12ec411801f015e052c0588083010a0f7410c891e9047208c10c83f6904702240418087010a047c1ad81cb0dba16ec2d781f50d06240c495893d128e208c4a949038112021c042890312162454411c493215a208c882490f92960edc487492b8dce0cec1db91ca924b020c042816f02d6072a25dc01f015e052c43b80b10112020c492821924f20f742dd86fb131e24744ac83b71d7212ec86b4925803e02bc0a58083010a247e08f81ca90ef247c43b801f015e052c08f801f123e21dc0418085039649e42dd85af124a24ac1ad8089010e1b743418931092643aa48fc91f276e4eea9dec0b1014a0cc29ddc083010a3f6476081af202d4ede48f92031dcd4ec634e86cc9dcf020c04293ae923f007c057814b02d605bc0a980b107220f7448f93b703fe4ec2741cee703663a0a72ec1ad035e39729dbc083276e3bfc9dcc1b11d314ede0428fb4a76715542ee85a69e3b3f5475c81b11e3924be04193b3276a0edc49753b59d7206bc808492fa58624bc0ff9016a76702147d58fd503fe0edc9d8d2c3125d4ebe7908fd903623b029d6c2f7048609fa9d5c0e7275208ec91582f1065a0cc432b86070c420fbc19f86e106b60df42b681c522cd4ea617893a4a74f012404f42498492092c37053a5847609fa9d1c40d0a9a196c21c53a181d614e2963c409258d4e7e07383f106594e7606480d31b714e6e0f583a903414e66073939783ca03029cac0e703ce03029c9d0e108de43ba9c8c4fb08c54e3e17782c9271b08f4156538b83ca0bcc1f783dca713009c9b6913702554e1e0208070a70b44bc84b862d22414e0602e9380a7074ddc06080850765397e25a84b11cbd4e06030858ca6ff13ec380537d8576023c9179236a6f7075407a818ca6f30bcc1965377810e0be406053758cfe) (q (ReplayFast.packedGroup 6 0x1b8c36985b10b6635d44c58d548ecf0e7c961882f0ece16a41da86d50da61aac6cd85b515fa062c1d087a50f4e1f7c3f885990b6216cc6bc8d59131712dc2b147678dce1d9c34485b3188d1d9e2d4839f258620bc18083b50ba61b8c1ed85b31cb61ad43b386891a911d9e2d985b51b12395436a868b1c1e19b41cd86890316262c1d080c10f4e1d9c6c685fd01be03ac16982d704ba0ad26c6c5b30b6a36242d88df503ea088c0da81131b19396e3448d549cab1a244c34e0f8d122fb26fac6891a8136363448a4c9b131a2456c4c5b98da1aac638439f8dca0e7c2d48d82873f1b8c3728d890dce316c36a86d31caa0ed41e98cb11bea16fc37f8d8d0c1e1b5436992f90cfe123c14a859523660e7a6c6cd8d196137d670787009b1b36343448d451bea0e8472cc7a70fe2165a72ac6e50dc636243818e0f8d56383a729c6891a89387e2da81a29c1f363434485b31a8937d60c585bb15cd37b60a683829bd31a8c3804de58a9a1b826ecc489250612324d9c03f00e926c61c391d2935b0f3438248e78c0e239a4c2c6230c42013c9ab4979868a04741ae409981320b4a495c427086200aa487c0490141242e0448087254523ae137907e91934ed416047779ee641bc1b290b285830b043bb88c8919f08941fb489182264d8a160c2c1112223e4467868f13a9239e32d8620919f0b0444888f90d16233a46fc6230dba0d6246dc6b90e01231e4638e75096239c2463c4b509723e2245fc6c10a7522c619883fa913b1b7c1ad489180f21bea443c22507f5204640887e10ac50cce3f0881085830ccc1608de5220a46a243ac69113610b0619980790112021c94c81ab0106021434589b31f920b04740433380f2231c44388df06761b9c19948239dea3b940d78e5a8667022404386f1103e212446d8333102617fc34188f10ce219cc84f43338a8616b4473407987260ccc03c93b5118e21d4373882311be221e2db886e909302240438848904721c437988230112021408985650a7e150c47388eb0b4e07f42df887fa66617ba43ac5bb10df272c46d868911e12126344929911e1208e1c888488977243c495839d097501e603c87778112021c345929912611cf634c83978fe61cf2128ceef035e395203cc2850106021c0428de5072e01e44378251121e242c2d585b7116222a40c5808d1cf9094643780b1004209f400883f107da45a444e818b116216ac4858e93135901e60448087253202c4010827d015e0294041807906ae0e44411825107e20fb4115889d0b5216cc4d9887f0eee02346f68dbd05163a823bbc089010e21d445f888684a3243c75c407980f202c4010827d056e02940088087010a3ee4820825120920a2c702904f22d201cc332889084a302140438fb90162008413e83eb273e25e203cc0b1004209f415b80a50112020c03c808704a226144118dd91ec6383c8338ea100aa0a34835906325660fac9cf83310d8e41b48328ff720d2139417687769bb302c40418087051239a46ec8dbd07d64e7c70f8df506ca06bc43a4823814a00444114985856e02c405280830022021c0428e7d1f7e0b0c1448fc71fa237a4198866500e50e5e1428de50162008413e82b70112021c14b839707d64e7c94c8915111a26cc25d890b0b6e261225dc083010a12ec4954397852e0e4c1998de50112021c1cb83f9076a394c94c89150dce0cec98683a09ca7379414b89cb136726cc2d689858d2226124ccc12f02263b721cbc297015e02941cb89cb072226cc432c5a904550e5e05780a50106021472c839706ae272c1c8888d10ca08ac2d885b313322614089808d1ca52276058802104fa021c0428f471f7e3f1c7e58de906ca2272734c289050e387244ec28b113937b604180871d5206c478549ad8106021c786909920ca3aac70f81b1051621ba448c087209237b4437830b112125e64d68ded10e921fe43f818b12f139660418085057e0ae473f490f810e243c72c81af03623bca72cc90f0106021c72c81ad1d1d37b604180871d3a06bc7f64de7a61a0e7a4d9c9b31119379634885bb1361272e0448087253126c604480870d163bda4d6d04b1eba0d94820499f892616524a3c5c11f3924be1da92c290ef1bb48de4333850a02bc0528937066621dc44a818b137216a42d589c3133e242c1c8886b0456044c0fe8efe924b1bb409781130afe469c2b2490b803e00441c8812a90ef2474058802110ee09f40418087010a242c47c82d307e20d5c0e5490b8b5e26e42dd898f0112020c043808506ae072c94c83ed13a222fe14b8493117e429243bc87711f216ec348898e9207150c2b248bf9eda0d9483343978106021c0428e791f720aec7dd43338666225448e80b30162029404180870042021413e839711f216ec2da8f1d05a6263c4e189d50a720fac2868fdb1f860d947a748778106021c16a4823872248221cbc089010e021494c85bb0b5e27444c789b9052e124c7e643338112021c0428333072e208c1ab929913a20a5c7e583ed121d208e1cb83330162008413e8391117e02940418011010e02144359209104639e47de8f431f72379415d83eb07da056c7d448238112021c042929913a20a5c6f482891f7d0e5e199891d016202940448011010e0084042839704fa22fc1c892992412274441182971f7d0e5e1c88396866723e4199839111f2) (ReplayFast.packedGroup 6 0x4e443488530dea207c3ee8808902f215409388409013043c2b585b710a904e62bb806102ea44848859029000f01740308f8f039e017c846801b0c3e41741448031242608d439087230e8e1dc4404813904aa001c07a8365056e205c7f1910105c64d9c85447ed8896151e02d80611c7d112e282850f026211b423487ed13a61bd440f88270fba1ff46da8987133646542b585630bde151c2a28543136a36dc0ab844b10cd36de4d4805d00b617746ef444b82aa119c0e781370ea21f2c225862b0cd5261e28787ed0a0e261c234846d00b610cc71e4db588da271e02d8e4c8fdb11b402d8e4d08d211b402d87ed1c7920fe05a80190b76068a3f6c61f0cae11b428285110a1e04c402d8f471c16016c02f8e1900ba37744e386ff026620fc4e4873d0dea073c3f649c780be016c70c823500ba37740288e370e06076c1b282e90d863894143883723f51cf602f805b1c320144727813305d61cf24b4c7d31b9a36d40d78dca8fa71f4c6dc81b11bc51f4e0d981ad1b6d1ef632e8e2e8017470c2b540038016000c3e94669806601a421287bd0e45198619383fa871b0e34455465d88da11bc86d44458e421f042224131888604c2139c28905163bdc1f89052826309cc9a981310a0202dc05a80a700c2017402d8231138e1974422889b11463b94755848b0cd23d5c81d833511720d9480586bd203a1bfc81f465d938e02d49a980a704621974139805d0df61bdc33088511d3a3b947ab896902b20d5c77f4661816e029c02e86690cc20cd47508ee505163ddc0ad900a9d43029c05b833500be213c7248f0b10cd19761399353016e02d4053805f00b6386437d86f7072608c47008e9d0cd2198419a8e250712392475c8ea11d5509ce9a981310df61bdc1c98389016a029c118805f00b63d0c70c8e010cba09cc7554f4380c2017c2368f45211a19767a1865d1c913d1e030805b1c9611b488f4f4580c201742368f8f02b640a27a1c85b0a1e219a785c31320e125a605b80a705120a2c82989690669271e1c48cc084e719643318f0b04e6143c48b826f138d3c364a18313135125a632e91ab12d13c2e32c866712d13a864e38313129904c637d8395026117c614382891c4904ce030805b1c9e18b471f4131888604c437d85f100be0e2475081332126425c42d884f016a029c118805f1ffe07fc4208845017202dc92790710626219c8d585bb0a6904ce42280b7014e3924145865d066a434c09990cc9d43212c030805f00ba016c6ee8e471c320d947248e3702661bfc32945f1816a110c05382310df6017402d83891dca17c46ee8e471c02055c7558ea11ba20d941ab8e371dee0a1c71292f31c9917c605a80a704623b9402e85f102b63aac0ae82891dba0d5c77b45f19dca018402e8f5702b23bfc1ab8ef7051222cc72a85f10b160e3c3fc853f11561f742b24ef780ba016c779cf611c16056c7f94ee580be017402d8e191dc73da40ad8ffe88870e4c37d438f80c201742a6858a871b2654137890484e7243413789ba826702e4053865d0cc214ea098c6fb072601747ce91271c4e02d40538131046240ec0ad805f212a02dc77288448263018488f805f212a01747ce9127071a389c37d80b700a20e3c7728837113604cc0988ee30e021bdc73a866108f6434445a911305ba033c1398443088200cc9034ee380c2447c1c68ee30cba228c21f88b49dcb0a2c896924f21a13a3e48689bb04de22ca724c8451d1e212a713c05b1c950e3602f909500ba01842c688ad0df61c141c68e270dee1c0405b80a7051649148684e2780ba01842c683eb115a269614590d0871b1bdc382870100ba01842c686fb00b639243f886c125e619844d48e27115a2694189826f12860e344834ee38172029c29d91269bb7055c6ed4ed99dc6056c0ae8ed89dc73bd40ac8f529dab02e405385ad0a69203605380b90a7614d4363880c9d733a841378eab916608044504ea9850e38a2750c90d040223ea74ec96710a2080449c4e9380c2017c35186529d1f09bc42f4e7f8b7216ec21c4e75816e029c96c475f8ebe380a738c2c9065939a61e483f89cb7017c02e83d3068e0e0a72ac845115a04bc44d4e0f80be016c708906f051a410a6c6c28b051241424b4c8ff04de25a26c4c2631aeb4d541ac4cc180be017462dc33f06fd262e030805f117f181c32847598dd21d648ea48198a8247542f687f38fca1fda3f8c0b9014e22fa13bc05f00ba0f341c04005800a09da3efc1d503ae472a3ebd1c907c91f2601e80d900e11efe3df87d48f5b45ec22f47a789f6117a342c60f0d091d7e807828b20011cc62658697881612922d1c5a323d50e768f4827c831b125434b87f30fad00261ce82bb0e62063400080090f4d1cc63af875d0f161cc414c8003011d1e9e16d937c8f4b0fb41d6478d81b606f404d441988321b823bec16702990e5e0ea80f5035a055c3ad431581b201ca187c0590c5a0c26040867504720c2440c827700d61df418787ad0d2d0c26184829b0f1a1f243d69243062a1a5a184c30b06120e5c34b46d584021b4e99486f4873f1b8c373839f258620bc36986d48ecf0f942b287df0f651b562d986d507a6316c3448c468dab330464c86ab0d123312369c6e30ece1b4c2da8af88da70e7c96186e30ece16a46cb83b50daa1b4c0c583a10f4a1e9c3ef87f10b32)))) (q (q (ReplayFast.packedGroup 6 0x172e2e5873e9d731b0c6e24e2f852e44d26efc71b0de92026030805d0db6163a2e5c7f50b95082636f858e826704cc104846700c2016c7908e3321ca377c271c46b21c104ce10481330b7e4e0423380b9014e018402f801d0032003c27185a90b6616d42d88537087220240958395070e38bc75c8de9071a265476ac43f21193ae609985bf2702138c2d485b30b6216d4233801d001e10e400c880902560e541c38e2f06ae017c02d85410aca1f844139141131a22f42118e3d210e0a2482c4e2f932226844d5890712ee150c89c8423107f1c6c2b144e38412119c05c80a70a6a133c271880980c2016c6e88f3108d63ca2271c467041202e405385351daa20fc26284d30b7616dc26784af0a0204cc2df938100ba016c78a8e2f02aa0e541c884e3101215e46ee846b1f1520264d18991110626ac4a1933303fe17ca271c06100be017402d80511c7e3e3c84690291d9244647f181dd019a138c07a8808841304cc2df80611db63ae47828f150412151c77b911d205217ac78742098b7e3c1478a85bf2702017c02e820908da424c7cc83570af2417c14488ac9e2b02d405381c502ea08aa782c019001e17f42da85b102ea04aa41dc4e700a207742bc883b0003033c14582dd0e6a483c390800100cd3ae60308eb91e0a3cc276dc0611db6439423690ee938f06344e3431988d64452104c5bf2702017402d8e011c8e37742f585791345063623691288267119c0c681331e2a0824236846b1e5a444c2fa9110841306340998f1504120184233911d08de3cb4885420980c2448478a805d00c23e3c099818d1e7617e4814815b019a017c84690e5063208249098f32841301740308f8f0bf240a40e7815b019a017c84680b9016e02d40538051003a1c84393876f040e08240d583df249e431c16e83e122021bfc2e792ed22463f8c98181af22323b2426384a49e7b22e418688a09e77018488f4f3386ae4172797c1db04e93c56099818d00c2016c78a8e3f00b6119c72384691c7a3cb600e800f0ae63cae2d984388f271dc43c94f15826617d47134e438d561c0a6efc01d001e133c2b984389b8b02dc05383349327390c25c8dc48fa3407c236902082673c5418c806100be04cc3e8846d1e163cac4dd8ddf0c32195435186ab137e1a1c4de47d180b639340998f15063204c44e0805d00b637744c98f2b13760e3c4d1857b0de21074030805f104a1f4430c84710caa1a8c4df8509086625ea795c43f071e268a4c9c4670172029c02d8e3d0b6e11a429a8e4682673c5418c84670172029c02f805b1e5638644c98e3d08d2391c72681330a75264e18c81311382264c20e86f5103e1f742b541338fe2195c09989ba9e570c6478a8467003a003c2368f0b08723cac26791289e5702e4053805f0c3e3cac29d90931e073c0c82f4f2b80be3caa785c46b08da119c05c80a700be445488890870a761b1c78592f49e57383c4594f158632063477b806100b638fc8728f0f86ae3c0c82e4ef780c2017c846418d80c23cc479f8eb908d6119c77b818d1e093c2e14588b29e0b11b479c4f03851222ca77bceb908da3cf42fa8f38901306bc4044edd8de21c4c40e4eb980b63742225c1f502f90c6602d85e9063237442f4844b06323ae418c8edb80b638ca75cc05b06ae382a225c3190896271a755c6070c453aa636d858a9c373aa470d4e2f8032003c6dcc5bb0255112e05c80a708ce0c646dc853b0d8e001c0988e2f00be016c70c8e25050e112a750c89303fe255a717c4670172029c2db85349b73001c02d8e469b6f19ac30386268633001c33683191b6e001c23381310172029c02f8db90a76424c1ab905f051222f26dccdb9063236dc00381311c5d3a1e88887f1222d38be02f8357117a383e7078289051a424c36390709c1f411482f828b0d8e414a6efc4670172029c8948e930a7536e66dc8dcd80c244826dcc46b222a119c05c80a7000e372c8944319800e119c05c80a7063236e42358f3b1e56372e26785349b730c640308f328633001c23381310172029c03083191e5e14ec02f80611e0a3cbc3638f17051622f4336d1970de90c66003846708d63ce40c6c0b9014e14d429d86c70fe2017c2678f031e5a3c54067828b031a1314792418d80be3c0c31682eb09d2017476d80b9014e14d4257853b0d7602dc05a80510032006c0408405031a19b433a8f0f055e0adc18c8ed503aa16ec0d18ee89b6f001c23380b9014e018487290ef08d614d426790e09b6b0e3c4d549b588d6437a4c3cd8d1c1d112e45e93651155001e030844b000e4392404c07b005a0244397872b0e4a1d2c39a806704d604d23c6c78d1f6206c474b478d836606b47434007800e02e405a87ed1e8e179c283844b00c24484237910b0b5a018402f908d0c3e417414488a6800f1fb400381550f1a3d1405a80a7038a08aa3c6c0070fda112c030805d0f1a05647c7478d88960184798450582b63b7209cc06100ba3d540ac8efa800f1fb422585070a2204e4003850508de0184885450580c244842bb861f00c2017c02e805b001e3e3c8468f3102fa417401780f1046a0a2490987210e461d1c3968771026e4b8c12a81d522020adc7f183ed0f1a08cc76481ab0121001e2bb846f08961414288813100c221a437a88270ffa17bc8908007221504e63f6846f0896141428385110262) (ReplayFast.packedGroup 6 0x2e4053805125e6389416e80d30146483c3b785791c4e0b2c29d87f10d761cf2165c0b7016a029c02d85e9040e06ac0d692ed1bdd06f641981cf00b6017c70c80f108ce02dc053805110161d240de879701aa031c0698e471b8e38941718e3d07fe00ec7958e4d1c421b1c1658330837b017c02d8e1905ba0ba41758e251c6e393c1f58e751d72271a03ec13908ce016c20f8e4708d238f46ff82570272107c4e3850b026603c4210805b1c8e136c21d80b9016e02d40538051045e06ac03e84e31c6e06f4288836107ba0e6c2c980a3241e1d742bb85791c4e4dec8b681971bdd164e05a805b0266095c07884210272107c72384db0876029c11781d5037e37ba288c2570272107c4e3805b1c8e04cc078842109b610ec0de80b5014e08bc03e82310a1601443cb81dd0fda0e1c486450b80be016c70c80b705ba0bac71292491c9d138e02d80b5014e10ec117807d00be386402882e906ca076c3cb81bd8a22142c102897a80fb01ec03e8dc7037a37ba21dc05f00b6386402883f107da389471b82dd01ae0d940ed879710660e2c41c441f8842095c09c813308ce138c20f83910875107e09c80a70266108427184670172107a2c8c3e90be6151e3fe87b489c703c405a80a700b6006400785e90bf24e0472581dd09ce15e41df88570ea2086c3fa88830b9216440d18def0362164c6e38e45098e0272210c05b027204cc233815502ae38042108e3d08d2391c2fd843b817202d40538f2d0a69108602d813302ae38040aa8467016a029c00e800f084239fc115442188ce37fa12bc13300b6095c13881591c6509c602e8f80826b00d403d80f1039e0244063872f0e561d2c388873504e204d212bc05b04ae38ca171c0b9014e13446ff853484af43d412b80cd019e031409c846d05c642dc7588421200d0b8e12b80c5027211ac23380b9014e3b6c36385371d82134487042579db604e423590e1026600bc12b806708ce43d4171861f130d0b8e05c80a70d8e133c29b4257a1ea3b6c12b82e300ba3e0402d81390266043c233805d030220342fc938121e615e442b42e38e421d1c3918133005e04e4087846700be017402d805102f620cc21d90171f0241f43a7880b039e03c487584e1080a0b8a21dc05b0266043c02e817b10661c843a38723027211b4017805f00a240547bf907b1016073c0788137087610f4171c2e30e1d0efe0ee8579026d0b8e138873484af138c09cc06121ca04e42a3806105c6431c1df81330a8e00bc030883502b2373477b828b0f221c8c3b8861f20ba08d412b474f803a003c261914f0b5610e2210c0a7001e4b4a1dfc1390a8e018421083be8e4b0c341f4442185c610841f6806108ce02e405a80a70bf614d42dd822b02aa4bdc067806100be01747c7908d22020a2c16e8f2e8843119c05c80a70bf6107e102853485c70184171912107e202dc924924f08ce02e4030801d001e3bdc1df84390b56187c30c84a520ba19f414488b7114e22bc2499118877f442c237911c85c70fc4102c0b5014e16ec8ab41398a8e04cc030805f040a404c7fe8421201204e413a82e3059a3fc414480a7001e027403084670172229c2da85351166141c81342e380c2134c26a82e284eb029c007928e827301840878139005e3a5c0628275077e1cbc04782b700c201747aa805f1ffa02dc053832d07220e141f5884b06ca40621dfc0611d2e031402e8f5501e2017c7fe810f02721c943a5921325c63fc480c902d0c3e4bcc171d01f08de409a13ac0611d2e031402e8f5501e2017c7fe810f027200bc05b80b5014e00640d5878d03420e6c20f901903b60ba41b292e304ea1d3c14487ab1fe20efc1ef832d056e0b241719002883f006405a81a1073602dc053806107d64e6c801924b05c7017c0308ffd04720b8c062807b00a248dc3c3878b0e4a1c4439992130ef23fc420f902d0c3e407a210c1330a8e0814030810f00be3ff4145813900b601740be8844840b08140038547084204cc0ae80cd005e20d407881cf23f9001e2f48006906b018402e8f8e840b0814030911c8f0716e421c4421840a151c099815d019a02d4053806100be017400c800f035606cc0d6842121163e347638fe1039e026c0d082b707361e0c90b82cb20b6429c909823505c649623c1c019016a06841cd805d00c23e3402f908b218a20d43c8828b04ea1c8487f878327364dc48534421826606ac2a3846f084206cc0308ec9014e003c04e80b5003216b40d1483580c2006416e82e905c642fc9cd909a884306b40d58061014e003c3c68fdd09aa0272102c54702660574066802f08ce02e405a80a700c2006479d85350a7612bc77b8f450b6e16ec2d684cf03461e3441a8881040a1084761872f01223b2c3638eb3051621b2761c15d019a00bc030805d00a21c9403387911d863e443638f749d871d2c078880b04d21c42102c0b7016a018402e8ec31f0a3f7404880f1040a1cbc87d874b25c53d1605c80a708ce134c29a4f438b6a210279dc54702660574087805d00b616d479d817d10813cee0998f3b036601847644f3b8356029c00792b0800f17ac003409183660242795c07f04721c3a048c0c7012137fe00e800f0b623caa6fec6ab0ca937ee6fd8dff08d237f2799c06100be1942796c5bb04553c5616180929e1f187c1ae4f0580ba016c0e981dd1bad)) (q (ReplayFast.packedGroup 6 0x1a2c3438c22a1b7436c344868b17dd436e61086911ab51bf632c86fca1af08741fc50d198161a446a350c5979e1a4466e47ad8c1a181c3d6504f8c42413c31450bf8d0e1a2c60a50b78ca2193c859c4fb08b942a61a383d3075d429e1a383d30759428e37186e718d535666d9868f1841307e8518d590d22307a781cf030de11f9e3f787e7233d429620584aaa1471a343478bea8afb15f43f387eea13f184c370509b808a037404d507b80ca0592836c5a5075941ae1d983af05f20aba834cbcb179244cc5e350678c0e195c3104ef79dee0aba5fec68b17f941962a18d858a823612803d00709513bde3068ef6a0c7036c04d505b8c52188c21a9336a0b30ed48eb5051a4821b42827c6dd2321412e05d8228a093022c0dc504188aa161a816c5230cbe1b22810c1fb2465407e80384a6a03b011c0504419882e1062803c0bf015a401a80ac0eb06590f0e1a383c3075d403e29f8564a00f0cb478a50038c4e188c33284389ffb011c04e4ff786060b427f8c0df01393fb630386570c453f860ff8fa89e2b13ac78a4fdd89d6129a7edc3d30e093f5620884f3094d3f4e241804309153f462a18edc9f9f001c4b34fcda3724d8a7e5c1ff13dd3f2699c85ee9f8f143c2f94fc3876e3b0a7dfc00712e524e600389389f7b46cc1d14fbb85de0ad27dcc54707d13ed61da83668a4b14940604fad8aae00aa7d4d23f0de1083610680c09f4f49843664edd8c021b8c76e4f9d8c0e19527c6c18b26093e2636d85869f0b10b44734f7f86fa3dd60f4810303453dce20e86269edb03a429d4f6387921c127aac41d0ad13d3e07583349e9b48242424f4983fe2bfa7a3d1730dc13d16015834f1e8715643704f3b8a864c148d885629e5f2784796d3931c651fde3f587f69e57044c9144f1589ee1b32002c00503053c2e00d80b7056914f629e86f49e0714f42f94ef7847a189a76dc5010d993b2e8c487e29d8f10b43134ec3a65244e275cc43504ca189a759c5230cca10b42434e9783c20302744c7a322693a1e003887a92bf001c4af4e7f83fe06d273ac6e52615389e0ff85f326be06d26ffc24305ee0ad26e6c1ff1a1d0c3e16d830e80130b7c0044dcb83da4bb2386c0d10e191606372858089c3078427049c7806e3c5218cc3192241268e1799398924b1504492498781d6493214cc2e505311d060ae8740901f00b4407459383c2164a2bdc2f10af50b2e0f682ca812300d4048477d83c61df2432c0cf2739216e0f392ae9017015440545a383da168a171c63d05c5212634888489073047c4d84315807a0c5241ac1ed25d11ea602287a8901b19e48d047f585ee451a001c62d00051fc627e87ed85f603023dcc50d0bd91c6e38d91408f5708ec13e47a7868e0dea3c8c3cd0e051e2e17882828f0708ec1404779a5aa4b3a3b9c0cf00051dc636f837e8e9f0fc4263474986820eba002c151253a0612001c00300091cf62aa85dd0b0d1cbe87690f90cea428a396cbf90d1e35e22c0c5410b010ba617493b91f691c8e07580e70bf91c3e303864c831b39340c691208b47042c2d146f981b24bc234cc6e1081e19b6309802a8b9318fc3d345a58486466a2c9c1bb227915ee32082828a23040c90f450b872a1be2271c615093619f2270c1bf10ca068a263c0e7240110f615282d085c71b6c09cd1e905e209fa099c07700ea02b400b845c800f02e4053805d08ce04e4003843d08d611b47c58f991b96001c09c813308ce017421e846b1f16016c2368f9905c639dc08784c702fa3d5c0d9815d1e85131e21e805d08da17ec7cc443d80ba016c6ee443b8e5e1dcc12a4421867e0d7220fc5430ac506f62a181bc859716940d14257839e034c90741bd8fba158a09ac55f0dc1001e09c8467000e11ac2368135037a37fc88841bd826a04cc00381590272016c087805d037a05f412b85f505950ba60d981ad1d110b2e233813908d637fc88942578b7e15e49c08856837b17ec09ac133000e056409c8257026a06f42df8579270201f442b41bd827204d4233800708d604cc0ac846d04ae043c02e805b026221a40be81bd22220b2c02f909307e2433414588bc859702d4053801d001e08bc1028782837b04c4233846b0172029c29a805f040a133c1f6838b210e43f41b2891a826b119c09c80070172029c0de8535026a133c785413588ce02e405381bd0a6a12bc09c800702660564236805f00a21bd441387fd05960c6484b874f05c6449476984e1080a04d42f942cb8172029c23381bd0a761aec099800702b204e4236846b00be1b1c16592f5210e3a1c3c882dd09d218b439087b90d310b2e23380b9014e372c0dec007027211b4235806100ba271c88881bd0b1a16fc336805f2126187c78141bd8272001c236846b2222017c84989c7037a15e42bd86f1104e1ff430f905f051217b445941bd8266001c0ac813908da043c02e805b1346215c37a817d104e07d43fe85f28147174c2c6407d872a26aa003c13301e204e4087846700ba016c210807d1c0205f40e7800709b610f42708e4710ae04dc722838f0e921d3c42a872d1c7a108c01d88530122131c6e340078842016c099810f00ba01f40be88331c02017c70c82570272119c0de83651c6e001c0518e4c800f016c099810f00ba05f4700813908ce391c23480071c7a37fc42d40a3839e017c02d8e1901e2) (q (ReplayFast.packedGroup 6 0x1b32865c1eb23d5269672589a52129423e8478e450516432aa19c40b005550c62058f15094950be255860b285b102c313542ba67618249fe9429802a00a48015427817e0ab2282d21d1dfe14146e8542596e209bc6b5542381e204daa10c32705ad48768618ddd02ba3d5a861c15702b238027efd023210e38f48618f29243a3f7aa0fc32705a20fe4a0ec2f90569506e20b84a4a83301740f781071f5a054aa0bc37f06f607bc0a654158db6189aa09d37b25073d0c94154119c6642e4145907ca81f05048ef837d281b0bf413f540b89f2117aa04d03d1c9a434c7cf8807212d501e304933b0d0608f49fe537b867e1b826c2d37b1b0a35a29fbc6d127ee1b2a821d14b27ea410aa02c3490dc1500e9fa86e0a087046c1ad4e2388124fd2704c2b327fa4cea6c6ce231c123634821540186fe4ffe08386e0a7fb1a0c35082aca7f7188c36e860b0c1a0d749fcc11b00554fd61a1834500550d261a493f4a423012490850bb817a117a711d0bb1c454fde2788534a7eb0d2c01553f389de14d2720cde10af239029f8c00711454fbe17f827e86130bac184400180ae00029f6c20127d7141c2f953e986be0d7419f83988e1b43bc875907d21b2439471990f71fb20bac31681d70e194f9e4bc835d068600aa85dc28d050e384283fce3521760a2c83f41918322072a9f2c55906961b829f1c26305ad4f8608f835ea7bf43649eed0b907c2405a711d06f1b1a388a9edc04d08720cfc20753d981fe040437053d7815a02f4118420d842e08329ead1eb03954f4e082858aa79f141c9e753d185ea0cd29e6c5af0b764f329e7c42322214f3630482a50cfe1a0c27b84a508164aae1318626878b0f1495553cb8b164b042c34fd389163f4c90448d1800e23429e4c40908c14f1e28f853127054f161e483aca78714ac24553c18a822dea9dfc12f1f014eee1da8ec2a7730d74978835899e3150c2a08cf0a73b174c6f4539b87260fda0c9c3d703260eba9ccc3d526fb1aa4381537b8a8615246b1537187aa44141d653658b6a06f29afc41d09114d5e8d183faa6731b84336c6110cd9427e84f802a832f065c1d753378b7e1c1a3c7c78f0f614ca62ab936ca627043c9b1530d8d4637a436592a70d914c2e2dd8c44a607178c38052f58a5e1b3a978c11f07314bb635491a325d3435c06052d98e0a455e8ab85e6a5a713e438052578112495a958c3131eed4abe0ac8f76a5531d5c40052978c021bac34a919b84de18ca8abc703221f13f438250778d2a41da228c5e308a21632292c4f7083212b228ac5150a4943f6014855ea09f114435c4f5587aa1c0c17d931a9def043c2b547e78a9217043f392389a9b4b54232498384de41c24c0c2fb055d25fe20e934c91df108c888910f096a3b1246bc02921f920fe17f839c837b16bc2dd81bc8e6f1b9498945858a860d74313810f1ea907e605e8534837b307c2dc83411dee07041ae825f03f206f45f341f987924c6c88282ae837b16e48d98d4d11ae0d0460f85b91dee07041ae8195030e466c82781bd0d22431486d8981130625fc5b3914b060e16141fe8c450dce4c2c3d987ef24660f8c8d8930503f2080c1dc85c30e6e12520dec543183e2fac610883f0cca1bd40de8bda907f0d048cd923711de20fa0dec81f084606f2827d04f11de1a444c048d78b7246cc1a08c1f0b723bdc0c386891a9a1a2c2a188d71616413c86d91570b0a195c5cd86f517d21b9c137881f104a18043d78805251f4c143378632a42710fc89051578682466c91b88d7107f455c310841d107d461e1839130a09f198c1a08ef7032a466c82792129def3bdc3329186a507155c8a552598bce1c1a927c693249b0ed4381524b8cce1bda924c6590ded49162ab844d083548f61c89224a09f0d048cd923722ae413c9a6923d0c45490e27a84a8a47b065491e52418aae1b8291fc3b50e9148de092826706b9484e0e0934106ba1b84305914aa1db143487651c58846141c8e2841e9a4314342838d20a41f15242e0919ea40f24ac31051138792444a77bc3b3075e0be477b51fd884646528eac60723a9413e3329187209e0d341a7892aa3f71a9c28e86c8a3af0bfc13e470b8e161eec212506d8c0e18922c2d0a920da429c0c98585183d475622a864ca39716fc38251c98b7e1c028e1c423083d46f62839198a36746cc348868917f146ce69f868b17c146c62a185969e77124c79d4ef79dee0abc8d4c015005210e22c2c3d3068e3f6c38186a7101a179c2c286e0a34f33342118cd8a30f469c8c88622a1a3181c3704d4da1a21a243458be497cf3534344868b17cd35366a686911825455e306860b22ad20fe41f86f48e5b1cb4343868b17f5313637386e31899377e8c385868acf377c2b351a78dba183483551a5860e0f8a428c00710a14686894903d0bd644b287ec0250abe43f28cdc085004241aa8cbc4a9231313d427b8700a2470ebc1d88087224545a604280870761455e891802b032a41aa8a3c0ad0bcd449e2e08d90a2470d341a7802aa2270ec40439112a23f02fc0568330a2330f241fb511785de0aba889c3c9234a0ec4882c2fb0e0541b61a383d320da0e0a880c3ad101a1b8287fc40b094d43f61a6860d0dc143ee2e092972265307e60f86890d161a1c5f650ed8a0e2f72605cc0b1b361a2c6064c0b8d0e1a3c6054d599ab2) (ReplayFast.packedGroup 6 0x152e078854b0afd26be003896092f7062c91c40f781ee03c42b24967922e1434480494986760d9a486c41d11d3140424248b3885e4d32444c06100ba15542ee858e907b05640ab8e0284db22cc486826d1382001c8d589668c630cec1db836684db001c4b3890d0cca001c4b3890d04da18c41938fcf24b61a744bd8689137918c6136890d000e259c4df80b9014e018402f805b003a003c4748eb312f6027c9098e8f1d4e023444485af135e12948488493137a172e34e933a84db26fc4dd86e30de220a43db8825100a2524486883d00c2017c02e805b00a24e24349869d137a180431986311d1e09b419f8383076a1bfc1f183e506220a2c0fa8e511e0a390427385caa71324344df89bb0dc61bc441487b712921b2c181924d8e0647261da83e29f9f0c9c36549bf921a001c4b3892d8cbe3a4a486c90d125a196c7e7492d931624364df890d017202dc35c800712ce1a3c34688e912f610b430492aa921b47249c493df13761b8c378881d0f321e444868e8f249a0d9c19d892d07921c0a9efc00712ce017c030865b0ca54e2602f80611f3a4e228e4c9c1239204c29c4c9bf129226ec05380b7066a0c4c02f907106260184863862d21a94cae20e8484a4270e1413b4fe5885e239a62cc38706b51da60ab8768938f03244e3477d81f61df2613c02927111e5e02a87968fbf07343ef48ef83de3f923b4c1cf28451d9e020823e8b2f0c9418f80c08373484c0dc4517809a464c09541b98a2e23bc3b38915122617f42d485b10b6a16cc2df85d30bb2175c62f8c4f1546311462c80c10a92044c2b287db0fc61fac3b485970b2a061c0c58c27265630b40fd9035096a06e2995c3c907f20c94889521391de1d9c05d90a30b9e317c99586ff05ea16d4a498c2707f2484c616532ba146173c62f80bf015623bc48a89130e0651fc1ea8c2d184e484e2d885b5189e2a8c8e1c1fb2371428e38083010e09145e28b85b31889145ea4589150a2e470c41792c3076a174c47789130a6237a4360947f185a1bdc63990a303f616d455151c38a2e3164a45852b1872470c36086a318d6118c90951c38bea1c0235bc6b70e0523bea42932b18e623bc29585271872311437a881f0fba16a42d88c5f2386313a995d32b11de288c3b3891512264f7ca4b94831872146ca4a83f6a92f4b0c41783d1079e13c406080eb07f5520e51186fb18b2119c3b393df11de2454489949718d610fc28b949508c60fcc89086c70cd5145e28f8517290631c2a4bd497292a175ca3e54978e061c141f986b70bb24992a4ac3d128fe039400253df94461bec63988ef0ece244c61694850a3e14c429590f50d821b1c41793df27ba1bd43808829165217643db91a5000a4ddc5d29163062a0b3a8b5cde90d461e7c32b92a70d9523be511949b0b62313ca4b882f18b216a462f8549292a30e4a4c87db0fd616cc62285b515461d9c2fe85bf0bb2175c2cb80050952062c37c94a3184e23bc0bf917d22d652960268438a92b525c4178c590b52317c2a485b5154616c46278767122a244c2fe85bf0bb2175c002806d0182528c0bf810f023215940d187db0fd652542cb54a382d252860a9949d868a0d6aa4dca23292e20bc62c85a918be15242d98c450b62313c1ca8c730dca1bc4346881f18e2526c36486651871525ea4b935318e5525ea4b92c318b21d9c2fe85a90b6216d42d985bf18be313c5518c450a9252743ee87af083e15942cb8595035a527e2589034a93b1b9499a549b8fba52662d9856308463112a4bc7670dfe17f2a4ac18b184e0f543a454938e060bec9b883b10212068a995c3951445428e851932aa923089ca3f548fa4662ca2997c6a7265d523637993628ecf16cc62285f729121d9c966948aa91317dc38247678bf617dc2d98c45291230b4a468915122607940608223144616c42da8c4f1546044c1da85a918be150c0fa8766a91b523417983010d9a522aa46c7070d52522e3468c70a91317dc48a8913044e521ea3f8704a90b521463851b98a86044c2b291b923b552162d994838d1a3112a40d47f0e061c141fb83f5272b0bd49ca547f87a20f3c060547d89e21c02a3dc1ff0bdd51e6a3c8db30d1a356aa3cc6870d123572a3bcf211c6605647c0547585ae0b5418f82b4a8e7010c03a5471809201340e5546f8cfe1fd432a546da88e0cc218cc3191c9951ae0a38ea8a8d30d247a1413b82760dfa06cc0d9013d519e305842b0c4100260648008a8cb18a4311860b0871518e007801d087150ae304898528555186275853484bb183412e8622a8531834a14545f80560654891545d8aae106aa2dd0611c9a0a2484b545985aa0b5c19082b4a087099c821536d8476477a76cc33f26d9376e35094470d99373e76c8df91bb6373aa2bc2b907c55156348868b192d514e34d867ea8a31a443458cdca84f08f4a13542ba80e50aaa19d0a121720aec7604eaf8c4e0134757542d811250ca826c1f3075d3abea1690029d3f3a7c84e8eb5057e414a74fce9f05720b0c7574e9f9d3e0aec826544f814a02c4196544d814e02dc196544b894e182c4c254498aaa1b82a1fc0bf287d511e17782f50cfd511617782aca8870d5c87a41f9815207e2a20c1e902994f561a293d4a40b02ec902543f815a0cb2a1ec23d056550ee1a0835aa8730fb43a4543783d2040c0a554358a6a))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c15c806a9ebf196c6db447588ea172279bc0c1265e4b3427786cc9e4f3c9c71e846d22213c9e234846b1c8d208e1ac91d3009604aa063c0c7104539be14690609cd7033490d4e659cca0afc15c8e6e9ccb39ac15d8f5e829305242c44e5f9cbe3c9a731ce631e6e12e47324e63897e12c473142e580fe0b92965c5d725991d360ea874d0eba1dbc09b92cb031d3c6e0f181e1021906760ce87489e130ecc0f583ac9d6f084c2fe4ea78bf620b26e4ceb71d4e37225a4c1ed0b3a06924fcc9f9169208040fe8a7296932d240fd8a7893f328144fc81ff13ad374e78d8dd305163c22a79c109034153c6a2386a10d953ee61008fb90bdd010e0218072a9df038c03b528b8992166ca6244739efa11ca8d7c1ff23b53df630386a31efa1932239c6070d4611cc3264ead8a1a17ca740c5430226159273ed139235e44d2498c2970112020c0438085011a3ab473e8493031624c2174c2e91d0147e61c283cd06f940462d5801f002216bc09548498b76263c9da88489f47148c3644473814a419c3648473099e4a4a172c2e50f2d3df605980230d4620bc364852b08b91a1604480870d093bbe36e864c9dbf0a5c38f4e8da022056c7be425184a23b7a745ce8b1f4606c47774e07810602140e580af014a0e548fc4dbfa78608ba6dec1b11d19271e70288c88f1b1e344e34dbb9b7a381c6dd82b91b7d381e15d82bf1c0d387605880af05820f720e8c7cb03a138160438085251536f66de8e050586387283ac60f20e953b62aa85a6a727181c9c9443d854a10f4a75c2d529d3037404e54e78bba1c029c3c0e1270d539678e82c0a5d31e5418e522d8b2e4ba23e0d22d23b91eee3e087baa9c7134497f54e18bc64b32006c6050019537e77686c8a9bb14bc368519b8dd6466aa6dd4a90f161b2aa6cc1e71ec50eae1d588352201535e30794d58d5619fa82cc2d120b24c6a7fbc3b7226a0f8c14a8ff6a9a707cc2f35469a7a64f2aa29c36f0e054e562d392eb0b1d091617e91f104fa09141ac5393848619529adc2fd073947a620b85a1095945ae9ec802aa21f0f241fa50558dc219548f49054a0eb1aac326505585fa0dd413e4a63808a02824f5c2fd06de0e7242ec85d04da181c7ac8a6113d6298c7c28621085210d43478687142e297c12e8dd70d56424497c802b0c9a090c24c946908b9413691591ef208f0d0c1ac4a63a08e292252cc2631d5527ae136885d1eb229844f5868d149127ae4f586df0cb2298c136885d1eb2298430386f5103e1f742d68a590b6e293c2c282630d1e285a4f5c65914c62814136885d1eb22984303865b0dea20943c0881f0fba1b848238a49209a28f42db8a4f0b5a16ec52c89eb083e150c20e85650c4e043c1278293068a0d441a09393034e134c9d7504d8616285c2db85ad149e29642a18563083a4aaa823c26d10ba3d643468a609f5f51a40154f598d46195c8b586c89de31924a354eed89fa4e52775c6ab0e013b862f287049c3713f427a92f89c1b07b48264dd78d56193a4a4c26f12911e4e3c98e1b1c191e4e3c9828b051241523c9d047051a41d20ecc1d5039a07647ac431783aa07346eb4253819e0b6c11b803105720a3418b879304a5387e37285c123311efe2d48e1e81b3100424a87bf084900f601e80d8933f011c9ad43b18a92267a165c2a507620eb436e810905961a0a105c60f28a5031e77080c704153b860d9820a9cf706cc0d68e7a8e7f08ec1bc9372800713a400141d183a2035439f4e95a21e1ae2748c2fb05693a16375826f0c61398627684628e3f44d41db871e9caf395c0d881ad1d29395e74281b31f5d271e4e38e608ed71dac72b4e819cce3bb40d78efe938f3bec0d78eea8ed73b840d78ef084173a440d68e80818f06c47d54091818e06cc048876b041510ee01b82c30876271a399c7750e653a9e1458ea6a9a30d5c1fd54bf806252faa67c28b1ed15336719815b1f013a3e7478e0aa9973ddc0ad8e24a99347a413f54c784920ab2a62c4f50d2d530e124919ca9831bfc32a54bf851a019a61bc6e70dca30daa5ec0a9017a14daa5dc10702a543fe27590fea9730cec1d04aef83e205424f6caef13da080456054b781c2078c11854b58c0e1964311424384860bdc13e54418f56010405592088207040ca20407182a2053c054801300e152ce279841108c952c619f838500960d6aa57c2e32752189aa4ac05500ae0daa006c36b292a015400654ad82d652ae07d814ea9530bfc14154a783de0542a4bc2250ba6525c2fe54a38282060a9b6c5c10bdd48969fa802b02320d6a8b3c38722cd2d6e1c3833f26da2d6a8b3c33f244a45dca0783cd237e012c1be916707ed526e295848ca933048c2ba549586ce0dac0ed8136a90b1c042ee948389ea1292a11c6df0b113c5678a869f0cf9503e1c291d2a2ef0e149644ddfa2ee377a5adc387281d1a565ad8b5d0d2a2d7a891c05d2246040c015477385ba1dca9efc6870d122da29c4c2a9053a06f298fc1e103414bf68f48280a397021c04182cf11314036a1d919c85630ac4156824b0cf9402604892fd10153d4680690090af23d42848c6090cfd09de1c582769ec31a743654f058d3a19fa3e6c7dd0f993a3e0ad8f609ca341f41b290d89c830ed48e549c180c201747ab8579205126fe307931e937b465448685f29377018402e858d120d) (ReplayFast.packedGroup 6 0xedc72c41498baa0522ac5c27f275a0bc4167426584ca1882aa7c6891931553636e86db028e0432aa2d40b1d51099699882650c51481e12e92069cb3062c2a18e592971550e030848b1271546e8aa941b0b1553dea8d82fd0ee100260d8800890f3031443c51e981ca47a2a71c335059d3f2e1db94b8907b20f47ad4af19a7e1a1c6a04a5f9f9633fc57881fb14bd52de5308a3103fe27c26e6cdab1b9a2c02566c9e1156e080456654938d3a539aa00c6df29f54dfe2f1937e8afb041493541098212069a1d8c5490afa0ec287dc50d21f54c36074958a9efb03ecaa6444989ce1122239c65708e5381e1c98e069d27195c7be4e6b839e39aa0ebce930f3d00260eb8008a54314b4a8e528389b64a821bcc3792a9d375e3078dd683d30c9c168416d82da52da0e1c1c32a8506ee0dd9544835307a40d440df81be538a613c023184d442e19f9282a20b0f54a49476780b61d9a477c34b2801144628888ee9d273a4c986430f879e4412184c4e9061d015e02b83088f5b182c3d647ed8cfa1a0c27d87eca1c7036c97f423f809608fa40dce191c16371c40d8e249e4f07b407e81c129ed3a367938e8d22151ef63de90e2ab3f1b74a9f559d9c66458c877559b85fa0a0a7e5cfcb03fa08045614fcb9f9628baaccc53d23c125fe29f86db12fe158a2c8c1ff0b21549e1db88768e17044c77f46058c0a1c2a827c12f2a4d410638290410b0e0f3c82755978dd62522acac32b29b9564e1da8948a9bb1994a6e55918b7e3f2293dc5df2599152e2a086e50de23f2440f881d104e1f743f287fd26c646542bf854b0bda00ec0e78157022e03543a1927aa51b1234946848aab1f09e41264877867621da7bfd0a9068e0f4c7bf533f8c0e4cfa77bc41d1ded563608991e2ab1713c492e5589822655b2a89c41d20cd3a36a89911c9c573a347155587870e489409091d2ab0b178438055838182177c95d55818d564be2a6fc26327d13d76216934c9cdb537c368478580fe1e12732cf5d1cca39b2abfc0e7046155f62c580fb279555ee137812f06d55326155824c9ecb198c3114e1186fa0dfc17e94c88b271bdc331957d0b2655ea5ebcffb1eca056c7084593a5622f745eb8b0902aa26cc1ef832f0df60d4c189957f175a3894829828920e2090c98d83b3248e27aca6585550b26402aabfc31317320edc1f187b30f3a3a149248bd897af110c5eb957ca5630e249644bd782aa2f045eb8bdd23a22e64a55812f16120cbc958557da6a6284aabdc44317811d860c581fb076e476c3b094b8aaf31b7c2a88553229654142b8835ca44f489c2b253ab879a4eaaabbce3b0e09504e19f9412aaeb2d6c9645573823e0612ab8c33b102555be5ad9176aadb150437291e2aad751fc770932eaad31904a5455678bae559635a8700aac710b43144e3b87ee0fd477687029c4701847114e399c7612d471c4f87918e3e1a7aec08b1cca3d741618f6aaac34b5422e555f802a0094095555d85fa4ab2825c0ab2095556e092811b0cd912b62d684ad09ad1e4634e8790aab30e441ac55578cca188aaaac0e323164e3c73883912875554e9438704aaa345542228484aa9f07bc17e83dcaa9b52b40b592471dc2052a222c4eb0949014e02984db0889552e05280af045d3eb60808facaa9313b42c6509f867e3b6484f52aba6624aaaaa3c26327cd409607e81a29d373a6c25c9024aa8b03f40f081a2aa87036caa0c045013954fe96a8460aa7b098ca87d50f1ff34d541ae4fef8aba156c8a54feb845a405a398c68305aa13dc3984df780520ab415982fb09c537ce24e92b49be337c46f98df705123fe26f9c28d050e37ca6f8cfef1be20a2c7f5553b8752168aa9cc04100e954de9988624aa6b0a9416a553384ce4d2aa8fc1252a3d54c634e8702aa5f0edc0fd8ec2a46b1bc41899234a53f0c9c36846a18d424a7aa46c6ed291954b69fa835c9233246431254b1a96245daa95c10f089554a60fd86d2aa4f1bd40af8755104d54961c392c8aa47184422c864ca3bf0cfc1c391deaa43115445f53ab867e45dc1c2940f07ea0fdc1bd804b2755547e130934aaa3b088c2fe551b8dbe0df2a8cd3ef0cfd545e05d827eaa2b0c9c1fa55139e4e11bc71f5511a99a405aa87c42b086e15cc9f3550d868a046c9a7550b885e15d436d934caa1311f48c586d0a9fb127434154af84c204a41ae539781be026a95fc6dd06f503fe1ac835f01fe01140e492bea4bb0c049cb42e381ba020c36182f524ba0b8c1e883348af70bc48f7940f06590b8e17880dd00be020c171857b0c821b0c39494fd135a02f42f08e950d061cc4a5753a789964e9aa83c0ab04f953de2ce81a2a7a30bbca7b4e7185de39c23bac6572751014e23680528e531b0c9e84255851208d4018805304aa1dd4394528589b611a494255058c12189a23ac40908e9540e29b85b30a7548860759220aa030ebc15a54ff8c8e1b8233cc6790dc153f617a932f01820cd427e89ac8e73137c1768738a4430bd491052a188d24a82a7dc249056953e6307867b0c9d52fe06794be889315e422454f785920cc2232c4fb08c949ae0f78152888f039c9354405880a111a272d2d508bd0c262728308a7ff04149ff54f580b6038c060536f881e4dba90dc1f1029947a6240807680a70344029511189ea47a209fc13f06f943fe26190fe80d7)) (q (ReplayFast.packedGroup 6 0x18c17080550082016418a823b2a0e54e48ae807301564e9402d80a5010218f430f81d902aa0d8406181cf07fe3cd47918f1709be12fc01c8717056e0aec16f8f1087ff073c03d80f120121e5c26f873885db018c020805900e6039488e40638082016411d95072a720e1c020805900e602ac9d2805b2a72029411d950701020c54072861f05da3afc020805900e602ac9d2805b2a72029411d95070102568c06180e506c218f40ec861f05c20bb4031815500f60ffc77e903901e213a43cb81d503ba1d447d98375206d0ffe03d80592a72055411d80412a0e0d8403980e501860ffc274912a87ff073c3cb80f11e3d018e03181772b390bb602080592a7208eca83831505da26c40bb8ec085db08ec02c80412a0e54e4ad18073018602ac9d2862b03b20b8403d82e705d90dd682a953b214e168a176c4db02aa0d8481181cf0f2e03c4794817721c10b9e25f803908d20ffc94287bb08490b8623e804100b208eca839539136205dc7c041d98082016403980ab274a016ca9c80a50476541c040863d03b20b843bd82df80b6010411d80592a0e01cc052833f07c254e441c80a90fea0b7c370913d075d0b8602d80410476016403980ab274a54e40529507010218f40ec915d025a156c17382df80820164a9c823b2a0e0e1c19f900d0b4a168499d41d983b20164a9c80410476541c4d8817721ed076617082df00b6010402c807301564e94a9c80a50476541c04082b70c7a0d848ae95a3062a0bb41ba81d90b420f4c20242ed85c20bb486042df80b2457416f82ed05c21eac39f90c08f5701648ae8f7685bf01648ae82df1ef6570485e42df85be3e8439f91088ef71dec3d595c121ed0b9e3e282e705c242723e2d0d505b642c23d5c05922ba1dec7b882db1ef511f602080590476541c23e95388ef701648ae82ed05ce0b847b5873f21311d460e781db2035168604486e1082e45aa27ac5a109ea506a39cd10d097e3b32202c67d080913662c58ea90dbe1362387ce9b20651af618383131845035606580d51d3113669208fae83b33ad480592fb1e31016611d804100b6076426c805902d2570435e835b2876041419f827d050a489405d82ff2a46054a35ec1690d7901660ec823b00b21e0ca06855a8d7b26c43c1405980b2239a33dd40d0c9b4fbc38144d989b208ec32d940d0f0607642adc33f0ef5136632d878303b211f60b489b088ef1524672444981120b94ac344059bfe0b4a1f0c6e1069315742ad802a863731d468783b719910b9620b8ed883b30c6c020920901564e94072805905ca07649068702863707649068041241202ac9d286410e050b664638f8705b239ca0ecc041241202ac9d280e500b2076432082e58c96120a0ecc1d90082482405594f327490b6625f8f9283b35104020920901564e94052823b00b61924227834922d60d6a02cc47f00b1074609681cf03b207747db408184761934308958680ff2e4c58d830d169d016623e807f00b23e6c23e95c121e1016603f944300b20bfc3d591d32b823e7a02cd443008208ec17283e108ce11dca21807f06361e0c02c84771dde0d6a02cc7830c5608ec13e82d923e2136c02c92672b823d6c7cb8f830102074420243e184760f8426c824304fa02fc205844889b3510c11d804105cb1c3c1724449885a424425343e18816010402d823b285a022417f87ab069210b4adb431b9f225704873407f80fe40f493390f485cb0c6c13f407fa88611dc233804100b6571403f836105ca4eb438786471e7e202c3a887cb224218ac04386bd0892102c33d9405222244b2172c3e1274a119c23b95c500fe1c3c315836103ea04b4a2180410476016c216833f09b24824052936f01de56dc172920d23a50b9606a81cf1e7e055c40587c705c913661c3817e85cb1af485591032236136417246bd89b6570a1f0c46708ee571403f944300820c6e05589b1241101fe06a81cf00aa08ec12191ef04fa47c43c180ab05b20bfc31590d3224242bc883912f09b601fc1f086bd0e720c6c3e282b70576570c9d38ed2ab8b11f489455c3880a4492387c70f08ee239aae0c17106e651027a7cf4f017e38eaadfc57122e556f626a92feab7702f42524de38a621b326eac43f0f190c5e18b8de3039e3752adcc617054619faadbc4f727de1a5c2ae94fea9e7196c38752df833e4a0e2ae810c8f874a0c3e192de8fe3021c3f843a783d60e9ca79477388da1dca001c0c5000556d605480bd0a7556ce1fa83fb04424972aa2d54522e1541ea838072a2d7016c01f916a81e700d406482bb01e556c60f781e307ee481291dc1ef029503ce07981b124753bb63818eed0e09316e0f283ef05e6316c1ee41a98352072a865c1cb0b5e432a084c5ad021106a62d781a8ab5f1b841ad810126dd38ee075853a935b26b41e683851c750996332826504ba24aa126c2a304991d662a485c10eb156b698e95ab885a19aaad4c66b2571569e0fe91b8ab4b062c7e552bd876e4af474254478fae3a12856cfcb215a3a123d0c3b70f423f2a8edd4471e9d3a0e204937f08bd1d960fe91db1d061d923fbd1b10fee51eaad1c0e10e7537d632d8eaa8ed337d46bc4257876a1b4a0e9c3b7067644e4761894b103e20a40ab81d301e21da43d187b70e9644d4a5c83e30eda01fc16d81ad072e034c12b85c3040d56860f295528bab) (q (ReplayFast.packedGroup 6 0x17402d89bb0b7e05f4098810f1236048c482933328f6047c439425784da07d412b89bb0b7e04c448d853d0bdd095e00081f504da095c273c3951235095e030805b2282207c41387dd0ffa4db448485ab137a24120e9c1d3120d0776030805d0b1500063e3800103ba21542d887c70002077442a838f03ba1f1c00088550b721bec3e381dd10d209b442b9141104e1ff4372857f108207fc273947a83bb016c02e8183080a07740918001198224143d581f5277615fa0eec0010df61f2c4ce40018f8e095c37d857f00c2017402d800110d2077440384050306043c0fa85690a8615044db89ab0b9a16322b4c3e500c2016c3d887dd0ad21074242852b13a61a3c6c488f6900f1bec00087c710d2017402d8807023e0602403c6fb00021f1c43482330e7d077605a805f00ba0ed41c0891b076e24d4a1d8749021e047c0c39025112622244d581dd04da3f3473f41dd816a00643df40018f8e15fc05a805f00ba0064000826d03ba201c1da838110960edc43f884c900f09b42b080b500be017402d8019001e1e5c42b9141265a207c41487a30fba1edc41d812b108250ec42681a107c64d8c0d68deb1f963f044038f4a907716d413641dd800209b4202810f198255b4202811f00b601740c1857f016a018400c81dd076a20ec2c689bb076e24a443fc7bf0e9120ee1da857f016e029c4978907076e24a46e5874883bb15fc0fa83e50f6620843788ec30c8e074e2e989ba800333042f4857f11d2074c00081dd0c8e241c47d86f110521edc273811f287624a4419c3b707c9139e3e3857f00c2017c02e805b04663d4c8098ffb1bf220ec7d441dd80c201742c684050b7e043c43f400183a623a42f4857f0f8e02d4053806100be017402d88330462212c7a990131ff637e4373913906ca3f2441484e703ba1edc00083e683a723a42bf87c703ea07fc486873f1082212c3739139103e1f7449c810f287621340e988ca92731f1c481888910b1243602e805b10ae220c08f817a91d31f1c05b80b500ba016c8a08541103e1f742b2810f11d207d40bd884b28763e041ee877a91d3450440f87dd232a107441387fd04ae018402d88e90be523ee3238fc891974664378881f0fba222442c841f097a16ec42940cd819a033c7d4484f9ca23e023e3c84f0f8d231e44489b691430edc715484f82aa02d43e2c0a72401095e12b87c4907f0d9476147c780ba016ca8847c580ba016c3e2473f80ba016c0c142578df63efc2bf80b5014e1cfc11882290b7207d4003895f04ae213c47f425780be017412b83808e7f02d4053883f0f8e017402f883f07020ed40fa857f0df63efc003873f265a258241fc7cb12be07d437d8fbf000e15fc47f883f109f001c89c8ec3103e0ed41db87dd12424b0ca1d931312c120fe05a80a7045e202e08f84048f97048c20247c7907208ba3e2c1832a2221423ddc88912c51ee602e805b02f6373c42847ab80ba3e043bdd0d900be0d9483e4751915a4d8c455473f80ba017c3b880610ba64d1a2bfc73f12aa228405b80a7066a15fc02f805b1b1a098c34788ca8e7f1cfc4a6892d12711cfe39f88fb0afe330239fc9390afe017c450866511d515fe49c857f12aa1cfc8d589568e7f24e42bf89550cca24e42bf8955125a253439f826d23ba209c3fe881f0fba018402e805b2a861224280841d085e24fc8ca897f0bda250c2df85888e7f24e42bf895500b614ac33295428aff22842bf80b70d76029c19a873f00be016c4d2457f8ea224e439f877b12ae1eac4a186e50de2207c3ee881d0fca173c4a2857f0b6224fa2bfc5490dca018402e805b23c646542bf810f083a12142fc817d2186213a3a8c77b0f561cfc136895712861b9437888270ffa1ee449d881f0fba017402d85b7127e1d442a091e32a563f223d5c77b12ae1cfc49c806100b622244a293810ba609b41c7893f0dea207c41387dd0ffa107c48685ec8ef71cfc098877b12861e5e2e993808ef724e48f2894d00be01741c4839511f6479c427476780c2017c3078dfc8ea3250c05a85e9014e08c4427805d00b624fc90e93628e7f16fc39f938112851cfe3a8873f04d91d4634685c1127616b44a246038c06181239fc5b30d1a24ea39cc28d1c31191e37286e7120d168e35a86548b43457462d817a8ab72e44274c68916d5137e36e86df0ca220fc777440580b6101223ec67d0d060beca63442585f250021ffd1bf0dbe048c2ba81232692013c1c891c123a623248df83450dbe0ffc215802b0ece101602e818087ff0d0c8df4375900a466a176ce830b150b86306823b0c450b7e1ed8ee084a34e6438186c90d961c041eb926483b355aca3f870283ab0edc4a4871d23b9030e0f9870080f701ec1284081810a3a5a03dce8b036606b473c40638cfa51d202cc1cb037a47aa01cc0410476016403995072a7200e4052805b067e4b54ac340398476010402c950700e602ac9d280390c82191c23e804100e6016c052833f07c254e42ad86ff0dc244dc1c390750a4a56bc02080732a7220e407295a3062a135c2fe85bc80ab33ec68085c119e900e602c953900c600e40bb90e48073018c02c83151d920bb403182e103b2010402c807301564e9402d9539014a08eca8380810c7a05541b080c32b4601ec01c8efb205e03c426f879703aa076c0ee8fb120320dd4815403985da) (ReplayFast.packedGroup 6 0x492c434438d80d2215c2bf800110a204c402f805d00b61bbc8a0839910520cfc3db8383076a0f8c8d283030626211c43382630cca1e4a186c06910a20c343d588672496537c3478846861b15fc0988069000221443d58867062602dc053833500be017402d924b10d20e641a983570f260e0c32d83b510be1f041f1428d813e072a10dc89110e504c600381310436095e45a865b1145086e4c588b5026304c4003821b1146199c45e421b82621bdc45e4131800e228c03488450262371437188b90de220a43db821b112e098c34388b72a0a10b4119c68d114d086e2bf805d00b60c34a65872482631b8c99a80070fba04c4451806100b61994244413180d221149f88665085e22ac20e8561026208142d99462840b018402d93c2826301a405a80a700ba016c118921d0ad503361db94572269028e2df938080fb017c02d828d050e3862034c001070e0004003806900fa0e544b9407d800e01a447f857f0dce01f4051944d019a1b0c378881f10521e8c3ee87b704c63fdc490934b021e047c0918e8712be20fc9b1826d105e2582066c0690146513400388a300be016c131945a8147001c034807d11fe028c00388a30afe234437380b700361bc441487b7234a0ed41db8921263654c415740a3800e01a447f86e70afe029c00786f1103e20a43d187b704c60b5c7fb89212696047c743809d107e222a03ec069000e25bc37780b7014e017c02d88a3066a01f43c9866b0d0e1d9c4b5407d84c61a3c4684069800201a403e835704c60334051899b0d1e2372066c06100b63acca8589750d222372051c4e70b7216c4119407d819a028c03e806909ce266c3468974819b02dc05180a7066a01f4034857f0172017c2168f852a0a1ae4273899b11560e344ca8997062641da03ec07d016a029c11785b1014601a4098857f133600040fa88ab06260fa43d9882122720e544ce40a38afe01f403480a3110204c42b4899d0dce017c02d88ab0f5609b411981ff1be20c0c7d440a380fa02d4053805d00b6048c0be85b1045d01f6034800100fa0e542dc899c80fb01f403481310afe047c9a585b9124e44e41db871880fb01f4034857f0b7222ac18388dc80fb0c0c05b80b500fa0b4408f934b1e160f74a98407d80d215fc2dc88ab0626266a034c13100d201f405180cd0436047c9a586e70de220a43db881f0f4615fc12b8f3d040a227a12bc8290f6e207c3d1857f06260c1c4998ff711e5086e0668069023e0d7436e9556840b3fdc44b40cd80d216d4098806901460334373826d0de2209c3fe811f00ba016c0be81f5040903362bf807d019a22e4183826311e503362bf830d0626098c44b40a380fa028c000857f072a201c4e940a38ad201f4181857f117a0c1c47b866500be016c131879280fb01f42b480690262017402d811f043605f406688bd03560554003805f00b6028ca2682b7125a27240e3826f1d4a203c70c421b80fa15a40988069019a22f408f806100ba016c4d5858d0b6a05f405c806100ba24b444489c923021b7c1ae824f04361ecc3bf9130843707d42bf83e7076a0edc49a81bf0e91033637380cd03ea086c13686f1104e1ff4102c5f30a021732066c11f00ba016c0be407d80fa01a409880b7014e0cd4051c11f0afe018402f805d00b605f40fa821b04da431c8388f770af20d942f7854707cd01f6030805d014601f47548569019a272432d8f32819b028c2b488cb026101f603e8000814704c403480a3135204c4373857f0de220a43db868f0d0e238c1f189a7076e4f3449440a38dce018402e805b0b1a095c2df805d00b609b47e4811f089501a63e38131227220a43db8069040a37142bf805f00ba41c47bb836507c501a63e38205026215fc02e805b107620fc136806903ea05f4087948d014501a609887c70afe081441d883f00d209b2051c06100ba033405188ac819b018402e80a31e1901a62bf80010dce0554003806100be017402d8ec3076e0eec447817510fe3c1c8468e191ed2045408880cd00d21c843a383bf026e42540e985f9265521fe1da80b500ba016c00c83651bba0a2c43f889e911f017c02e8fff06ca3d5a41fc57f00be01742f481ff04663ffc41f8f56907721b4189888e8f8f081409880010f8e0e5441d88cb816e029c02f88bd066a260a41dc9d30afe201e18988bc8f8f00043e3839513911f1e32d898a840b15a43e38807026220ec3e3806100ba016c89c881f0fba23a432f897d0a46121420e88cb040a05f2474c06100b623a477b848891d302d4053806100ba016c6df817c9197043c38d488b8b6609b241dc7ab046609b4098800100ba016c3e3817d021e0d5c1ca888b1fda20ec4e4488b80c2016c449888b0e36197c9af483b8afe44e441387fd03fe1a24a3d8ec30b7e0ed449692731389201e49689c88fc3390476147c7826200041ca806100be017402d85cd0a5609b4119817d021e1994244841d0e363a8445e826f1ffd1c6e48f856a8b9b018402d85cc83a71c6c8ca41318262074c483856912361eac48b86e50de21f1c290868d12011f1e40f87dd00c2016c242841d232a16c448247ab80c2016c29585cd8cca122a2b4c3950001074e098857703a5095e10d91d88263095c02e805b02fa043c098890509cf016c02e812302f904c6098800126c61f84413914109cd04c612b857f04da)))) (q (q (ReplayFast.packedGroup 6 0x273a034c56906ce087c136806100ba016c034885710960e3c44486e710aa216489c881f0fba107c20e80d90b76214c346886712fe19942c784870b7e14048cc40d9871e2154444885904da1f744818467083e00ec3d787a30a86212c37388410b7a09c4257884d0676062cab891b107464c142e1867301b101a61b3821f04da000405c80b5014e017402d8019001e0e3403485b70b720e3c04e822b034626842f388831ec607f4494876503161f4c0ac8f4080d3087c136838d0ad2000405c805f00ba016c00e83bd0b76129403489070c8e26844bb8991227248a440f8827021e48743ee87fd28ee07d420f83f10be612c48474069817200741de85bb094a087c13685690b9a2414484853d02ae16fc2638001041220247b185bb120201a41fd8359271e1a0c344891280d3000405b805f00b6006c7b182090e0a0fac31b835703920b5c6f888c3055a01a231bc01904eb432c9a7827482af17b42f78967125a244437192290cca055a2e6c05d00b644e441387fd098e01f4a8844c7800207d40e285ef0b7e082438283ed06b50ef610f8367016a029c02e805b0032003c115812b0a090e362b48367043e02d405388890b5e241c1c6822b00f90e3605a80a700ba016c2d7822b2a210d9e2b4800107221014087805b00ba060c0fa87cb043e09b41c6899d06ce26ac9b187dd0ff24db42f989b70a0216b42e6898d1d5a274a1b3c00107221f2c1c6899d12361014087805b00ba060c0fa821f04da01842c685bf0bde1fe43ee85650a7e49a44e4826f06cd0e360008391080a043c02d805d030607d43e5821f04da01841c6858d0b7e17bc3fd882122724ccc482438d8c8e07d4000806100be017402d941121ca41f47c083ef21b23f241b28579120d0e2e36085388413018402e820883bb000402f805d07161dc40ee436780be41f2138c0b5003222240d18721000101f6139807c84d70cec13583bd06cd087e3d58001043e0e14660821f843e09c42da887284e3087c000838d098e09c448d83911096098c6fa85a90b62244448489050b9f1b8c795427184e2131e26382630719131e2bf81ab0032003c3bf835e871b0e3410f800122ee131a1c6c0b7014e0cc410f8001071a0e14263c9170d1e230a1c6c00100c2017c02d907f07f6187c1b0c5fb090909c61c28000843f00041388391043e0e343cb886710d2215c89c86e7103e20743cc86370b9e21642a483610d261b5c42f870300020ed41e484c68daf0004030805f0caa1c0c2ff83c92ae221321b0d139103a1e6441288050dce1d9c1b080b500be006442f8e4923361b5c1b383b50f7e16d43a48fc51082062c426463786c2017c896865b1c9242521c6c79706c216fc1c6886710d2215c89c86e7104a207440287990e021a4c31b87678ece1a1c431463786c2217c724919b0c6e1b5c2bc836a898f2524426438da7020e3210fc4c7000209c40aa80a704e601f410f915280fb017c02e805b0a0a0d5c6f894cb00fa3a3a139c00100ba016c1f883eb1dca14141ab82731bba0d9471b44c786c209c42da93810ef626ac2d884c6877f017402d83bf1bb91dee9c0800100be017402d877b025e37747b483bf04e60fc43e0c3570a091dee89c881f0fba16c44c885b511063a042d489a08e27044c76b427184e21f043cb857f22722074373836100c2017c02e88570b6221542a08f8120fa43941b1877b1c9215e438990f30bfe53023e0c57f0002017402d8019001e51dca88821f0eff16c409542718afe000402e805b0032003c43494772a22087c0958db5025e09c23a3c46b204d1c861e487488bf31504408457f8002017402d8225030515a690980008a8f0d049e244e7933a465420f88c71355131e449891b0aee26741c6830d10d10e3600080b500b608941c88004861b017400c800f02aa04ac4cc41318b7e4782034c05d00b639940ad8dba800304c4000806906ae0c3405a805d00b61f142824205a55e3c62098c13100b60e34705807d040a38921c6c4c702620a2c102838c898f0c340988069016a017c7729045098e01f4838420589ce08143328dc489cf0c340988069000e02d4053805d00b6151c1188e9d1c02141477284e705123fca2a3c069000e02d40538019001e151c2da84c710f616cc2d887bf013a04ac174454780d2016c2a3830d000e15fc05a80a70b6a08a443d81fb1c01151e186813100020efc0ac8547071a0d5c78c45478262000402f807d051641141ab8f06877f017c02e94cf1eed0e36098805f20a60a248384205861a01a41df8131016a131c102838d09ce3c0402e805b1079139e1ab8000871b017c02d8ff51c060a2480042058afe0c34100826d03f60e342da82051d0d0efe1c6830d0262001c2bf805f00b60efc93786d10bf61d7c0fd85b510f50e3618681310002001c05b80a700c2017c02d83350f260e344b783571ba60efc0ab875f0bf6122a0abc05d00b6055c0ae8de088971d7c0d98dc8877f0c3409880690afe02d4053805f00b609b411882010ebd0e362bf81310626017c02d80b7014e0cd43c9830d00020d5c6e9805d00b638a40ac8f78861b01a40008851071a492c1cc8e5b109a21a444488590afe0c3413683bf29be098c0878df510be477440f87630fba46bc4818816877f01a442880b7014e211c196868f0d16219c43186651ec10e360348851071a) (ReplayFast.packedGroup 6 0x416a3e3c00112551f1600092628f87000461347bb80024dda3dcc00127051eae00089a28f2f0004930477f80024c023bdc0010fb11dc600092a68ecf000493647518002468a39fc00122e91c8600088148daf00048a5464780024532060c001018118de0009142805700040154605800244da2f7c001227517362ee85bc8b2b07fc9b6457f8002174c961882f07ae4cbc298951c8ad300041a094e10ba64b0c9cc83d7278e54749c14561868214f61eb8e0d0e09148618984e783f60fa2263c615248112769b68e750ff51016000869d139a37cc202848b2b0a0a7c93091bb2b05122e34e849d1be60ac4243c2f92a61101600080bf015a02f4ac144038d3a1c021dfc371294d0ef60009567290d0e3e2e087f6871b1b647e5438ba89e1b2a1b3c6dd068654c48ce8f0486671804199430d856a3a4417c870285330e1caba42778c1e51ba13ac18b1d024cf4a5c4273852a3a22138c00125964c247d3426d85f20ac40ab94c280fb4ad403e8f0484af089c2fe423780021a743648f61139a1c0495395308467055c370421f800226b210dc02521f9082683a81dda2aa56020abd41b09ea4aea09ed15520a903661a682ab0759011e050890f008e541205cc34f027a4b7a05bc66b0c4502d60468a34814f1b84051c00124ed027635589be811f1acc381407d8c2a520a034c5dd0b1101868e685f280bf00dc15f8237011e48bc14c405d8af21f0a02dc001024a4fe200dc0fb029900669ff814c801f38e46e0400788d64212000c001000e0e4c37d800680070bac001400780be001c45e88450036043c007826d0ad2226c89c881f104e1f743aa8019115a39549b1815f115607f4093886c8033003c003805f108a22f42b4889b2272209c3fe86e70036043c00c805d1155006613693810b7e049c8f0886c801f001c00785b11155003e00d805f0032003c2b081568037001c02f884500b6006a02ed2290411016e000805d00b651dc1f8850480bf01a402f8007115a1b94378881f0fba018408781230ea1018600083910809017e3cb8001072209b4034800700c2017402f873f0b1a07d4ac8405f8ad20362028c26311bd00761c888ce8037001c00d88bd003a09b4280805d00b601440ee805f108a060c0fa8f0280bf09b402e805b299a3c0a028c26d00020e1406c86f1104e1ff402885ab115e387c2f680a311590146000838501b21bc441387fd103e1f741368391108a017402d88ab00fa22b472a85f326c605746ee401d800e006c9f8852b11721484119401b80c2016c02f848b00a2000402f8007017202dc05a80a7003a0064007801b0cca16cc2da87bf0b520274252821b25324f8c39082ac843722e434388b683bb330406c405180b6018402f848b090a09b40348467000e000402e842f04360e440c1805103ea16340ee85bf01b23f2210dc00700be01a4030805b090a10bc455841d00fa074c456407d80fa22aa028c0010722202c136800700ba016c0288837115622b443686e50a821bc440f88270fba1ff49b19195021e00ec088940f02f650ec44d81f5113e17ccab884bd0806181412b407d80fa150c104c889115d01f6136856901b21bc440f87dd000201f41fd81f51f9216fc104922681b31b9c44d407d911215a437a889b108a22bc40f86e72452044c3ee87af021e21b42b1807d0b7e16548cc84b10b76229a03ec00100321c147b1820907da09d2034c0071179017e9f8800780be3efc02f8069000e15a447f80d912be44e440f87dd00fa09b42da8e871d0216a44b141578b6a04aa03ec06900be001c2b488ff2272209c3fe800700ba016c1388961270216fc2f781f500fa533206cc00700be036446885b70d22256a06cc00700be055c4b7868d01b1055e00080a7001e16e42db809d04c6508206cc5b712b501a602f88510436036402f800100ba016c03481572282257c40f85410fba159408783910301055e02f89af00d2036402f8001000e055c1368001072244e440f87dd0dce257c003821f12061eea10fc10f0f7207d47e485bf04120d6a10dc001072215fa06cc0d900d1055e13b88fe81b30ffc000406990a2017e10f826d06ce017c03486e52282207c3d780d902ae16dc2d5885310b2170489984b32331055e1b380d900d2017c10f826d2282207c3ee86e50172029c030805b10aa465420e8485091214048cc8e1f0b7e216438085ad07150366034805f043e09b42b483672282209c3fe881f0fba03640ab8271121224142d7821a84e301740978f8104e60efa0abc26d016a029c2dc85ab045622140fe89c123c103668a088270ffa20743f2800107be17042a491e1233e152c43985b9120901a602f85770ad20d9c10f826d017202d402e8869123604bc03489b70bce251a034c8690b5616bc4ce830d1125017e03489ab06ce21a410f826d071e22244ce89b700be224c13895a71269017e03489ab071e267444489b70a860d9c434821f04da15a448d805f00ba016c2dd898d01b21f6c3ee87eb0f321fe42638157125a27241378bd7077a1bac2df838c877b00042ca85ed0926273ca98869d07d63b6a1c6c0011ec61c14ac9893482af263434689d281b301a44c6836710d2087c13689ab071e267444489b70ad2246c05c80a700be017402d84e71206107447389c904de036429c89d30a1a385c0ac8f6681b3263433292b90d12)) (q (ReplayFast.packedGroup 6 0xb5a72ac1831caa49aa73acaa515fa2a5c5628e2f156539ce2e992c307da17f2737c8350dc1396e35b80c08e4b2c343928b428a37146c72d8e649cdb08940c244ef89de51f2732d2c3264a20ba72dc52d08aa4b0c2e9882f24fa163272ac18501f6060a728c42f0c5139268be92f1269538e60f787049c5709941318de102320d72390c26102424d2a1a7c3410e4250ea0ccc34f0ab205140cc810c9c5353840ec80a9043a1f4a701d119221e536492f4dffa04a46426deca7b011a2d9a0cdc55d0bc2066c2d3476b8ed639ec6de8fa49bfb3b8441087029bf30fd41fb820f0ea1148e2919563085a3d7492d92170c1612b26f9c3d71dc137ae11e88b498871b8c6214de18dba0d0c1a28dcb8f8e4d3260ccfd521fe12221e3cc19078d23ee2a188fa9b930e9c0f58dc5a6c20d6a6e1c6df28d137061ac835f024a201a6dfc05b06b936ee02d880706b536d60f981ef0b1936b60c58f3a8d9f0d048be9317075908be117818288a70f3c28e86cf07d61d441228452916b0d0c45a4d8d83fe48ca62bcc390d162e62621c6e50dce315a5a3c08d168d3066348868918310f1e6a98c4317d2336c1e38c9492cf259c1684d179a0a1a2c5e64cc188ba02fc13e4c5b886e10ac0154c27984e2f543448bda984f1a2c3488d16915b0f2488985a91ec61c0c0f688ac97af10ac1a1834a96f74d2c8be812307312d1e0898e6695e3156436b49d3809a04aa4e7c1bd1b4e34046338c15078e32ea4e4c9c91a661a2c5ee49c98d0e1a3c5ed49078676241a1e3c2971cf90f161c883c7078a271611087d293230cfc12f8267132127062148620827f0f6c09f49bf85aa0b4406e9540937b424494c89bb8d6212924cad3ad13290d1e1e990a7275a0d1a4dbd3d902551da6578868d0ed122fe30388bf081242da4d0ca73165e062c5a349938dc626844c949af86e21c1217fc9010e060bfc1c149ad80da05f24d5c3d926f926a63058620934f046442349a58d1e1a345f449a399be1a445e849a18d0e1a3c60c499d94ce1a2c50e499b883e46545bd4999a42a2c624bac0fd2321053636e86db1c2203ec0a680bb03de25d24cbc1430031265613f82f105a1264e6d6868b1835264630290d091a323445a8498da74246dc29c4885869622124c5ced11fce06bc81d4983a75a54624bec97d1fa525fe3ee856b236525f623286c892ef051c1c149758c1a09fc95f497382ee376242dc48d10b605f24b7c1ff27d525ae1ab94a50c51259e7fe82d292c70abc17780ab27ed25867198f2102ba405a4afd53928e618a24adc6d70c1620220bfc1812b4605fa4abcfcf253e223ca8a49558c1655124a6c5290a320302465c3db119525262f08704810313c4362852f01020fe24a3c54d0b1d251619f923092871814370493f8ade1b8249dc54f0dc1212e302884a8a3b147429780c092730054130835d126b0114a2c47c3802e1f0a499c1030e9124be2fa86c8869704a41a5492d881242ca325c64b0b1924ae36d86490b1d24a639185310da1114e35284530ca5249e2769560924303f40d3491f8446214a26cc8232abe051c26c434b823a00aa09dc34b02750d1e1a383af02060e0a48dc6b5018121661a4885891df23bca0b438f83160e3a390c72106b1245e2ab8868922703f409549119c9a516c737922b21a51abe251867c8d5b1ab435780c0920f0a5c483463ba5aa18ea136c69d04da54c2486c5e72aa501f634e95310e0207cc1ee82f900f9242619591ba920f124c2a4818b1f7a166239bc18b0e6d23de1c388f6920b08047e1426d84da01f23f3c18b0fcd240674a870291ff153443448fb8316451247bc12323a523ce355870891d302b405e822891cf178c06048e387de227a258c8e302b638f472384b11c89238e811949f206123767cc8f8b09623e52468c8d111ba12d42588eba91bb437425f8ebc801f003c4c984b1097e370a468cebf21d212e486f48cf879a387441f48cb8bb21c12463c5e32ac9230e093943a8faf0edc10087d710ed22f685d9274917300641c148b7a86e3e7a45ad55f06b922be1e4916921ae22bc0ecd4e103b122be2d783c907f2083c449c3c922ae3d8a164c3c922d20d042a3874907225564887911928760b2411e82ef042208840dd8893055d22b641a81a3069e4402455c22701811fc6349919a8e7b4b5439e400180021fc2040c0010101136600084d8914f0004a4043e180020f821a4c0010691094600082508893000422448a3800256ca11fc001047d227e0008eec84cb000413247ed80021fb244dc001240d225e000957891270004ac1488f80024c32445c0012aed22260008e6c910b0004aa34883800254f2440c0012a6d21fe000952c90f700047f7487380024aaa436c0011f5919b6000866c90d3000499c48678002556a431c0012a1d217e000940290b3000484f46a180021a820ecc00103b1215e000936e90ab0004910485380024972428c0011e6d2136000922c90970004a02484780024cc2422c0011e8921060008f588b2f00042cb483f800251fa41ec001292120ee0009496906f0004912482180024cba40bc00128bd0836000820c902b00049fd4811800250b2407c0012215202e000904290130004a0943c580020f12403c00127e91fde00093c68fd700049f347d980024bb228ac0010a291f4e00093568d33000434c47cb8002) (q (ReplayFast.packedGroup 6 0x304a36acb39076e16d436a8b869e7b4d94791c9cf0dce1bc441487b7103e1f743d1816d0dde0e642dc826329be36248be8ff7021e107477bc56b1945273e0b689cf1a432f3c2dd9450939f05b437386f1103e1f7437783990b72537c6c48ef719d5257e2dd8cdc82db05b44e7895f0d16283a4e7c68b02da257c4e786f5103e1f745408689173616dc5ce81130b5a3c8a4e7c95f02da1a2c34485bb1735257e377839912be098ca6f8d89276a3cf2068c4dd01a1257e0b686ef07321bd440f87dd175a16e49da94df1b12202c087841d0852109c2da85330ad643bc6258d21187d05b6377839912be05b47b5832f1e2e1a1c50589cf143905b6343816c942b07f45e5416d82da257c37386f110521edc40f87a30dde0e647b58f771ef63d1473a81fb2a5e28527bdc5b11eee05b44af8f710dde0e647f54f798c0e379250aca1524662ef27bbc95f1e2e3dae0b686ef07323ddc3778f6a9eef098ca6f8ebf1b113dc60fd8af29ed74ed47b3c26329be3d7e6c48f5997ae0d6279ec359009a201c21592a4990f1a3c4f9416d8d0e05b44af86ef0732267451886e70de220a43db881f0f46098c8be8ff71451273e18390b882db16d479e816d0d0e257c4e7416d8dde1b9c37888290f6e207c3d18399276a098ca6f8d892a1a202c8be8ff7024a1024206842700ea4f2c719816d166a01946434f3d8b72257c79e8f169eaf11649e54f4b84be4ee279ec6e70de2207c3ee86ef07321a1c67694df1dee362263bc0651c652ee633590f494e71a2463b4a198d122d0250aca7d2a5e2cea4bfc2d51f760b5a4afc6ef073225fc49a8bb912be29cc79e86891e963d5c50c868b1429286637386f110521edc40e8799104a20140fd952924660ed44e092c314313d5e2d88f449e971a2434585b316153cf634586e70de21bbc49a8efd104a201454389c115263cf430087f1105d3bf63458a6c94e7257c377839912fe24d41168a731eb2405a539c97f045a257c3778399126a3d5c5398ce58d162762539c201202d257e377839912fe24d47a58a7312fe1bbc1cc893517721b9c3788825100a3d7c4af881f0fba270477e89c1105e52a4a7085b30b5212a467281131d02469c2b54efd8dde0e644bf893517723d6c5398efd118e33cc140826f20f929ce377839912fe24d42d88f5e92bf2adc53989df00ca3d9c4af8ac09ecf1804137919b0c6a1a4c21f882f15793d16463834122fa50ec7a2906a9ebf1bbc1cc8f5f1e9608b43458bcb03fa405a7afc68b15093d6e3458b069eb307ec0ff868b142d3d5e3458a909e971a2c5084f4584ce244a49ad3b504c6537c6c4917d06b22f5c49a4f418856201a79eca93151a38d63008f3c92bf195c4af8e349e7b09bc600c43f0c6925fe37386ef07322eb49b285bb12fe43d432b878320fa0f1c137868b0d122c2a5dcc6ef0732199487a497f8dde2eb41cc85b91aea4fa420e810f0b761bc44bf881e975b0e649da826329be202c72480291dc928665d68a191772549c6004bad8c0209bc7428635175a10fc5d94f3b867655ea79bc1e302953cd618186c324990a1e14482871c6653bc85c4ce5968633a4672826f20f124d69f488b5126a4a92289d1f104864c6a068c16520f603442894f3384de3fea795c0ab06523ca6a0082d09dcb0724a2c49619dca3f2a0b6c6ef07324efc4b0936b295605b496b4f23973a240c5cf4f1f94ce044c57e4dfd98264fac5f545cd9bfa1c1404a85cc99cb33542498ce49e331a2c3448bc2939f06f44e7868b133a24145de4f178d0e1a2c5e84f118d0e1a2466f444d9b86113440348e78bca239a1b1c5410dce0d8a729d139103e1f7434391951ca53c369da86230dba2052785d2370b765192082c14f02a24daca538105004a02eca8045818d161a245cd43638c023b7421f863506c61602781cf9f02a252b403881e31e033cfc726815d20793bf64b08071277d205691b8814851b05449b594ab0152078c1464961a77e0544a5581e312c12f1e3458bc69ddf51545dd4eed8b6e307a50ac5b314292fa62d98be895431a4c1da933695372a8454d4ee5835a3f0a579cac504022bca442c97910e6189c36e94ae84bb4ed4a33825d0c5210dc44249558c0e2552467c3c9119d075637181d49d073a0c9e447cb884a1f2a770c65b23a939463328e509db7196ca904e93881a56fa239c4731081270674988408afb0cfc8fc44258c1627021d2c3a508490dde1bb857c8e631cc433f4823867e208a3a6c0f50e993b668338f5e9daf08f48064ed181764412407c6db101d014e23680529d9b45a489148979396225a441d3b5110521ce9da88729017202c6e04aa1954208044ed4ebf809a4a9275ed4ab293a053a0f7d2c30ba620c40f794229d431b7475088069d7715349e54eb58d6a229a2b8c6e1081e15c4a524eb38cda250a752ce05068250ec08e88fe9d43116432a4e9d9c4621a274dc5a90b66351a74bcfe91e7e40f43a08e4c9d2b4c6c3a4870507570eac38147b987ae0f543dc4e8f9abe04bc528447788ee338a745d5a10e09266e40f881d0fba1f944cd89ff16e22dbc9078b6c9d131c0c2f1883e9d0f403c3704e7b8a8255c440f48c784be22d219bd52123ae4752166c2cd066d17be08586d70052104c2f7445588aa155446385dd0b5a163ca76814b004e129a73cc6f11f52207c18187632092) (ReplayFast.packedGroup 6 0x1ff440f87dd02aa1a1c34589351282093c8c88187077646549b1831100762a5c1dc90be87771b9c37888270ffa207c3b188e1151a2ffc73f81ff28f606dc08a86d31f5217cc064c4dd01920eec3c343118dce1a2c25786f1103a1f9441288050f02207c3d787dd232a4d8c20e803b20ce254c1dc8b13182218041378363226218d41488311088219a21dcc4af0dce1bc441387fd103e1ebc3b181ff28f648e40db86d31f5217142e380c907721c5c2d688e492a72a4491c85ad151d2506702934b021e048408c856b108e3dca49aca8b17ea2fc40ff936d0b5a2fca482c6e70de220a43db8825100a207c3ee87a304c63fdc4618687120a11dc6558cb104c61b9c37888270ffa209440286bf1fda24d459a8cad03fe51ec300919b15421b4a23bc26308ed24d637386f1103a1f944128805155a2aa41b18aae920b098c6528c9d0d7e3fb46428b331c6a3282461c263276a1c849a5811910e610a401585ad069919ce3738672913716ec3e547f18c0e0f823e5c09901a200d43f887cb0dce1bc441387fd10c31a2c3448be7151207fca3d8e410da51f2e37386f110521edc40e87e5104a201440f87a304c63fdc3e586870d1232446478c990d7e3fb4641836319291f2e13193b50dce1bc440f87dd0e424d2c087811910e610742b587cb04ca3fb43aa47f1806a03443f881bd0dce1bc440f868b0d1246cc5f18baf0a8219ce73e86732ae11fc604c811f006a1bbc1318207269e39249f08f0d0dba0d0c313841d00861f2e729876880871b743138f2b28b2032c02181c705a205f436192b70e05032e74883a50e0500d62d885b7013203442dc8123110600d4345868917ce2a243bb8bae806b1bbc04c80d10dce1bc440f85b90246220c41387fd0ec60d045bd9191030e1a2c3448be715122f8c46a81ff036e51ec73f86d30be600d406585c50b8e1e1e1dc87168eef07fc7e147158e2a12123b7c0ab2a011d5637386f1104a20143448d3d1a2234e43aa860118011d7656e8ae1087e2b2a3aacd3d04de2d8a290c263276a36241ac84270862201a23bc521232906d629586650d7e49bc8289205289e50fca7a89c12519063e678847681a3034437386f1104a207440287e5031e06d45e3868b1e2e2f145e081d306c610748338d16836b1b9c378881f0132063c3ee81b519c61d2c63d868919ae1d543438cf48eab338c1318fed19e61804ab885ad19e11d2e13187212696043c36ac1190ad6107443941b584c603440c786ef036a1a1c67681d3083a09a20dac2630dce0344378881f031e209440287dd1fda06d40e98521a6c6107408786270dba4d3a0dacccb19d238d45a1418f8132048c44185b71e31034637380990de2209440285210daa063c67a8bc704c62d146fa80d0831f1b9c3788825100a207c3ee8f17276a098c0c7934f0dba0d140da418f821e048408c9363031d1b5637386f10d7e199441288051e323e147ae8fa31a2e17fc3f88f5a8d9f148c2de46bfa76a38aa290c09901ea3c5c332842f2a163f94a33897321e90d361a682a109cf0ecc784902489230d746db82b78852201a135c4250dae1f2a134cdb70c51081e9da82632a1a4d3c36e81b586861f1c313418f9282211c132889b19da2d0c32d929719d106263458bc482db1994ab141379c46370a07ac263085e2212068d29719e502660b68099165230b451186f510521edc0688ba5246608040dc8c6481a305b404c8a23165230b437a88290f6e1bbc1cc80d11546139c189893518e103460b68099185a288c37a88290f6e209c3fe86ef0372319410085f307d21afc5d68c70813305b437783990dce1bc441487b701a228bc504809914360c1c8d283b5076e289c8be85130d9e4c6c3a482ef286e1dda04cc16d01a228bc50486e70de2207c3d186ef073202644f780f5144e3f2c7e1818b0312297a07ac16d01a21bbc1cc86e70de2207c3ee813714a250ec07a810f120606262d48a5a826f16c407ac6ef073205b40688a2f1412241404cc2b710c21b9c37888290f6e20743cc881f0f5e1e8c0d58189144e0cec1db8fcb1f8618c473e826b06d20f8c3ef8269052a0a6c07a830306221e1c3c480990f0a1d2c3ae876f149604dc0c78207092244ca0c4c6e70de2207c3ee88c314a250ec08789030b5e296a068c6e70de220a43db816d0dde0e6436a852101a206241db8755036a3d123aacf67156240845dd41b582da1b9c37888290f6e1b5429080d103120ed437783991e7a50ec3678749023a02ec3df4189aa520f8c53d83071529034636a816d0a421b9c37888270ffa1d5440e8799103e1f745a58ac3179e254c63e826b139e33ac7408cf90b522b0c0898951129e1d8c52f8cff036a1a3c34895990be606240684f3d82da1b547b5495382da1b5429086e70de2207c3b186ef07320d048be943b00964644087818701fa04ac2d881b59586297c0da45218daa1b9c37888290f6e05b4377839912a63cf47b389350a413dae37789048a4314841db952f07c60c4c57e4521956214846624f67967254bc53d4f3d8dde3c8e1cc826322f924161cc890492a71b5437386f1103e1f740b686ef07322b0c4a98ceb022615ac20e8d8892a7254c3778f66939f05b436a86ef073216c4482ca5f1fd51b560b689cf1e463cf436a85b50dce1bc441487b7120a48cc8d28201076e32e2482cbbb120a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2640aa83750b761b9c37888290f6e209c3fe881d0f32207c3d181bd03563bbc5f3833b076e3f2c89a8631292a0f941f183690fbe0b6c11c8203057a0a6c3c28beb0f12140c3a685ec86eb010c01a8d2081f30edc89a82bd07c5010e01a86e70132010c07c826301a21c5c461810f02320484439841d06ea1bc440f88290f461f743db8ff71ded0dd60688ceb0de61b52128c08701064eda07cc0350dce026407c86f1103e20a43d187dd0f6e03441318ff704a234fc4a08c9684a3026401a80430dce03e4378881f0fba03443d188290f6e098c7fb83750d1a0e5c1dc8ca30b5209421dcc0990dce00d407c804301a21bc440f87a310521edc1318ff70fba0dd43468397276a1c849a5905902320a84121887300561f1c2048941006a02645ba87691fda35cc13781ef1a3e3b546af43978de2209c3fe8397197233140ff86bf27d632221cbc2630de2207c3ee934b021e1b5473c81ff1ad90dd6571874b156105ae0b580698aaa01a2148c6f308ed03e6021803519ba1b9c04c826301a233ac378881f0fba1b543a5934f0dba0d0c313868d1a163cac97f9458808716ec01a86e70de2207c3ee80430b7234fc13185af0776351a021c099006a03e437386f1103e047c41487b70f461bbc3468263269e081c7248ff727c23c341a18043198909461dd8cb483131d0414840f9806a03e4685868d12bd03e601a895f0dce00d404c85b919d61bc440f87dd0d7e333c21185af083e33e201ac3970b661c6c04c839701f200d437381890de220a43db881f0f46094434586871cea2ef40e68c1484a316dc343872d0dce1bc441487b7104e1ff440f87dd0d1642fc54b81ff128251ec1f2825f0b7e0ed498d89810e1103e601a86e703121bc441487b7103e1f743d18397013216dc07c87171186098c7fb86d50d0e329207cc3970132047c38b40939cfe06dc08a8092806b1b9c0c486f110521edc1cb8035013216dc12883b90e3616cc34586330dce1bc440e87990aee055423980f9176e30447428b1281f31b9c37888270ffa20743cc881f06ea03e4541463395162fd45d881cd83fe20ca07cc7a3076e3f2c7e181cd01f10ee61288099072e1b9c0c486f1103e1f741dc84418daa1c5a07cc7a30dce0cec7e5867306d203e42a1875a877316dc37386f110521edc4128805103e1e8c38b93b504c6048408c8ff71fda09ac4398ca1166618048cd86931e6a133c3664251813200d41cb818908820ee42dd8e050b660d0437386f110521edc412880508e637cc9b8894d0b5a1a2c3378b13182209bc30086330d26094479a86cc8cdf1b9c345847306821bc441387fd104a201440f87af0fba0dd44a08efd151e2a4c8c8826f0c02061c94743b98b7616cc2db86e70de220a43db8825100a11cc3458a8b17ea2c345fb81ff04de18041dc83e4888302641cb85bb11850dd60ff87e128f506261ba8f17072e16dc1ba866f03121a2c5d5833b08e616b4220466f86ea3c5c04c8375072e1b9c2db818906821bc440f88250fba1ebc7ad88050d1625048c881870b5a2f248d893050b7e19bc3388de92336345a38dc5bb072d0dd604c83970b6e16ec461871704c61b9c378881f0fba1b543438ced1fda0dd238bc26306ba1c5c36e92508dab043c09086d48e2f098c9da835d10fe1b7475c43bb9206107c087841d1ff10dd63738c79168633a4378881d06ea1e641dd4585a5ce3712220c68b1a2e3f445e443758dce33a45a186f10c020dd21cbc3970e2e307a19bc65b066d0e5e04c83970dce1104378881f10521e8c3ee87b70b624ed413185a91fee1c5c34386890ed2352464c83410e424d2c4d385848e2f00d404c83970ad3174c2b480af1d6e14ac0f745698ba615a4aa941efa5964e7496185d30afe4a1c0f784e51b690dd61ba88248b9b50642c643978e2e44e441387fd0b9a0e5c43043c7908e1b821cbc7170b9a06f401a85b90d1244e440e87990aee1a2c8d98c1f175e2c2c19d8e85072e0f1ca89871a872f44e440f87a30d1646cc5d783b71f963f0c339894b0a860e5a2e6c717227220a43db881f0fba1e8c01a86e701321e1c13180d11fee1a1c34487cb0fca07fc73c85cd021e4d2c64c47e59a76250464945cda76a1b9c3698fa9076a0c0c2e693e28f972aac4a08ad48f0f1c5c89c88290f6e207c3d180990dde047c1318207269e3fdc9f08f0d1c920d0c02186872a9d1d562f287968e2f110478c46358dae171e42392408b8b187437044418132034413186e70de2207c412881d0fba20143cc8a190d123c4466a8fed0e96336c539860123360eee92795968773493c319431199aa107c66c40d18246220a01ac0d1062200d41b1c5b3183d00d60688311006a02640da85b30dce1bc440e87e5104a201440f87dd23661a2c3448c2717c646541b1841d20ce2fa2068c311006a034404c83b90dce1bc440f87a310521edc1318ff70fba0eec2d987688777098c23b89410d0e32c21dcc0d104c60c4401a80990d7e3fb42d986e70de2207c3d188290f6e098c7fb87dd0eaa11dc4a0868919210c4601a80d101321f2c44d890506221b9c378881f0d160ee422083bb0dce1bc441387fd0b890eee3458bff07762eda2e2c1ff1f862ecc9b685ad176911063458a83151a0eee2a0867287732ec4545877717e90c461a0809901a200d43e5889b120a12bc37386f1104e) (ReplayFast.packedGroup 6 0x42e483e8ec105d6033c974887884eb38ec7b683fa8473195482a91ef0dbe0d620f7cda31b0e10fc695415f8cba11a47164149a6c61504376833b066504c66b08ca512f6359a07cc4f908ba008c4534093812603e422181310b6e51e2098c239088605241c281ef13a204c41628da88263110c6bd8239088629a457f81fd022605241c281ef04ea04b47be815f1dfe1d5c1f6880102621c1213acaff00d23674ad38cc706823d8c8c69315106a49a20a4c44313a2087c0a485b1029208e40f7844313a209d444583d1029649d4a4e42759b6616dc6ad8da90a1a153457f8e030b5611442c48cc7169236744c6818b1fad05260f78239088629a44e88275060a45dca0794b1067e557c436833d06fe25140a4858900720bf42e888ab2a210cf61ac835b00964592182c239088627440f78275058b20bc2e992c30a3641041e885fd0ab2052c228883c84eb110c4e8821f04e90af6324837e84eb08e42218d7b03de31cc162827483df08e42218a691b1e274410f8c7315fe07bc6bd85b10472110c5348aff1b1e274410f8c7303de35ec15e8db283df04bc0898891124a1f8c2df875702be07f40f78da885b70bd435c427595fe29a44e88e031116331c1da83cf1b9209d46ce85dd29ce4c1ca7642c598e62bfc53489d11c06222c66383b507a2372413a84551b390af65348aff1b5207f46c785b70b56356c6ce8ead0fe6483a0f7cf6303de1c1215bc88b0dfe415214dcc4f16ea09bc6b940f9812608e407c42918722089472a801c84730e449a882039ab20324a3c4165a1c23cb48b18e611c6611ac87241638c3e3d6207cc09308862bfc101838518e62e4469a8a691b6603e46bd81630b6236a20b1c0650a1e07f42f987fb0ea61f3c0b1907b08e204bc087841d2686363a07cc06501f2356c0b285b31b5103e628480f8840708e42d8823915fe29a46bd81131e42080c41180fd1fb20f0c663818b0b523672101c23914d231cc1018d8f1d7a4efa11ccd3515fe29a46d98da90a1e07f487781df202d080e6bd8aff14d2174c9618f6303df0ed466385a904ea36720efd1831ed907366c48263036b3afc1af41658a1e07f403281130be64aa40b240938126343204cc53321dd024e9259353145e024c6678d0b1586026466e85091696019407c85b119d503e6211811308e21f342b540998b66024e6678d0b19fe143c0498b4b01320e54064868f179d02665618cff14be28bc2f987fb0ea641ec08985b719d5024e6678d0b19fe143c2998093072a43ba049ca5f045a40d2021c6e30dca33ca01ac035008606e401a8043185a035c551809918ca07fc04985b7189e1bd440f88290fba1edc220948f1749024e01a8043185a035c5518c6503fe026462280930dea03446278915103e209c3ee87fd0daa3ab49f5934f18e2378461c40d7806a010c98580350086522c0218035261600d402185b9189e035c61c842308e631ac8ee881f0fba107c2d78c5e81af00d40218099023e081c049c6911749010e04985b300850336372829081931c5c9da82631b120d6409082b6812700d404c8043019216dc25786f5103e209c414868b0ec61ff43db8b9d172e23044628ba10b762a0458181ff28f617cc1f483e509ba077c06b8305076a1cd43958093030e1d242d68b9503162e7a064c5b70e2e098c087811f02320484439841d0dea207c34387dd0ad630ac6258a9f18a207fc73c8fed1899010e04c803500861bd434386890b02207c6238c3f04c61f7436a934b06ba50a41dd86dd1e56516462086270b5e4bfa021c035013203442c04035819216cc0218c1f006a010c06480f90b621b9c37888250f02207c3ee80cd23661a445b384731aa6461c74d824f077503360648099006a010c2d886e70de2207c3ee88f1019a06d40dbcbeb17f2300c8fe8bda81f308e42d980c8819b07bc2bf92c30ba614ac75b92868193010c01a82030dce026414d82bd0de2207c41487a30f6e03240668cb901f2304a066c6e70de220a43db81b70d1e03340ff92331f862ce2066c6e70de220a43db881f0f462ac4066833c836f2eec0e68a94819316dc37386f1104a1e0440f87dd0192304c5c38d6d1282093c8c3868f1b4211cc6d340c9868216dc37386f110521edc40f87dd0ec612bc16d8941049e46440c380c90d1e0cf40ff81b7058a0fa219ec6e70de220943c08a7b15fa461c2398af681931b9c37888290f6e209c3fe881f0ec623b454a81ff1cfe51ec0db83e91d8617cc08a80c885b72b8c5fc8d8d16e90af614d8043006a080c373809919fe2b0c15e8c7d067616dc67586f1103e1e8c3d785ad19f2062c1d08e4123610af65618bcf12a2253c25786e706822d2c378881f103a1f743d787990d1e342c2db8ceb128246440c385ad19f246c4481841f260a16fc2e1803b0222100424a8de90faa3414388870504de0cf47da429b808600d410186e704721bc440f88290f461edc14d8eef17ce0edc89a83e507c607fc15e8a9485371b9c01a82390de220a43db88270ffa207c3ee87630406010c04c834117ce0b6c8d989412322061c14d8a9517d607fc0db84c10be50b6e0218c1f17ce0d0404c86e7006a1bbc37888290f6e209c3fe881f0ec6080c0918b7b2a164644613818705b60a6e348829b15ad0b6e54a81ff1bf90a6e0ff81b7246636f211cc043006a4312101c043006a)) (q (ReplayFast.packedGroup 6 0x68417482cf1d3e2a345458a8113b215040978edd06e9024603180f9118e024408281d114b24c542c241d19c9a41848bb83df0f7a0acc857825321a648aca2d868713310416048806301f2393413382630c3a4eac08285b30802145c8c98439014226147cf8f3f08123b4c308912502b2031425a8f3f01e20f7ca5e85fb0bea1efc81e81d105d247fa082c0630122098c9d58267118e03e408290af139202d421284cf0992063489290b3097102d621c853308120632048c0f90c52018c07c8e4d07be099c13193ab0f9617a42d9840101423b4c04890f506ae3cfc33a8a13016a27823e5c26301f21f2c4e4467582b23c0a25ad129031a12d451a410584860414157918f212e3e7c1778671220e0d94a0444b98cea44ba048d1151c9a0c6423791792252449494a84ed0972009c29b812b01d23cfc81e850501211f3e88a8e4d063211bc8948533084a4a523e6c28b21a50f0ea0794b112260f0a3e5ce4d222a0c64237912909da0bac1a895608b3b009c00b812a877b11bc94a912881f30ef407c83411ec64634793934a81f3058407c86ef00c61bd440f87dd0b3a19ac2d985a9070a10041de8607118e1f2c6db9193121e145c0d387cd07da52223e6c50505d227941dd89e88f97161431347898b5a307a2cec1610dde19ac1de859d0f12107437a881f0fba1a2c343872d232a30123dec341269641ac02689128f13058437783bd1b6d1e1e08783531d0d16763038063118e189c2c283411ec6463429e859d11251616a3a804909aa56f4a7492d101563ca21dec0f900f20584377866b0b0a1e1c11385f707791e1e2c281610dde018c13185b304ce028407c83850802187c1a883570cd614143c385fd115a559c5a4956105d23a344f0478780c603e41ab83850b0a100428285a904c616cc13380a10c3e0f7c31994bd07f248348c787850a8e06923c2c2e91fbe27844f2842313c516160b0826701f20d4403c86ef0cd6018c463858507da460c3a5c7050fe245b22c2c5850e960fe23adca130d2228d23a5c1610dde19ac07c861f0b0a1d2c131826706a201e43038063118e4834292809b015a55843abce8d13911d2e1ab838502c2018cada81510a0a1d2c1fc4753a5ee0a2c3a6d08708d642323a5c53304c60d5c8c785ad09a6151cada8501034a217417489e71c3e27a22c2c16104ce187c07c835100f20e14377866b0c0e018c4639217245618cc292c3e10b7a135c8bc85250ca903e60b086ef00c603e41af92a5009a36da07cc063039a0d8c2c280f907e919c6055875281f3018c33881df02c2099c30f81cd1e8a1bbc335860707721c4407c8dc9136e036c3a6467187f616160b082670c3e018c0e68f450dde19ac3038711242e18cc338874b042a16144db874da8ee4ebc79746718ce21d323a9c0bb04551d36388874baa223cbc1fb8dc9136e0ba2031c063072219cc0318741872218c22d1d4331f0243cc76090e521de017487040638e361d2c1c883f50e82058437785a30cde0e441af812106b21b748be92c900c60b04471474b8722168c1ac874107de0584377835f04421b7436f866b09f219bc0e193e3119d19be1c8835f02420d641a1917d259219ba3a0c5a307224b2439ace5507ed168e1c885a321e9146e299851b04d5168e1c887350442459c3a083f501f3058437782630cd6186c8f885a30c7e03e438045a38b46233a3a0c1610dde1cd4110866b04c60fbc35b83308e6b098c1c8872ba2ce192672a864907e51c6e1c890f48e233af419f833c8de713b471d4693a306077c22e8e8c8ce70d7c01f917f00e6038c1fd467181ce08ac05d833085230d7c14892a5009a09a2148c35906860d7c8be92c902420a44299866f84d2032421482c1106d197696a917b2ac119260c195b1000918ce13189870b0202fc2d98e3a8c63568c49e44699c2e384c2348e1486ef0d6c1bb817a89f302cc75a870109f24152309c3ef23a23952003c00708de11b48404007800e422a308c02f005a399a2f6ce211c9e19d472245d1809a013c1af403380663b122e1c3eb0e0d01e61c28e0500f10da650f8c0706d22ea22c0c0eb25b9057e3de815f136a38c229dc3850fd64d2c03c451b814a02cc29d4503936654e41af44eb936654e4a39835d0dbe15d226ec5b70a65130605f80ad230622c224ac6dd083511c636e86110c2611561a5835a85634da49c8870082c30ac422181610d0e34da220ca451a4a3af49df8c3c8803054457780a9017a0854a8185fc8773503c9ec8822874304bc5c041618d0e05821b4c12f06d10e5e577870486d33e541b491b50f9251cc09991e906eb39dc7c58f8f05ce3e621b4cb6b09262e120b0c44314d62c046c88d7d022622443f1875706d20e140b043699afa29ac58081131e422e4c4d98c7682c331d45c9812f00ca0582199ca37186a04bc68e42b185620c161c8888722ce0a448ae80e306be04840394063a9d20e446c4826300c646a48be8e9105a9018e1c88d8904c603241928439081656f48d4917d00c50ac69a8839105920bac87782b11a5a2bd44e18cbd1b5635444458dc91fb216b40c58d9485630e44158850f0a1a346c064868b17bd0bae277827485630b241c88d3716022754664888b1b923f640c58d9f056216b487785071ab90ac61c8853304ea032405f84eb09e20ac487590f70cea4282162d0f71c66) (q (ReplayFast.packedGroup 6 0x2c145818b0d188639ec37840578d8e015c507826f13e507de0328df1061207dc40d41f580ba00cc0da8d74825b00cc02e88b500c607a4a10812d01b607d41f6831d26323a449a5874901fa138218ec4390bf60c720fac1e92a2a0e941ac412d80c6017401988b5283e0f24990405d806654e4031812d00ba07d41f886d103ea0d441ab8079025a0174019820504ce188421c86db1e36211a102c4390bf6133c0fc41f580ba43d20d0d0b327221024833405d88d206841a880630066098c1e5812d0d9a231c02e89810f490176031846907961b342489391034200cc131861f1d1a099c1c2956906ae04b40fa943d09f202a40f181e70136100402e8541040a16b425c44f980c61b349c8803302a213e42a0d3910a4b3a3461344f99d1a00cc0fa85b30b5a460c338916d08021dfc02e820509732cc45ab8a7523722d4a02ece471c4a38f46ee8dc71c4238fc02e8e4a840b12e4145820489733c1c0ac8f688923195c0314469825a06841f6803300c61b0407481ce861301948478e251c42393c1848e3e8343018c019812d07960fd40f284390e221b340d0940f28ee01c4a0886a70d4627ec231861f1d1910e62fd91f4879704b4019806306560fbc36181cfa2a61c1a096c063039e04b43688033079611a40e7812d07f20efc282826306a210e473084010632013c2008375063110e62348079039e075c031431d89a607e2096c1cf006611a41e5940f025a0c740318327039e00cc21c86c927220634200443980c611a41f5879e863b11a41f58063064e0f2c195857b039e00cc1a8940f0d8a0c7421c85f50e0d10e673086c507d60cac193843906321004096cf03025a141221cc4cf27e61c1a0e7c2670871015e35d86c1252a0414067802d1c0238946ee8e211c9e39140e780568873018c01983cb08d212441fc83bf0a0a098c30f84b90cae1b349c884388973018c01983cb08d212441fc920d077e1414131861f0d760f7c25a84010cae3984067802d1c02389471e8ddd1b8e3744432803b039e06cc07891fe896b134c7f84491806611a41e5940f00c60c9c1f586c30d8e12442828aef0e0d124630f865708023a349b4870688d30f2c1ad806307ee0e9c1fd921700661c446e7866105d233944f743cb80c600cc1ab804b29a21c4433083f702560cac00f802708d212441e591f12a2216cc28b906708c20c6427c43cb87ee0f2c3e9851f0e7e17f2248c06300660d5c02594d10e221984095802708d203f4080801f07ee544424891f1096a118425c818d09f327ec51f88eb144112e6195877102c2169c2de8519119d12d60318033009604ac00f88408923018c33093aa88d31b1c30f865708c2544421cce8d080329043458a1286ef0e441bb83f680670e4401990f487733c744ab4375899e4b4218ec6c5124e194a0c1c6c50e5e0586262946080670e4401980918c6219ca019c39100c64d44019917706b20d7c36f810f024202441fd83f504424d6c1d2941103d2026c74f8b1b161e55b45864091872200cc8be806322ee53941af812106b20d0c41b8345064e1b0c363922b063a060c1f7931f06ea02447118d7481233a34205870c80670e4404883fb042200cc099d1d302c100ce031809107220fd41fd813304c6187c8f9941100660b165ae868b161100ce1c8815507be3cb4a0886bb0d820b12016d2f705ba019c0168032826708ec32b940c81230e4403187750266474ca1d835b068a02441fb821102c10dd63be83748267018c193839102661df439543818dc2182c11f413380c60c9c09987750722060c1bac3ef0702213c62b436392da257449188d310fa24c44b2431da4d63c4a099c0630d8e187c1c88f2c80bb0aec02e4105898a3f7207cc26f1a29033e3a68e1880d73864846846d2125019e067828b063a1e54033406386c6018c08280f90a0626cca9c813300ee0e141ae934b116a137c05580ad01c60ad414086b921a64184857938500d6425a1b1c0f9020a140ca9c947305230e4c6db41d387221d043394105872203e4339874101f1001e003846881f3018c1ef80f9020a45dc45a81d31c9a43d4049891114122ca45be8f0302b619d482741d381f2041422181d300f20a441b18c1f1b6e10d424843638cd6181c1298db685230414221866b0c0e189c07c88b504a64d2c2c24253809a26da0e9c105088619ac30380f9036a0d641af81cd05221b7c952801713923a3422e80bf015a13e419883f4820b04141318362820b018c07c83df020a094c13189c91c9a1f3c20e90f506ae024c79f867514aa074c52843058cea3cfa129c0f9281e0e1441180fb0af9041603180f9118e099c131861b0c3e04144e4825306ae0d4418281df0d263a34013865c860b307c0e88505029e054401380a9017a56d404d84ac84a7018c13180f90e220684a3b81d194ce1a3c50d41a18c36099c4db4105870a0ee207cc39101f2041418281a122ee192411090f5072245f48bb82c12ab21b7436f866b111613e445341a18e36041407c83910cd6097c133861b0c3e459c32482110442026c0b0835505920bac03882c10a490586a508180820b018c1ef86ef012503e6131955906860e448be85851b11024693585a080e347bc8f883f480c7018c04887c902c2140c4d9953900ea51cc0998077070a0d749a588b5002602ac05480e101c603940388339056a) (ReplayFast.packedGroup 6 0x4ce283850f149904b626e803281a722742ba4063a0fa3b04872800321ed01763168e4e8067017401980632a7251cca82406383a60176031815b00c600cc02e812d01a60fc436586d10d3e3a9c26792b881a704b403180d3088a01741dc8161006504b603180d30066017409683fb0d9653441fc86d106a21a6c1df920d1cc21414099831913f639343e690968267013c1ba412d80c600cc02e8327064604b41f5869d0265058695c942b0992501a099c6c902661d243b3927282674e34848412d80ba00cc34e8033212244649c740638066017409981610266034c03188b50066017419383f1025904ce02e80330d3a034c019805d00c622d409981b507f20efc1da839322ee12e427c86cd21220a540dd835d2696141419c8a01141a27dc3728de683771ea4a1083c9233906d6069803300ba018c45a8133064e1b0c1f59091288a4d2c3a48f2724e504ce33083fb025b0d648be86c3288a04ca031c05d006604b403183f102c31a7436680e90bf6058499d4063825a034c02e8033036a018ca1d805d00661b0c9c7909080c704b4069805d0066018c0dac3f503ca10e49d8412d80ba00cc34e80d3006601740da8357025a0fe41df8505241a0f7c84886cd047a098c133861f26764d9c25a84c50f0904b6069803300ba06d41c98357070a1b0c36383eb21224e3c30f812d0e9214140c3933b091e45e42cf8e8d1476291451b85430b3230dc98841b587f61b0c031943b06b64e3c099c6dd0cfd018e195804b06aa04ac03180fd231a4e3a069c71b072200cc02e80d322ee55649a4917d0dba0d141a1812129ca20dc0998221044a0844350867d09c6128c2de41338cc20fec36194450209034e1c881b504420844099804b0232034c1fa89cb0c361a8433f8f150f75034e1c886c3020a021c11e87c501a620da0dac39106ee0fec1fb804b02321b0c0828087047a4e3c41b83c501a7127c99d405d81a601740add31d0065034e0ad805d00661824a8280d304a64d2a069c033088619ac17d805d2a0a034c9ac81b505ae1aac13b41b580ba00cca82815b036a0fac945870481a700cc22180d282b70e4487a803300ba55642218343269204841a295051022034eac0866a80bb00cc02e8e050682034c0dd815b07861114a1c92b903c245e49e4933b0bde4b6a0f0c05d0376034c0ad844507860d5ca1c81e10872063418b8305860a3932222c3412876012c09580fd231906ee0698033037645e495c892d26750c5e13181f4837700cc02e834101a6056c0dd8357025a141473483eb075a0a949e880eb031a07d20ddd11900b9034e02e82630376034c1f68e9485cf38f47238e3f05ce371a069c03303760e4c33582fb00ba0e44096835704c6141406981f485f745e431f933a83eb290c3478a1281a701740dd8391025a0e1428983570c3e00cc746863301a504b61df893281a73a341c9866b07220d041ef80d307f20ea494c812d0b3e131422240d38a0a3f7c069875308d6275c8148fe3035a3cc2069c505062e37746e88e251c0237bc078803b01a606b48ff41bb8c36099c02e943b136e056e164805d806601740fa815b0722097c131860903760ab417d86710cfa16cc4c2441781ce51b2102c2fb055907d602e803304be098c0dd9445233a0fe20ddd2b90c124a64264898482b7017487a41058cfe1a0404480a280bb00cc02e84430cd6097c131810507da535c35b82ac820b0174221826304be00cc304866b020a1aac33f919d07e904b694c9091082e18e2082c03301ce4e3c031c2632566424202ec03300c60174082866b118e098c1fc919d29ad04161c983fa80bb00cc9c7844300b9018e1c883fb072200cc9c780630cd64a6412f826308921922031c3910c264e6a02ed4d70cd500ce031805d006604143e49421116a45dc28189b300ee0e4c1ae934b01520cac07092e705660fe41748e9f076a276454c8a81151a2a0c37386f10e3a21da082c12d00660174082806302b61b44102862882b70174082812d07e2237a096c05d020a018c0ad917d269604b494f87a92841056e031805d006622d4082941f21ea04b6019805d22ee018c7f686290c464f2436e860b06ba5294a5684cf031a100481e8e4d02b63e7a082c03300ba22d4096810503ea0d048be934b20d61e940dd82af0b5219c20fac105025a00cc02e88b522ee018c159844303ea0fc427084f91fda0c2474f91f301b60d74ade935489c3195c1404105825a00cc02e88b500c607d408283411cd20c8c1f582af075912e6915937307f10416082803303ea0e4c096805d116a45dc03182b31fda0a0425c83f90d9a0efc0d084e109f22c8459889fb16ba2d545848297025e3dba27cc4f90be2382c145905289f341c439c904489c322d41408e8d00d607dc20e861904a60d7428283390be228345038a0113fe282462186010bf112e60fa806309231b0c1f5870288d3186412943cb940e27dc5008a09140a27d4501831d8c020cec3ac430986122c5c3008b1483ef382c82f846d20b9041603186c707f20f2402e9177006622d403186c707f24dcc0fa83bf07261b04280812d05660c7431381f70dba182c1ae81050f523a7c5848bdb1c1e17b218ec0df099e3a7c28b835d0a0a0e9c17489d883ef3fb473086c70d8245dc1ef8627019e17fc36e860b06ba04143d48e9f00ae07dc184cb1b161e)))) (q (q (ReplayFast.packedGroup 6 0xd441ab828d03ea14141f687030d6a1d2a031c02d00ae19ac746863f1b6e0d44969956080af00cc2da8033005a16ec299402d805a110c02b840921664b4c22e4057805a00cc2dc85af0b7616d48d4805704c60c9c0f49431115e0c3c2e582b480af00cc2dc802d0b76464c8d481510b6a4eac0f0814f1082015c031861f00e208dc4b181830da21b2419586a7107e37e20c1c1bf06561b149f9870707de54443628183270a29920dfc6cb07f6223c1fa4063805a00cc2dc85bb2756078402b880b081a464c8d485d11022211c4208151029e16d42d7917d06be237c0e2828108fa0feca8886c70eb654440fb806b050e0f2a02bc03302a216e401685bb23264eac0a785b50b5e015c30f8357046e018c282875b031a48440fc805880c716d42dd83f100c5015e01985b900ae188c36e8f0a80af00cc01693ab03c20544248805682cb1b0c381416196c22d545ac854b16a5015e2dc85af0b6a16ec8d4884102c218641409193029e50c436688af09f24ff470483091d3e07240e385050796015a0b0c6190502484436086c7229e22bc27c867d1c123a7c18441518432047c1bb402d806616d42dd85b920ce056c1318267005a4ae43109341037a1b74305959f2756539491e880b12d61b5c18c828d019f04343ad81bf0a0900b6019815b04c6419c2dd93ab005a033c0d08e6108c64da436680bd0e0e0fbc00281512a2205943ad40cf8066056c13193ab03c2099c12f802d1b76186c2dd85af02c2047c0674161a75607841ad86df0836222c76b8f050952490c96640cf8066056c13193ab04ce16ec146802d038a0feca8886c71d1a1d6a016c0330cc6056c13193ab03c2099c12f90670b760e441ab828d00ae00b40d08e6126d2170c36640578b6a16e40d583df00ae033c1f883eb0d8614143838a37148a28f451c85bf0a95033e2dd86cd0eb61414107821d1041015e2dd85af0d821d6c02b8504805b419c3c185b50b7616bc74686c10d8e267c457802d00af0fb48b78706805b3a3436386c1019e1aec1ef850507f2432c016919d004e38846e38e2521220aec02b415b8b7616e4a148d750c4e01e436e860b1b7d018e10e93f6806700cc1ff84eb00c60c941ab8033074a056c0b0838507fe10ac13183b907860634364869d060a10021e1c033074a15b4031832506a20ffc1c2816102b60d5c2d585b10b6e10ac03c86d704c6097c0fc8151021a069411b89630a8d09f625c867104f90e9603183a506ae056c01985750db618821dcd29521661b220adc06300f200cc192835704be187c0ad41d3877a074a192c3a500c600cc1dc832507490e8650683a116590e961d283bd8c1a189a1d2c063006601e40e9c6270dba182c0e9416182c2097c1d2803300c605841dcc029002a15cc29d43a582c2183412f8626864712c446e4163a22a0c641de8e4c82c300cc031816106460c941ab8163070a0ffc21985b106eb14cc18291290673290c51a850d14790c96019806300f225e462d407b80f60a243b5432382c200cc031842b00f20d2c2198163070a0ffc2d88533060a03fc894416380f210dc30f842b069614ea0b0c06300f200cc0b0897902c60a4648c81291101074e1a5835c82c70584148806282c3018c1ab80790066056e13386050ae9018e01983ff0a06018a044c5d10112102c0ad413388da3b2207fc13314c21424524406380c603fc98e835f0066272c0b1950480c700cc0318161009e15cca07943b06b653947a0416181fe4ae4031803301fe16c42db83ff03a6034c094811d02c21e440f080a31bb6097c7828e0305590bae8bc9391267505861ff85b70b62074c34e931880c743d430f803307fe058475e80ff04c6078437d86090cd6225c12f826705f6056c20d849b0946123c02383170b6219ac17d862b112e182429980d31d1a0b9c17583552a2218e420b941100c50c5e121956921210bae5218a35147a28e487d8a3a82c3503c0b085730065058601980ff239e0bac9d5833f2962503c07f803307fe096c0b0860f12161f0c42542eb867e19ac44b90d081ff00cc2d880fe83c33814160412da42e488a07fc033025a0d641af80ff22ee45f41608bd703c1084650f8c0f17522efc60b8c070fce2a620f0c12d1ae906d688a8e4d08de44a2096c03301fe04b4027825f085615cc0ad940f28760b02096c1b5025a00cc8338160836b04b401983ff0b6e03fc0e986570c3e16ac069811d03c2118436b8e8d0369078601983ff0c36187c069812d0ade16dc07f85ab0cae074c9d58ebd03c2118c8c1951102ca10020f0ce8d083612a48c195110801074e36381f908720fea096c033088604b407f866b02c2013c9e4825f0b6e10ac299815b031a06ee2d581b59c0a0d8a0b0c3ff01a604a412f81b5135205820dac14d0c4105864e3815a825b00cc07f812d009e097c30f842b08660bac0ad80b30b56381422e818d06c504b6303862101fe058412f803301a604a41aa811d025a06d432e8e8d2822229475941b58c0e16ac3218e8d0dc2181470285b706c5058607f8033277a0584027825f0856056a0b0c03301fe4ef42388621006603fc069812904be181c1aa811d02c2197432a86e1256602943024161a3de0bc419880a5132103fe01985b10066098c1ac83430dbe45f41ff947501fe0b441d294fb0ce20fca07fc3ff064a03fa0adc80708a9) (ReplayFast.packedGroup 6 0x117c7c441658c4a41b40a8415d805e03ac009807903b214ca07cc32b03b100b603c801304ee00b206acd1b1a4629145a38bde814320943c0828f00ce1a4407c406797b209bc5cc402d805e0e14016835d07d60e441c980131b86019c335863f0e0501ee03d896880cf370c1a28fed00ce1024963940b017a052ca11402d805e0fac03c83910726004c01688b5014205940c140a18722004c1c98079005a145c1c280671b6d017e6f78e371c8e371c7108e0b1c0203540d7805e80cf3fb40a8862680a73bcc1448ee2809f04a447f402f857e0284027835706a201e41c88393070a004c2bb806704ce097c2db84250b660a1c338918304fa117c0ae81df031a39348698f3f212e4484894802f0516136c3b980530c5e2d845a989fb14ea1514ac6415d8da22534267877b03c645c43104067857e013c1ab835100f20e441c2801307be099c12f8263050e1e0c72690d31e7e40f484b802f02ba0a2c16e8c8700cd0afe0098079009e09de1a8861b04b31b849208af0836f487c2c640b58c121fb2004d0d31fd242bc8838f3f00123b4a050c0b5014206dc00940a1802602d40508e72819b2d443468b5e814302d4027801306a2099c03c825f050e02840668259105e13c473240cd8b6218249a086e08143004c03c804f06a2099c12f826301420a1c05a83930cd609dc06640f981f230ca13bc66b04b314c40ec41f98c1e07a20e9c44b1ba502d6027835100f20e4400981d303f202d41f68671230620b4133825f0da20a1c13b40b5872209640fc81d3009e0d5c009826704c60afc29982c3016a06d2161cf0103e90afe36883f90d9613c42de86ff289653b41e492eb00d10a3612f82878c0e07a213bc6b90e050966009854d009e0d442e2804f00260d5c9a142558c361b820fcc04f06a2004c30d81f9289216f20fcc04f0c360d446f28012837f1e344b4846b1cae399c0df81af1dd1074e0e9804f06a207e413392d1257107e60e9804f06a201e41c9801304ce097c30481e90cd6524c2de41e99e86245c01541d3809e0d44009854d038b182437041c39cc6397c79241bf9df211ac77d404f809e16cc0df81c306ba1b7431141c3809e004c0db8013009e06fc1c883f9248e255431285b10a2d06fe027839107260e1400981bf0cd6070c1ae8dc30c7e013c417801283870e440278013070a06fc2d883930cd6181c28b8626837f3fb40a886270b62145c1ae8dc308ea454436641b787da4b0a0b0d1612a9214da027c07907220e4c009804f0b6e22d40b0818384d210a421a880700560d7407d89551e8505861c88079070a004c7f681510c4e10a421a880700560d742ac80fb05d9054636d86dd0c1625541ae88bd2af9045e26786d108ea1b32078c0f10a0e143c5b440f1971214245b240e39d42116437f8946809f013c1ae8343068a4d2c1c88393070a004c0788671230649e413e942309f216fc0f3877f27c60ab474f8b0316262c2c58d80e3161103c6009838507260e44027835d068a0fe436f83ed243e27aca11850509f216fc50689f513fa28144fd80e38dce46f2027c04f0722460c41681c3070a19c407188b50a2e09f427c93e32a0a0abc74f8b0d16262c2c9e78b0881c70d4c03c80130a9a25e409483c6819b03b40ec404f87f2013c1c88517248e004c02bc9550c4d013e009854d07f2491c1a989550dc100b62b981d2802700b40198013023e26ca009c013005a00cc1af915d07f608649c34013805a00cc1c89539136601d403b83152696004c10e80e30063432c1fc402d888600cc2dd802d006243d2016c03300ae16e40168031019a013c0c185b5016a098c1c28357060a07d2066c03121ea00cc2da80330306015c2dc919322ee053c01891a9005a06ac1ef8533019a4f240c689111f3e44840b0857916a9033601980570b7245dc8d48031019a0d7426f88bf08123302066c5b9024a0d4c9684031806616ec0188033005a16e40c185b50a6603c406680ff21dd03c6018803300ae187c1af85b92326060c8bb814f038a5442018c0330b7600c206cce25219a11b48634037806e0b0c938873304b1019606c81bc8063015c0168033030616e43359193006203340198183070a053c03c806502a103360fa8a45146e033451c40658b5e06fa018c03303060e1401685b900ae464c0a785b50a66187c03c81ab0b5e07a49a580310a0a01941f881c727c500c61ef80ff1c8e3e6482f8f39006203c408b87430e8a1db43938e6b297e40d41f890cc80cb464c0a791a90cd618ac30f841d0a0a083c1f8821d038e07e485282b31d3e019437a83691841019640f87dd036e095403284f92ad217b212ac99b160507e617d86ad04ed07a6019802d0b72015c2d791930cd601e40dfc12506a63a4c34c414d8c0e053202bc1bf00ae43d401985bb0066015c03c81f906ae060c0f4802d0b6a0dd20fcc62512321834305805a83d300b401981b506324a5401385b50a35015e019818300ae06fe8bb82632755060e1c882192ae5015e01985bb0306015a031ce3321de415c8508ec120fa0afc12a4057806616e402b80631d7a362401690e11c663e0422090ef03ea0ccc0ac8c370de25444a3b881f03861f747609363097e344a0c1c06300ae3cb2031c0330b76018a0a8c505041e0fb410e86b712361c0a031c063005a19ac03c80330b6a36dc131826704be)) (q (ReplayFast.packedGroup 6 0x60400986df0dba0d141a084df06aa4f2c06482670c3e1b5c084945d092e060c71d815e83070adc451870082bf1b7426f861f28ba126c36f93cb23de485c0a892b30442057c0638a870d162b3a0c0c01306b21b7c1a2866f279505961aa886d10d2038e08c957c80c716dc018c0010df6004c031833f2962503c8bb800100624b54071816516b6502c4db833d22e10596009800100c6503ca58803101c6459c09bc33f136e0cf415e40e3867e379408e87ac8063018ca58940f22ee0004009813716b6038c018853300c645dc0098137281e19ac0c6811d12b6098c4e581ba826f004c03194b1281e00048b380e3067e3de2071c12b003e060a031c0010df6018c01880011771018e071813700620004031835f28760d6c8f786df0dba0d141a1822b02ca193c26f82f509f606040c28285088d0596000835f06b61b7c0098345068608ac8f7826704c64ef475092b304420612031c1370062004c303806300960d5412f8263277a07a2031c013026e00041ac86df04ee45f4071803100c604840b28459294a201c6c482c082cb04dc009800106b21b7c13b86070caa087c1ac86df03320fda031c34322fa14cc28b92a5039a0114a228f2d00c5038e018800101c619ac0b2835f28760d6c464834503bd059601880e30cd604dc00080130252047402893bd108e05941aa8bd7052105963358051277a09641ac40e3800204dc826803102ca0d7c1ad834501c6220c9de81de81c70d6c1af801307fe220c13393bd1d42038c95980e707ed0596000801302523a940b283551ef1059600083590686004c0b2845911920d2a0b2c11d00260ffc75d4137806214cc000816506be04dc335878320fe08740664137800205941ad86df06be098c0f0813726b6222a09bc013000205941ad86dd06be00c409b834506861b7c115826704c60784403845903f2187ca2e901d0a663a8427b82450442229a122c3f301da05ec18092c48457000400993cb08b2073413381e100550596018800102ca19ac02881e1006204dc0b28001048a04841158355023218d4009422b8cd60004009917d06b2232436f86dd100e1894204822a848b19ac29985172abe06d4140907f01990596000801302ca0464090824506aa09f47028263058109f63238868848b04848be83590686091441b808701060b3c160424586b21b7c009845904570fec10fd2030b15066637f858682cb004c09b80310a2e181c4db804b1b6e0592071c807068a48ec07141378062000409b835f04c6066210ec0f121dd07e622c84de833300041ad834506be07840cc866b03bf519c36b4199800206620d7c4590dad06661ad834506be004c1ff82670dae0fd403880e31e6e0fea09bc3ff0002066409b8355068604741ff803100260d2c0d7866b03be102414841df823a3aea0d7c54d1ead04de000835904c604da0ccc0a5015e08ac1fd413780020d6408e80130a9a07841c0403180620c9c9d5813683070cfc26c415d82ba0d6c36f858682bb480c2c641518cda19520a2c5d11c4504de01881338656004c19381e103b100c6009803107fe04cca58833f25a2419cab7413380020fec0188221002604cca7281d882670fec11083f503ca004c7028341078a50ec8be8119240604cc09b84570dad04de2c68ea909fa176c78a93191bfd04ce94993f30b1900c600083f507f6079411580a5043e00041fa83fb03ca08ac052801300ca00c42e88133026e0d6a099c5170a9a0474abe8e9d05d900c6009800107ea0fec0f2867100ca460c416877f048a50440184065a4061fa2018c0692a363cb4468400982663b3a000c0010b76004c1c8807900020024018814507e20e142dc919303064d2c1ae8dc31c460124a3885af035247ac0f694228063004c1c980790002002407c80650b6a00c2032c2631b6e3c32018c013072601e4000800907e203e401883eb00ca05440adc6dd06a2189a0a8c35d246e097c1668287035219ac4aa862080cb0d04a9981bd00ca07e4ad44031823604941ab8db71101002600480790026060c004800100f20e441c280130b72464c0a2934b06ba370c2048e23009200c493c94232816004c1c880010b720e1403c8009028a0d748c9934b1b86388c0248031043a0fb4107845b1cb505162dc9193024a0d4c2e394a4801300042da81510002051403c839107260e14009853302b60d44133825f04c60a1c33581b5257207d416181bd05660fb410e8f3f1c9a027c0ac88b70011056e000839302a205146db891882a3000403c811b024a0d5c4238626828b01e400985b502b622bc0ec835106ae098c10e82590c362554368899f035100be2d793d4805b455401393ca800300bc1f583f100f20e441c28013005a05740a284cf099216dc13584250b6616b421a88c7068a0a1c0a8835704c606bc0c6800103be3a5a000c5592636066476691170b1a4614000933a828b0574016802f07d601e4009826b084a16b495c86290c42156490b89551bbe051426b88550e0509de178839c83bf50dc5a4858c835f1024944845f0d92447a0aec15d005a01e41c88385002605440c1c3510c3a096206ac0d515a505463118eab02a10576016815d036a004c03c8385072205941ab8263005e0fc407c82c282bb004c03c8385072200b40b2835104be099c1438263257200bc0ae858125de188428f892f0c16) (q (ReplayFast.packedGroup 6 0x9d21f7c60f0d564a6c32a84130abd0fb61138dd6879733b463f8a31158a33ecad38d00878b3dc4a5b43c383fe2aca1dfc1350c4d0ee6572936315d104266878b0114d607ec08443a58dba201c21a8626842b08545e9439d85e2121c143410d83da07ac0864397a1461ae21c2ccbb1a020edc6334089a5c20222143c69d050e54c21bbccc315f63664ad28c6e86eb055c34143698d0619f4359938c86bf0df41a4d21b0e090ce64e88895126e23e44c7893113710cce4de840b25310cc654e83b71555041608289bb0d050cae0fc8de5064b557c0f441379da204dc06042159752085460b431597a62b1c6188ce119ee320467e89071a190c269688872860b4ed442342f58b3a145c2308e8c859b4b0416642f1a29247dc38142ed87ba240206ace8d01a90b666648a6b1a1e31d46c887d71b55023e156919d011d0b3e8ce880d0e05024618d8090859b487c38241ed877e0e5a0f5c1a503d607b438242c3a33a0be41ee80292b750afe348868f1ab90af69ec802a856f10f4022953485230604341867f002e26ea147c703050f4ab438040ff81fe0ce213ec1bb1bc904d6207813484ef1b7c23e840b0b521294a6280bd2aa509d6082808701461abc015426d8b361c02134c3d70f75092e34e85270a3254c4a698700848b179c93942418bce236a11cc0a302ca1b84014917282cb028c015841902c90866100821884573dfc854819f1045089e3558eeb2aba1c0a110c5dd00d238e4aa940a78a9a0d4c08e8129014d087e34e826d0e01078665281e10ac9087652b956d14a508660fd8a90842b2efc50f87d7180d0816100806083f3139c12581e9a0d6056481241619466058456341c39bf61f44237874682b302ec1578f08801f070c007815905b107865598ca5022628a2004c0091b8d06ee21b8f40835f4b548bd8d4c835307041d741998dbe1252038c6151bee01c20c2c1c905a9060e7068eb6830353ac168417b90ea21ba0b2c683040a19f2069d505102211f2044c35b0dba1b7c069808908f905860fe81fb1a0501960f18064822f0d044038df7022d057ea1b9281075d057645384ef092e135a0a8c615114e0516358849f0cf904de358930282671774a73834929da128c33b885e825b287454b8bbd17f63054ad38c0c822f1b740388806821335f45358b011b3e46e466440919afa31d45808d9f1cb23322038c49b0d0500c65808d7d1b3e332453595a71b5500060008031072254e4a3989b31ff100c6048800080274b542c54001800245dc13193ab000300c4000801300e2098ca868d89276a191c9f08dc108124f2a07ccdc104b609846dd40718062000400981e11c52078401880011016182c009864700e2038e1a086e080e301c400086fa80e3078401880011016004c32380e3043201c2071c00107f6078401880011016005c01380130c8e038c13580f9023e4f840bd82cd035103e6000801300e301c45dc40e383c200c4000880b0026191c071835f0cd601c40bd92530351038e0f080310002202c0098647023e19ac038c0271ead00c60188001002601c4a0794b101c6221c19f85b110460cf42ac858b026e3842071c0710062000407c82250b62038a07cc0710062000400985b12946038e19f94b1281e45dc4db833d06fe181c9d4407180620004009807101c605441fd822703b1038e099807181f2098c07c80310002004c37d81e101c6221c1fa83fb044e0854032811728760d6c36f86dd0b52162ca61814500e24dfc42993750b66099c80e85371d42042208bc0010062038c44383fb042a019411381e101f2004c37d8355009604b403885b3051a19ac2d8812b0a2e009c95c85a90956058437d81098cd641fc0da88d081c700c400081091cda0784084911f00020d6c1a286dd0dbe03e4a1d938f0062004c07182f3066216a4054882f0ba616cc0a5858f22aa1a0c0d786b8821303e40f080310002004c1aa804b223e16c42d98647051a042408c838082131bec33585172572399207cc03101f2000400985b1039a4ed441d40f983c200041ac86dd06be00c400985b11076094c6ba40e380624b0c009403180021bec0184063964a29bc5938b2313ea569c58e4031806245dc13193ab006300c407180f902a2004c031811700020fec084935d03b214a406d84d68213004c01880e3000203e41fa8151021237a207cc13301c7018c018800101c6054407c815f02ba0d6c36e81450cd618820afc4ed04e90576000815d00964d740a8815f0812117c12f8263106e13020afc00109ae098c096415d8cd6054400083590dba051431040f981c6054403180010026116407c835f06b60d1436b4151810e020c70282d3058103e6009806301f2012c1aa828c81c7018c01880010de6271c071835f06b6485c1a2814509ae104436b40e3938e018c000801301c603e60008359028a09a2031c0310002004c4e3806301f20fec1fa815d02131bfc4848e8881f3271c03180f90025038e1aa864707021b8407d895480c7271c031866b00620004071810906b5038e4e380630cd600c4000801304d6191c0714109868a09aa031c01300c60004084815f06b60d64025807102ca0094aaf824102a2194436186a51145057e00986df068a4f2c0af822103b1057e26f86dd07f60fdc36182388213004c0188001030204241ad804b04be0592084c0010062) (ReplayFast.packedGroup 6 0x244c53182bf263a541423d842d08fe107437a881f0fba15ac26c80e907e20faca22805f00a608743468a4689b32d8c3468b76898b011c1ab831d0002394421795051dd90c76161804706ae0e6409184c509b200d426d85ad02da0c7226dc04706ae0e6409184c50942136630480852a0a132475744c58896541498e866b085a0c5c19780e907390b0e02383570b660b0c00095590b62167424a84c1983e5654295866512f9125630482532a090b0e2d985a9092a0b0c250c03521b512560238399024604641ab844b08c316a422bc609026a5412023c04706b5092e3c1845704950e3e1c78c6288af00d4230907d186209bc68444098cd60cbc03f90d283ab2694347868d17362ebc0ea8bc2873b102458c869116d1092e125803517222d3c5c68b81165a2c6c59e8b790c021ba419d8e2f20ca1b62125c609049509b624a8b4e84231a741364085873a4ad2023c2110b5a021410885a9008e115c2d5840121b511264238dca88031a74304909126761004250844889572b1c54c8307095512e66348da5215a32f225ac035093f2e443458b1a88e32c6c3488b6a88af0e4401a869d0c12424499d84a10b561004224c0ab1bb653c4332853488034e34a1482ac808f02141c8844b042216b402341718cd64c72023c2bf010a084422485ab07220cbc023817108e2093c2008ac50d1e2a12200cc430de220943c0881f0f46115c2004471a63a0c5c074417194fa1a3c5364047810a08442d48047089103a6a82847f09f1011e02389cb0c1203a4310931d084e0da436b859f250605bc17440e982e2182423d950506d212842cf853901d20ba20b8c9cb0c123c3ca8283692966128c2cf86d7250605c424244498c120844335931d06d216ac4c242978bce1c02122c69d1ec21b24a1f920501d64de41224211842202141c88449093e00d414b85b709620c762308cfd1862342467b8c811a06334c18e8d0c88c3118418a830708e212aa258c66523f6148a255cab5154e3b7c57f44718d1611c46634315970a2e2c5c085c109290a5e0428211093e0e4401a831508c2156c255829715b61a2457f4297806a0a5a255cc9b0d12331a14bc30708e20a5c38f8689189111c62388c72893f0e4434e83f50c124c74a8290912676453c6ed86cd273e0ab490292e5004a054c0be44498b66112224ec471198d12565c28b7914fe2cb42ea8b3c88930214108844907220b0c86d4491987a31246318c73090f108c6d644719b3a10946d7446f8a561994368905123f64814a7a928c88c3117458d4449872200d42d982c38d3a4cec8488609058649cca628627271a17d46ed440d8616343a108c08507220d74224840d0b6e0844048c4611b3e02448938daa88c31184231c68f17a5118622d868f08bb2ea460e8bbf153210946074211849e00d4621860906d2123c378881f0f5e0844834868f19ea34048998cfa8423310c37888290f6e20943c0881f0f5e0844200845d08c20e140ff9133246630121c2cc15070a4692230cc61181a461c6cb445d96fe2e0c8998b888423310c378881f0f461f743d7868f086e310c22e83fb246a07fc1088bf517422edc4b0890288bb2c4c5888b0f12f62c12206c40d057d116e3478b1a88ab0c4c867440d872200d4621860906d2123c22a840b8de2207c3d187af08ae102c348840d182a2f440ff8a9688af1a3c3468bc317362ebc5f18be115122584ab644558c120da444b84552572519c34b94271379115630f9498889302141c88449089700d46ac444986ba16cc304844784660da2222c5b3057d10e66b48c531aee2de46538425831642b2200caa515f22a5c8c38a7c86c305e41b041b39e9236a2042c08506b504361168ec120fa3c8480b89f903662a6c13789ec810b0214086835d080202141cc80818002565412f82670b5a21ec332920923f620fc9468425183210cc05d85e10e0e02042d3443390421d4436544258d3a106a200c085021a10043c443f98ce20fe2200c35d03c3099c12f80c78c120f82042c0850022020c05280af050a232411492090732373c0638842821b0d6c1ae810d03c20e64000959504ce199490491fb08020fd436744018732000433291fb0a564a32108cb9f04de30220f0c10d06b60e641ae843308020784018868f042107861cc800104ce16f421c8131825a310c378881f103a1f743d7879903c2123c94c8445133a1f740988424888b1a2c57e41318f5e1f7474081311add10e621c844198861bc440f87dd0e5a302c343868f120607440898a948873310c378881f0f5e10b494c848f29661314266848524ce482405481a505d21a3c21bca91151a44cc54744338b66307c1ad83990b660d7412f841b0d664e34215c9bd08324a62097c26f025e1c4a15fc2bf17de1a3461141e183c2294c52e8a291f1a27c20f0cc43084a07846b08e8115cd07862a481e10b32062c53e8aa51e762be2212cd831ace2244576441ba1224e349c7919d01561c1c8a983f8882f2ef43468bae83bf30343468be4821b0d6c1cc800106ba105c12f82670cca181408681de882f105c77641058146041220bc35b0732000444b842f0ae910362058691180a303424e8c148817353c6a491331a891026347868d16151006187938c87eb18241fa43fb86263ea21fbc72516ed0fd610f824b84963c146ed938c833b0f5c0ce43f38d56))))) (q (q (q (ReplayFast.packedGroup 6 0x5241dd84771b01052614d8e8f06d5021662182630b521bc440f88250fba2014042814908ee0eec6544149994a309494b8ca0810b328c23b8cae80c7011c11c804700be00040e7800504ae05242d6827718861bc440f8263048210b40318627067617fc042824b2ae109de59d86871671095e2d9804702934f7c0a4424b8a864f020a4cb670d1a2e3a042cb7516de2dcc5b685491db9017e0e78047000a00d4125805f010a05246298c5d185231a45538c3104ae16b41c74149800a011c0e7824b00be00d404282570b5a0584131821d09621c5c064810f024204640bb86d5029221cc3ed87e32792133c26a92190f6e4f8c7fb83770f163234137806a84af098ca14945905021be427c832929d24bfc9aa8938810b00d45c88b4f062a16b4274405f8b6616a401a805f1b0a058412b808504c60874a14942f0d7e0a0413b8c2909222a9a13bc27705220a7c57d8d99090e34c214fc33b0c0255c4401879b0fde3a1467e88fb158d0a466618cb3196e32341378493084610fc84193c9211109de64d8adb1aae33842128d4a84af00d45c88b8d165a2cf453f8b4f170a180419d818b0719092e02381cf000a00d410e947904834ed438b8121023221ccad5826a84732e443438b92844b00d4a3c421d873207320e7c0d1000906861408783208d05460009319011214bc0e7932081a34ed444180f501a2098c01983991ebd011e002804702a20684202821c81130224000421d8d3a098c304933b2aae3abc019815d269d06860028151276a098c30481992a0a4c743358431084e060440382a307c10546023800502a206840ddc1990b7906860a88047000a1a742de826326761324a82419984c656b4a82417fa76a098c3049505263a0a4433582a30f8e10c429084270732046443f416185fa33ba00ec001044a00741c88887079e0f442cb86370bae17f20aec6dd050e0a7c7824151800a16cc02393b504c61824a828291053e0a8c0a8800108621484213839104a621fa0a8c263263a54149da8151068a0a1c0a9c7c70cd50546131934f06b20e6408c8460808f011c002410d821a32f2098c1ff0f41045e0ff8160821b340c6ca8b8b15ea062c25c4091aa621a74044c3cf07a2147498c404781ea034413180330732011c1ac405f80be31743748c6e80bf1bac3768d8a800b00141a2834300be00041608de10f8e02441a882670dae222c1e783d1011216cc2d68117048202b404d815c8113017c1608005000202246f08c1e81130244002835106aa017c160888b1dae0f441e783450dae000436e836902a2424425186ff021a02242de410d858218dc12b4091800a0d1402f800106860b043e3935480bf001402f809106a2099c2d9810d006a16dc6ac85ad049504364e5811681230d141a186dd0c4e10d4214880722f602bc2d985ad1219017e00286df25fa0d1402f8131203a024401a844b033216f4086815324d62522086c35506a204346f08e1d123a225449b954b097504360bf810c83330d1436e85ab11660ce480386d7037606640d093690e010246098805f000a0d1436e836713960da436b848f094608740488c43081508760028131042b0d541a880888263001406384a081a700d415f40c7868a0d0c36e86df06ce4c74a8280d3086219aa02fc4a100be00142d486dd06ce0da42d882bf188608741ce405f800a128436e82772a09011e4e581bb2a09001602f800500020d6406380470b5a02061fa84b0808f031c002805f008e0d641608131042a012c00084010b7a046404040c7818e0854023805f021e16b411c8d5918860e821fccc0b12061cb21d0cc0b24521cb211cc5ad06b2012c30493d90471031e023805f000a0d6402583a1183e0d6412f82c1018d0e8610a81310b790856002805f06b2011c08e804b0582097c4238942800b0854002813107420fe42d684a0829300d46188d0919ee320467781491a19100612f844887f3122c20043a18b5a0e8415f42e185020c5c17043a18b5a310c1ce81d50406268a198c69119bd080e0ea86f1103a20a43cc87b7050648cc8d283850d22080a16cc22d13f20e847a942158b560012101c1ff0661001610a82030262017c02382d9000a0c7601a84b5010a1a2c1614085806a31cc686849d15fd0016304869d010a0fd4a8282451e0a130c6ed86cd055a48148d692e5000a557a16cc1310b7a085610185b7043e1282101c31d00be011c10a8121023208e401a82028473272c11c421582620fe410a868f05b10fe6023831d0b3a45cc0e2803487e3129499d431d8b6e011c02f8bb9085e04742508609139654141b484190dad04c602f804702620b041ac804b04be0fc42d4831c87e3000408c8225003a221c2248735079e0f4488f94f4863b011c098800100be0d6412f85b10b6616742608609083626ec1b441318b6604c425042fd88722b92098c5a902610b0e22e8bd2826304c40238119139604840918238843b0874378881d0f320754141cbd1177a306c7428ba6843b123c378881f0f5e07543488d491a822b647c68c98826316cc250860900be011c1ac804b0b6226da046c78b05060bf41fc407984de124c0468ea280bf011c1ab82c3063a01e40009559098a017caca816d0cca47ec2de883f129210ca02fd55f00be0acc6ac8c1f0b5a1104098405faabe0a040008357295a043ca82804d085a) (ReplayFast.packedGroup 6 0x1a8c9ce85e500c2008400081d90ea2197c97a4021800a00340128de90bca16fc351879f00420e641ee955d01560bcc17c820b006a09b4086902d00ee5042086c005001a00949ce80210b790096006802529ca0094000800d000a017eaca81d8804b0084032803502c204b42d9822d021a009410e8035073207ac25a805f095500961cc8c8114562ad401281ff02260a04aaf8ef4825b00842de8065000a0034010882f2586174c4188e8b0152128408b89670d8a17f208bcdeb0619019600682872a621a7417c9090804300342d880610b560082030c011014a02bc0588285139a5394aa59209006a0e641ee8959126e2474450886a8043001403085b70041017e11681171f56062c6ce868b181d00966408cc3167a30a455a81ff1e6500860028399001a008401284a080630924186402580a2362430c827c8043087c14395310d3a017a006c00d000200947c28025001a001446480310722222c1e7800107a214542d6842d004201946ba8267106e182c9228411092e495c049c06d090900c600680051192005401285b70b5a0084032830d012600c437a881f0fba04f4099868b025904ce13181cd02920b42049c3df02661a1c04941338b6e04cc343868f0dea207c3ee817f15c62a540dc8aea82ff1f740bf81b31436296c0dcc263077506ce3ee876302263a041fc8d9304c607f4824947482ff35b46b28bf914a21d94087871682671a1c5138cb5194632fc2e78ab080cb00340008025085a16b400288c9002a16dc30481bb2a0a01c4133880704b100960068001000a009401083371192018403280730b790086010834304be0184aac88b480e715542ee94e70e0a0c0435c937f09ee4e52032c0010c1216f42aa85dd0dc21c141a18345074e04cc3e382672a090186000854d07fe4d14094811d089a0f1a012d2c3002a4ed470e4015a5860f4441783010002174c31b8e730bfa191c41d80650b1100360128015001a31d46648b011a1e16cc6d58131031616b46cf400d800a003401285b70c0e005401a86ab044e56048488dd70caa06cc37a82f907ba207c05487dd066a06e49c694c72a0a14fc20e915b0ac613e45bb4025801a001411286070d56089c99d80250ca900560398015001a05fc7c285b30d0e0184663417f80e651e400ac00d0c0e01cc00286ab044e3b84848933b0caa00940d982f907ba02a419a81b9002a116a039c00d000a00d430786ab044e195476d9091267600940bf81b305f20f74054833503720056156938d002a01cc27c41b984c6189c26593e28367116435586850c1e23cc2c186e110be099c1d2417f806a1aac848860f044e195499d80250b5a0a540bf8b1f165e1b9c19d89a1261d05fe355882f1dc2424499d8295272600942d6817f164e2c9458e8a6f1642062c2878e27021e1a3c38b8b0282ff1b9c378881f104e1e8c3fe9135166e29c459881ff1f8d009622c86ab29090036006802500670444120821c804b009401994788223098c07a866b04b900ce0068005044205fa012c035001a06640028221006a05fc006c44b004a0034019831b1b6231d46648b931a1e3734a234033801a116c15f868f0b5a0b0a006c1110b5a00940068033036606e46838ced185e33ec5628c7f23ba062c19d881f0f461ebc1d19305052a123c94c41b9837231b45d38aa518ce1b8c1838fe083731b9c378881d10521e643db8283070a469491983b7078506ce0448004822300940068033022a04444d14115974e1a4462341118dce080a019cb4d16762e24595877714f9003600282210366009401980050aee1a3c2db800d17422e8c5cb8a8103fe1b8c1fd400d8dce44e440f881d10521f743d787990f6e06e45d58bc917962f145e688cd150a0cec0c595a70a86240c1379305102604540888407001906e618983e907c60edc5db81ff150506ce0ea8033804a1a3c01940898a9a18244e5827d0dc20854a824033960e29b45818b050eee2c4a012c445000a4b0c1da8033073e00942d980638de2207441487990f6e0a0c8d28330806700942d981d4804b16cc1ce4005800a00940198de90f3e1a8c0f9805f07ba5394031405f81560c8417c896705a6134c3664033804a00140dc80890066017c012800514b2098c0468ed902a210740d98d911afa343c18d8dcd1d9646520d9c1cf0d0e01866398d0d1b5234d40d983b70a1e01820e7ccc90d0e331a0dcc08d0001022600280890b6651e4019c005004a29640468033006a054635582fb062e3e7209ecd791b363c7c481408d8cb62962044c5b30c1e1aac77595810b521c0c27a813c80bf0344012c005004a0004160805f1bd21e7c351865f03e6114a02fc025000200147c28c1f004a000400286ab008f424499d865b048653e2012c005004a1e7c70e8840804b112c002860f0d56089c1f686550cb60bea00ec60f29aa023c15394c7004a157a002c00500be011c00e4063811205441c89514808f0c9c00082632b2a19949f195bd0c510076031801d008e16cca3c401d803a018e031805f0002073c023800504c614841c8808d118e51d493f84f902930c7c042c3eb120100760028047039e017c03188c9003a02142d98c4304c616a40a4876903721bc440f87dd08ee0eec62a41b984c61bc440f88250fba201423b83bb1afe4a5c6c1414984c6310c0dc86f10676207c40e87dd0f32)) (q (ReplayFast.packedGroup 6 0x98c18283be80bf098c4398305084e02da028c005000e00761a0934e800f01540038123000a0d042738051003a07a411e9428803b00141a0800709ce0154090811900a2381434e82ab014600740154007800e017c2de400780fa0314002934b203a014402a800721b5021660e826f1751001e002808526961e0c702869d212239c4aaa853104461b2405a861f075211bc99d917901922b4c553800715f503260df876b187a09bc6984085a6960d04042919101920eb478483d50fee44f406340c9a696381411e918f055e02ac354846f0e761b342fd80b480bf01f4002834100be481406580c90765001e13780068197001402885b100be4814a1f85e7269608f4201911680bf001403e834100be0ecc78480c98346009c4de90da814346941f28a9903fe305a02fc00500a216c49a5823d00be0abc05580bf0d52542ca1a405f800a4d2c02f8f6080fb0314002934b203a1e0c127943b00a20154702803518861a7484882a900fa16f404283031ce255549cf8531016a1b241da83a90c3e0324378881f0fba11bc17580a1156e2aec55e91fd1571032638c86f0814306fc3b589690516028203ec051006a01f400240c5818a11c2063c2550da10316002805100aa00d4621869d00fa16f40429091018a2d043488b06818b0c0ca1d934b055255549cf86f110521edc8e480b58e923dd40be40858d3a1b346f1851f0bea4244134927280fb16c4122934b00bf225c30f857480a3001402a8051057e0d04273824314c6048408c8123021e0cbc7028035055600ac1fe839d016a0d5c87a824f065e0554335861f08ce017c03e89a280bf310c378881f104a1f743c080c500be04549b180851809031618990b51d620a4c062868d0cd102d670281190242028c8be81770f2619ac213862680e32c3c9b18b0c80a3307c02880710b790146304800506820142042c691230e3552033c313246a1a3c22a90c9052611b4033407180e218243108055000a0d0470285b101224d040ab81351da219f408586b1075e247c1eb86ff01090246002860901c501c6002934b0682186c12f86e100e2056489e919080e3001470283412a664d2c12f861b0dc20244a1d86050c3e19ac02a80710b7901f6347868d178501c6038807d02f902469b59419075d021631b85fc80fb01b424081830bfa005c2eb909105520302038c21304460d848aa80b480cb0ebc031cf270e090186304869d04664cea02ac005073245f41318005073245f41a0943b09ce08f402581e90c1226dc028c8970dc100ee01d824b23c500ee53b89ff2a522d0a014c6090dae031c37040178d661ac4060400d86863d2a002c0050b5e00142dd8005002e00340148001276a543413182070a42023401d4029800a005c0068001276a02341708050801b003486d821f001a0afa012c25906b9003600285bb002e0004002800d011a196c16080250412307a006c01700020014464800d0052543413182070a4200ee13281c9030a4f8c18780848053003400280171192307c012c0012b2a19946f091fb102a48dc2198401013e083c08d8190801b00340028017119216e4000846705c20144012802900aa017c03081150076306c3488d5480770cec373805f04de477440f8825103a209c3ee87af0f021e643fe836b292a00ec3488c0d182a150c4818563077612dc25e824f0b3206242f9403b8fba1b9c6a4898901ee150c481841f2ae200ec30140618d1e269434686e31736235446c8be5067609bc89c8543103e20748f187dd2ae21e642b1836b007603dc301405f80be35043488bfa80bf1a3c3468be080ab000401284170d221a3c64c40518c12000404880212a1a098c103950506a609343e3402980020e74012c665046d005e0128005002e047c014934f04c60d0c0ae80cb1e1a0b4419086c3051d00a600280250b76087c06b90da804b00142dd802500a2181c014947880a300142dd8025000a005c08f82bf269e098c10386dd016d009600285bb004900b66768d0119ea01542a54025806a009430780298d56089c0ee8654804b001400b811f006a0094014839d03aa268a014c005002e047c01a8025073a075408a86e700c60edc64c869117790096131820702e1005e0028399004a16ec00b80d71092202c01490db29be098c7724025800a16ec002801701ae51e200bc005002e16ec03e4017802e0e6400280250c1e1aac11386550d0a11644054025800a005c1cc86091396191c010880b00a200b423e40178732001400b85bb139a1a7410f80f902ba185400ec4190cf9005e00285b90732005c30786ab044e375c342865505f6113c07c801c802f001400b85bb004901460cc80711015005e002800d0732068430489cb0042202c1978029004e005c0a29411029e49fc03a920921ea109c05580a901ca11e415685e70b4500961cc839d004314843358050801b16d4002c005001a008402f82210049017ea7094e503b20e4405489c4804b0034239800d00ca00942588065000a0084012800d063a538406493b50e2e098c09081191efa21cc26a8e8305ae1d542c64025801a001401085690b7a019401a800d000a00842b4854d02464bf401280af01620a14aa58937123a22541ee84ba804b001401081232686218c30e827c8043003400280211cba009402f8000804b00141108021800a0034a7080251bd2) (q (ReplayFast.packedGroup 6 0x18e0028341000e131c15580611c0a024436d8845024254ca030c00506823814030854707660e648be943b0096139c07e89130a9e0e02030c007000a0d0402f8399231a0f241d58f6280bf0d04702917d2876012c11e886d0dc20e043048974807b001c00283411c0a4b0c2e983d7007a017c39085a900aa15fc1d985d3258620bc15282a100c24dfc96a8e650c8a2112030c5cd0b0d017e01e8007000a381400a85b1043900f600380051c0a005441783410b5200f42b4869d07320caca1d403d800a001c96183d70ba60d0401e83b300ab44f47ba8588807b001400392c307ae0d049b88e05002a174c41783a9101a1b8401e8055254218dc09b87b90bfa4644228816f22f9015600380051c0a0d0400a882f101a1b842d980550d56034a02ac5b30b6219ac9a0403d8732191a003c0050682001c01e83c9032e064c44985b5007b00f4131800526960d04003803d231a0b247028047033a16ac48980451ec6177c2cb82d6808f0d048c6853d204900f6002800707923a52006ca0b0a1a27f2003c0070b5e003201dc6c101da2082006c0070b5a003413184a1000a0d04702800703c20032016c6650a3a4a32006c005000e06741a08e0522fa4d2c1cc817702320484423800d11860adc4398623030200d412182a10fe200ac40887c72792017c2ad84f90f2e1b0c36385df09fd0036002934b22fa0e640908119000e2dec00685ad2852128434e8274801b0014702934b22fa0e640908119108e0d04006844a802f0cbc27c400da63a541418b94c9008e054a003c0050682001c9dc8263001a16ec0309364801b001c2dd80050682001c9dc82630a2600340239364801b00147028341000e48dc00b811b108e003402d93b906ae049c08f82630a26064c01d81bd028a179c94e82bf021e0cbc6218071282243d493f817300ea120423f847921c2405c7c08ec121e643bc8728579097e17ac6a14017800a0d0400393b904c6144c01d81bd008e10ac002800706824ee413182bf000e00141a093b904c650ec1cc800d00760e74197803d000a50ec621803b0de2207c3ee800703560d049dc8263073200342dc81bd0c120e740c7802d00aa005c310841d0d1a0c4202ac32f0cd61884869841d0616158c5e2403d800a310c37888290f6e20943c0881f0f5e098c0de8609068248dc1278e0500aa005c3108427102e0ed40314017a712098c0de860928760d0491b81931c0a187c03383a9002e00f40bc81ca802f005c0be81cb297649ac04f8679004e02b41f840178c12085c1068017028a554499d40678682064c7028749102e4dac0a2820d135a0302031d1a503be0f8c1898c05182a2fb470f84b322650156621853305d619ac03390d3224244a40f7830721da2fb201dc5b5000d00ce08c81210055001e00380050b6e00cc461821c8067001400385b70b660d0403e84e70486043c019803503d20c9411e83bd22fa13540ba8177093e13e4902943f204a179c1d783b500762b1c67b8cfd1a0617044c5403b81421ec43da87dd0ffa25041dc8d691ac616546b84033800a00cc00385b7068201f434e860909c63d1a019c07d000a0d0401980c900a900ce00380330076018c2318d0e80c7001c019803b000a0d0403e84e7016a08f40f482a906ae012c127832f0b66090c14a8e05016e046441b826b0852138c24d866b00c60ed41eb867924d61bfc28a841309ae022c831807f0d7a0314042906e816f0cbca5582d90d7a42e201dc007006601f42db810f188600ec0c786f1103e1f742b28bc50d1e33b201dc00500fa001c019834109ce02d411e81e9188616cc2db82a906ae012c0878e050076046441b826b085219ac03183d70a2a02da031c0630e9101c6378881f0fba01c43478b7712062e0a01dc32f045a4f7485c901700760c4c1e240b59c0a45f41cc8119024209ac42380939d8e19aa03ec093000a50ec1cc8007118601f2049c005000e024c2d9943b07324d2c1a08e051186097c05a906b02b212c40288f75017e0eb41ea894d018e46b48ae817c817f463c98b80bf0d52496205ac69d2a624cec1eb8499052d024e00380330126112a03fc32f14fe2d3c5c08b8b00fe032a049c0070c1202d4310866b000a50ec0498398819707fc7a840c5818a34246878c3119ee33f4681826f0616170483940c58d7a46943c782c681271824a99934b06821b84049913d106a0f5c38240939c0a0d041d983af05520f5c28a80b7004e031499d84992966024c3dc40b784be06bc36b80b709c5031623280b78126005a05ac007000a02d4197934b0a2650ec1cc842d0c3e02dc204909721a6021435e840c816f4d2c70284290dae03bc21693c90c3e1074304825f2a660554289834118861bc484b8f3f2242434c40f82dd0fba02dc1eb86e1227a14fc7f485630eba06c40d68ed320c640f205bc39b1d9a441c7cf836503b60f0497140b58b6e001e00283411c0a001c05b80c509ce0d3414e80cb01a21e7c6f4853d016a16f2068c005000e02dc04e822481970d0470294af023a3aca064c2630c0e03449ec83be818b001400e80b7800e02dc02ac0050682181c02a86e116f63a4c46b950503d102de003807d800a4d2c02ac0050a260d04303825f0dc20144023c6ab1bae011c0a84051a0d6056489e4007800a0154003807d00a102d637f827080fb048c08c87210682) (ReplayFast.packedGroup 6 0x1a01acc1f000e00d430493d8806b001c012812b009a167401a409386920e0a043c0870106029405894e281170cfc16882d50272037419a80bb07b237b2012c00700da0092042c0bb003501b6094811d000a0cfc088830504c603d4439933f0ae100962db85ab000e0474002833f004a1b842a88e93006b006460f40258c12307a00cc9cb0dae5412003c005000e429c0028019067e4d3a00cc025000a503c04289ab0b6601b4002940f006a1b6c00380851e0a00942d9822d13560cfc25885b72a7e00549d2953911de16b401181eb0032141404584d50c3e133c174818d13c1006600c81f1135d022e4d5850507060f6c4a68e8d1476278451e8a45144a1cdc51c4085804a16b4042808b000e00d436d802529aa0014a07801504ce3e14a9c822d067e028408581070a0a217404982e901364e5c056805f2ac24684a9c861f0ead028600380350db6009404294d50b6e001400a826704be3e14a9c833f0abe04d40d3865d05ca02849cb8756814302140458007006a1b6c01294d5000a503c00a8f852a7208b417484d72b6a0064282809393de1a1c4f84085804a16b401a86db004a0104133808b0126001c01180a1016e009c0858107010a026c05580ad00be236a042c04104ce0014a07832f067e0214310866b016a0bfc1ec8515095a135c05684f31e990216a07822d0c3e021205bc0230db60104133825f000a0cfc2af8135035e09ac20c866b016a006417f83d90a2a1c5426b40b581760f6c48040a1806a024c011808b0db60094020826704be0014a07822d000e0cfc94c898302ca123c085810707060ed426682e9014204243478a9881431bd440f87af086e1a3c1e586d31ee227c2049c5b70049022e2d980248047007c011855e8083024c3114025800a0cfc9a78025000a503c02086a31082195c1c54041800e00d4012808b183d0096002833f269e0092019c041006502168698f3f215e3fa481e8ed305d203cc15d8219150901d62108004804b00d4012801502f621ea012c0250b7a00d42a88553002a05ec36b40258b62028400280350db6232c00c85a9067e02d412f807f004a001419f80350db616a405085b1016a099c80e92cb1a9a26ac00388cb010a0ce4060853100ea53748c5802c80eb001419f92d100ea0352012c005006a1b6c4658019067e02844d585a90b6202d49d28383076a40749658007010a07aca0780b70606513c8c5874f065a1c8c773802d05d216fc01240b78142001419f80350db616a42d880b5119600644d593a5070602e405b85f50dfe1b3205cc66524dd02de002870101420cfc01a86db0b5216c405a826725963534003808525a201d49a086c10a4902d61df86272aae464a050c0350b52001c0488c1e813f0c644e4409182ae4a62045ceeb09ea4a8a042c6db0b520dd203fc6db067e23bca7b827e80e30f6c0a1838280db37a43cf83db0b5a019a030c22d09f227e40308ff3200a0ae4805406780be179c19680b310a1018e10892b480c32c345368b0f13e6562458d405f8152451a023d4ff27dd00d6002833f0dc24344306867b006a0014a07833f0dc2011c9a7860b0c12434400a861b0c3a099c0198dd92a7e0c6402a89c91356017ca1f832d01ba03ac2568c2680bf08b4368875f272e074c5664033aa72482405680e5006501565a98a7516aa27ecac48b60808f15d430e93e8806b001419f86e121a200d201ed40d0e0500d630480050b5207ac465833f269e182c00a861b0c3a099c01a8dd92a7e0c644e489ab259616cc1b180c10a6224a44448e96806b54e490480ad0a5a00ce6a68482804b2af45618abf156e2b0455c8043087e0ec2003c005067e4d3c002833f000e0d1c1e990a902060e0c2d2801d8c1e39bc47940078fea001419f80070db6005411e938d233a02ec45c4015800a503c9f440078dc209241674005803a00540028341023e4d3c00e8005000e00541a085b5023e381403881bc802b001400e8341004a00540e083b2804b009400e80051c0a001c00a8125054221b41a0805b25aa046c9e54025802a007400380050682017c1cc83c9035100560038005003a0d040c98e0528764d2c1cc8001002a4f148c683c91ec60c3c2dd823d032a1c0c2f188e710ae21343ec90d722024e84a7a858309090076003800506823814012801d0aaa17747b180330766067c01a803d02d6161c96a834e807b1c849a5825b007900d61a08e05073250dc8be943b0b1e4b5411f4033800a001c00e85dd1ec6155401283411c0a0a8401a8721007a161c96a8032807b0d0470280b90e7a00aa01ac3410dc20e64a1d815f22e100760028341004a0074273934e803b0094003800506823814150801d006a00cc3059240806b001400e8025008e3c8a00ec005003a00960038005068238140308035076600942aa819f007a05ac1c0917c807b00141a08007004a155437080350766067c7029533108d0096002806105920d0401a83ad07aa3c241d980071c0a139c7ba913d269654cc012828d0c36187401e81a3004e3dd402a954500da239a01ec95510b6162201ac061000e001402f80672732018c98b934b02d6001400380671be64e640318061059200f41a09317269640941d783b5006a2dec24f807f12821f8c3db80a11a1a1a2c5e9407f97fa35ea03ec5830ca901c6304802480cf001403082c90896)))) (q (q (ReplayFast.packedGroup 6 0x940918119007900fe01a803f00720014010827b000e459c197833f070e04fc31e86410dc223dc01189b100861c0c380837900be08ba021d5670b661c040608a630bee17d4076403f8042001419f8007070e0dfc1bd813b004a048c1f78169021e459c19794111ab20e843728b7f0d0e2df201ec607002a1882010c005000e0e1caba8021006a47b412f864c8043001419f8007070e0dfc0128169024204ec01085a9006a097c0d790f504be001419f861b0cd6187c1f08485014a02cc2d6853880430014003838700420cfc1bf802502d20484091813b006a097c00a81af007a4ae4244809e807b001c0128121000a0e1c09d833f006a097c0d78123002a00841bd83d906fe05a409f861b0cd61b8424280110046145460f4035800a54940034025800a0cfc62c8006803b211c1f040158c3a04d2008c9cb02c9001e00880051c0a42a4003833f003a03f4012804f045600541b9853d034651242ee892a802b004400290a9000e0cfc1e98014804b429c85483d3067e4eb400ac0150705007600280111c0a001c85490a707a60cfc9a5823d004a0e0c9d682f7265200741578261108a3bc40154025a15200567ba85dd1fb5004600380050022009401a80050022009400a879f06de474a00ac005000e00440128015006b0cfc3038f79136e094c133906d0c82514c9644015800a00940088007067e43449a787f529ae005447a880e804b00941318007000a004401e8de90d46181c01a403d800e00440128005067e099c14689cb11e900d603e937a80633a7c8e54025800e001419f80111ef2022c03a4011800e0014008802504764e948f693ef016202ec38485dd034a0cfc4ad8809028e4954aa64025804a004400a955f0cf500960088007000a0cfc6f2854d048e011c01e4011800e001419f8025007e5384008835706f60dfc1e68147067a37942d5854d0b6216dc01a84a904c608b41ab804b0702298c052944f0c3a186c904907f13f21c3c4544011804a00c42ce800522ee001c01f94e1008605b44d9845f0b6608b496480110c4618a4a3589d2802353842ce845f05be11a4313954528d6491c09587030022011401d4043804a00c42ce8043000e001401f82df26c253842538055276616f202ac0051356557c15a9177000e20bc96185d32592144402a91710c4501562ce86650b92145ca0a858e8063010c01280070a9a04a401880550b6e060202ac005000e0094094811d067e37942db809a80870014003803f004a0cfc26389cd092a0cfc6f28617069500fe01f8263004a0154aaf8043007e00148bb8087000e0cfc039892100c20104034806305aa025c04a8847028e02e2034d55f067e4f8c1688097283a25dc4234061aabe01844df8063a83a0bbca804061aabe4f8c1689541283a1dba02ac02500da00fa021c00522ee009401f80872592001c0538494807f00940038005067e4eac197803f00960d5c1bd837f07b2051c19e8de50a9a16c42db83810112186c30e80a50166482429c86b920fe06d4246869521f100fe003803f00e600fc02a8025021e010c6ac40559dda00fe01f80248087264c1d0403f800e022424a4025800a0cfc9a78007000a0b7c01f81a5002a503c01280a50452272c04182e9111a1a2c438403f8bba01a44d791d2804b0cfc4ad88092a9a051c0d283db0705001e0028007004a381419f83470f860f4c8548103070609e41a5837d06ae022a012c007000a0cfc012803f00960d5c021812b136e0cf400f810106fe384431e81d680870d5c02589ab067e0474a0b835f274a08ec1ed85ab1bd21f0c8bd85b10bcd00fe00280251356001c19f80a32abe00fc13f920b0f3d00fe0128fed00aa009400380a3007e01842d680052abe45dc087833f02da12544d9953f022e24e4a2c82d1025602543d495bd060603ec7468383076a010c6948a45191a2b4c69695a71a45010e7738043199a48a46654061800a0cfc24a81171272060202ac03f000e028caaf8005004a0cfc042806302da00148bb822d1356001c19f89b32a7e0184902944f21360cb407585ad00ce1c0401d818d28b60152031c007000a0cfc031814d11dd018e01280a3007e001419f80072abe02148bb859d135616f48088063203e02d431486651366018419680eb016d02d693d804d04a64b4405f812b0336147201fc0251fda009400292cb1356232c0518007067e006c1bf85b30b5216748b986e10c1202d401f812b003e030429880bf0c5219944d980b6817f186496886d125224a3201fc011007e013406086290a62199405bc2f5184d028e2db80a280771b0c01d40a3800e001419f8129023a15bc2b986e1110a026e0bd8846806b04a408e89cd014624fa012c007004a00d404d804b0c0e26da04dc035000e0094045c60704a6189a042c2ad233a021201ac025000e001419f803500960d5c095833d0202384201ac007004a557c002833f22ee00d404d89950332010405b86db05a2022c16a80fb012a02e61c183d90669026e00380252abe19ec0029177065e00d400380252abe167404d82b30b66018493f803f1366558c216920923d202b4256409b806a001400380250b3a0cfc2d69173038900d600380252abe00d404d827f2b1602acaa0409b800a00d400380252abe0cfc04d89bf016f507415a8085810a0e0a05ad55f01430c344df409b892a) (q (ReplayFast.packedGroup 6 0x4f8c16a807b06060a544ed89df0e3e277202ac6f70cc601c400485b50c3e4d2c2d481eb00da0ac4000805500d6412c03785b323520ab4199406f808e0bb2035d4730b66243c03c405580e216c4004403795a234bc61d8c8b084a349a00acb5f0d1e2c22004c6f70c3e51cc331806d0562000401b8717002a002407f8e472126417c144804280134d2c28280092716227a00ac22d0a0a03fc723909320be005481a40378dee187ca39866300da0ac4000832f00de16ec27c8043001313e40d5934b0002141402a81c700d603640fb8009046a00da037c0010dee198c197861f28e601ba038c6f70c3e4d2c30c94730cc601b4158800100e216a42da81eb01be01d42fd807927c622d48ed897e80f30004197850509f201ca03ac06d0b6201c2039c9fb1402281c6ea89d680e31bdc30f94730cc6000429987170b760cbc037c22d09f214144f9868f141501b6acd94a90e0501a6a3e803e80cf13c401f406397aa1a3c68c40618b5240748cb8059144227ec51f8a351476284c4f08079148101660078c3316a22b246888d15025e344a02acb5916422cfc59887d716a9013e5108a3d145a289409889e0808f02f42ec803e8087282c020c68d13f900fe1cb8700807b27c40df8a4280772ddc5c18a7d169a470c59d40039c0240fc7ff8e99000640a201cc2e525f100d63e0951080671aac4174031867e370a016c2631e1900ae1318884805347440024025a6a60012011c2cb0e09008615287308033156400c401d887a0124a9a4019a7a61b8200ac28913f100463778004800f1b74305860d1b7d0016002833f000e005400e80111c0a42a485381950042547c1508eb30b760062010c3d31c8606f2008c0070b76004200dc99d0d0e0742008c0070b5e004200cc08d061100460088015000a001c00d833f246e098c00c401b80224ed40088263000a004400a8007067e4c9c1ae811b024a219c09a88728023001c2d7817b0021006686886070c4e4e8c7554011802200640028015067e15648684019800a005419f80112652001c2dc801b10ce016c13c833f26521b5c76d958f27b60064178401b800a4eac00880071072256c9f44011800a4eac00e8015002226ac3cf8de907b6019a008c005067e001c2dc80150036046c09288690436004460f401b802a001419f93ab000e20e49f48607088e307a00ac0150b76001a00ac005002a0084003811b1072098c0bd801a8043001c0028015004a26ac9d28839067e008c00f807100424f940a394e10c36187406080292a72462ca6e402992aa14742464021800a0cfc0038839002a00942dc85b5004200ac01185af04c6474ca0789ab00ce1c1496683711a9a00a2015d509006500a600f802d23264d0418c80ce8043001c0028015004200942da88390046503c13185af13564e9419f861f0c3619944cb95392a7e00a41c14023800e16bc00a8263000a503c01085b5107200ac057802280570014a07801504c6009401080070b5e097c19f92370b6a26ac9d2883910ae11244ad95392a7e024c014c3db00ce1c0401c8c2680370d5c12f833f12b60e04a0b95170035009600a82630042307a011c083014a08c402c401b803601fa010c015000a001c41c80211c0a42a41a3819512b5008600a8007000a0cfc91b826304be18244e5801107c2009c04785bb137900560028007067e0d7400a81c12151005600a8007000a0cfc1ae812502364c9c786830510e64ed4207802b004201040119479000a0cfc00380151e1a0d74092811b060a4ed4439840f0056008c993802100821b8429f841d021e159c3b44023849a56e415186b105aa0b8c16840218b76400a00ac015000a008417880070b7626ac19f835d024a046c9939177107250a413f8023108e0294a2792090061008eaab93db0c4d00860028015000e0cfc1ae81250236008447a88468043010460f8015800e00542dd85af043d005600385af0c12010415f8005067e00748bb8021098e001c1ae811b0c12010409289cb020a4eb499380290a7e54142b8835910724c74a82841d0c120cbc087856701d21bd44ff8b4316e2080400a4021800e001419f835d02364c9c22b401d8b6a001a00ac8290f6e207c3ee878707ed001e0028007070e005470283d3215245f4a1d8f7f214e1e9c0cf823b024221649d64015804211cc0038005053200842398005067e001c1c3801504c60d6200ac005000e459c01089ab070e0cfc01a8267274a097c09d837f002a0074052944f004a01bca0888990b5a21d200ac023000a0cfc010803504be099c003838713564e9409d8011035e0dfc09f916700ce1c0447b801506b605a42de808100720b14a08944f0d8609aa01cc3190d823a32011c005067e001c1c38021135600d49d2837f0276009409181690b52005401186652935008e0108035004a16cc5318005067e001c091838713564e9409d85a9002a0dfc0b4816704be099c00881af22ce04fc01c8023202a149201cc61b108e182c0b1836280474b2c3708621004600ec6f180c08063020c27c80308043001419f8021000e00f48ef9167028200fc1c390d12a4a00e4407954b294500fe41785d30c9500f60108005000e459c01a803d007e26c412d82610232094442c403f800a008401a803d067e434412f826710f615741f988f4807b00d41318005067e001c01a8021007e) (ReplayFast.packedGroup 6 0x9c5c48b7700162da42d68b7700722d3401f8a0b004e2e240088a7d03fe2e0c01d8e810ac21f8c81287b726461d22005c96f0846002a008c5b900222e4c02a8a0b072a014401180270b7603c404c405580a2008c0138b8916ee00e45a685bb16d24fb421187f90fba107c2d78b8280a300449258b92807f00449a98b92807300442218b92806f00448e88b928053009c5c481ff26da1fe440087af0f6e48e44bd83e5030e48fc59d4027800a492c012c0250052009c00186fa804f4b0c41786fb0dee174c9258027006d005648580388027155c0094007803a001400a88a5000e008c2dd8054803b000453a801d167e014402d8155045a00f40668b5903fe001400a86f70b6e2d4c0898eff071211a401f80599efa015a02ac68d16a1007600286fb000a00f4011801500ba1bdc2e985b3105e196402c80370d1e5414a5e8055003a2c2202ec05300090056131803d0029016e01289fa80b31c04033803680ab1bec2e992c300aa009e02c921f020e009c2e4858680b31634a11863f0ef1015689f9351106101369679151082a189a016c00523a2013402a8bf504c601646b780050cc6312ca5a942529b6001402a8bf50cc6339c285802d149e2b7c11681fb200101666258ce7000a01545fa8b710626016413194b51ad60f8c95e87b3193e1ffc01092971ad9016602a8bf5076a0edc64f8263068201941ae4055800a1a3c47e8d6e808b00445064007800e3d9201cc0051dd6535c355809d1c361c0c01c80c3008a1eea026c4430009012e02694b6806f17f48e880250dee1bec00180370b0e16342ac9278807b23f40024037807a172437d80270aae16240b781e306da052a019d0291c0211b481a402380460012010c609279a0a94a82802129fa0072011c0470df634bc5af8389072a012c61d806d04de008c38287010066322c1a086f7006e098c9a7928112aa163423a8626806f00046688b5f17ba0cbc183907080472d7c1c483951486012c0008cd10066322c4b885bf0ba634ac0118bdd060e3ee2011c6f70712012c1ca8f550682098c9a7802325023c9c4aa83b31bca490431382a100b611a2011c023120100ce1cd800116be334402e8ad123a230ec1db80591a56009452181fb006e2f7418383e70f621ecc3d1879d1c5e3a146998d2f0066015201bc00119a22d7c13185a9296a00da02cc00119a201748e88c3b076e2d7c56881ff00be0f945ee87b304c61e74a5a805880bf00046688b5f060e4af49248d2e80bb00046688b5f00ba2f7413192b1296a30ec69792bd1d0a0c0c3cd827305a101762dd86911a3101667428d2e80ab001402880538712012a028c6fb0009008e9e6802280970e5400140398712183c8e995b900724ac402582bc803754e400d404f88fe51ca026caf303fa3dc46804047a4920012022c0ab01520f7201ec63f272100d601a803d1421010e0f281e70e0900fe3338002807b0c4c1838a1c806b0c2c1838a30800700041cc86f700020e6432c80030002381405780b107ba00d44e58900806b000447e8398805f408c814846b1c01003eabf80bb001d006e4d9927f00ee4d2c1ae80a901c200ba007c0e70669002602683530b764b42001c009001e0d5c0238009001e0d5ca82835300020e6437b866303da006c00185332b6a189c26985ad25b24bcc16b81f900a1000ea8289b30dee198c03682b100023a3401e955f006a00fc0508f5500060114a74804280073a34000822d2a0a4f8c1818335015a0b6c00180ff13c228f42c88a2c807f16744d986f7007e025402183350e520bcc38140439d1a13e45ae868716bd00fe26b9189095900d61168034807b000411689b3005600d6197803509f227e201ac32f0069006e004800f06ae541400083990dee198c00d85f500d100d66f88014803716c4000839900da0ac400789b300123a342d983572a0a16a48cb86f70cc60d4c0f6955f00360cbc0f482f114c63a7c2c9401baabe16cc1ab950506a600040508065003620ac47487ab27c5006e4d98e8d2a0a00042fe86ff007a000c02294e909f20c8c5a840039d1a006c0298a75000607ec59f401b9c3238fc02e82e6801f002400083990dee198c0f682b10092006c2dd804704ce54e412f861b06a20f8437085b50a663a3401f81bd02ae01640318035038e003a01fc25f2a721bdc331806d00020154021803527ae45b401f40438a6603fc0218a21238e28fa023c0070c4d00f652086891469006e004804900020e6437b866303da0ac400d82672a72097c30d835107c21b84023822d0a0a013c2b0913d00b24e5c01e40599d1a07d2027c04f1d1a56d4028d55300be457a027ca3b13c2013c0c58a24808f006c133825f0dee186c370860507c254e4024866300da0ac42d9901d008e1584028913d02ae01642fd8505007b00f4174868f13b10166746805903e9011e00d826704be1814a9c80490dee198c03682b10002015402395530bea3a340304055811e024200dc0490dee198c00095052696015400d806b80ee02ac05482ec803708b400d405580de02ac82580770037141400d4049a69e098c9aa400980020e6437b861900120d4c026857127b216dc6dc400980020e6403686f70c3e198c0f682b1269601c400485a90b6a07ac02a85b30092412c871915905ad0126a39850500d60124a7484f9008501ae9a5800100e6))) (q (ReplayFast.packedGroup 5 0x2a008c00523a21bec282835d068a0b32006c0050df61bdc1ab83510c36381c12c4007800a474437d800307261bdc1168007008e004400680190016004c1a895390c36007400a4013800a1bec1c9803d045a011c0088007001a00648e8806d001601241979505269601ac27c400d807a001437b91d100da1bec0018393001a1534009857500560d5c00b4019800a474437d80031d0600148e886fb0dee013c30c8469002b141400c82cc8023011c00080150022000401e80050dee011c8e8806d000e1bec1c9822d003e013c741861f00663d3c6f8401f807a001402391d100da001c37d8393045a000c00f815b0039007e000801f00920cbc01a900a803f0d5c4d98df11e9e070a00ed37f09c9005601e80050dee474437d8003001a15342db853300264d0c746835326fe18ea009c0050dee474437d80031d0618640188de48023001437d86f7008e4744001801100263a0c2348031269d004e00580488023001437d8393007a012c3478010801700148e886fb00060d5c02c4007800a1bdc32c8007000a1bec1c9822d23a2000c37b800b06ae0d44a9c861b0a0a096400f82cc8017001437d8393045a00f400589f9003a004c37b91d100da00542998f4f23d201347f98fff201600bc11a843b09a23a6200ac0050df60e4c116803d0016001c4fc801d0dee474400180150b6e40d4287802d14f2044c77f8f7d08d2015a00ac0f12069004e01e84af0a12004a008c01113b228440ff8a168023086450a8a84801b013c4d993428003001400088fd0045000600280010d1e284c0068011144100360068a41002a28941318020802b28b40038313001a290495e8015147d004613192b0801b00f43438022800f001c01e800b0d1a16cc4fe4007808a001c47e800a800f011400892490d762814006802714020114503924b0562001c299843f223900460138a01008a00dc50380112496001a008c01113fe00a450240379f0a014c37e40298a1e20642e085ad1405009e00880270d1a1a1c34789fd141227cc3048eb9136e1c5a013c0450dee196437d801113fe281492580070d7616bc50185bb13fa14cc8e293cf0b7e3a0c8c981b70e09004602286f70cc6002c2db80408017009c5c48039169a0144011801114fa07fc01f8a0b045a002c014870b16ed00a62db80f1002714cc81a400b80722d3401b803f00a2004453e88bb00160474094803b0682057c02a8b8300522dfc2a68de510d2004caa2405580760d040058129023a22ec423893a8077043c01c8b4d006e2cac01f8a0b00a2008c0138b89002229f459d83b70ec208145c185ad01e1002e0878039169a004453e80510046) (q (ReplayFast.packedGroup 2 0xc00385b9008e0034004803d000e001402385bb0a66002c00091d10df6000c006801b1d1a4d5400e400b800a474437d8003000e16e41c9803d001a002c021800f046202ac06d93e300225414004ce83001200c41ae4011800a1bec1c991d1007a06f4176400b800a474437d8003001a16e400d80110012) (ReplayFast.packedGroup 0 0x2924b000a00940029353000a492c00291d10df6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36360 : (runProg 6 (evenMask 217) (s36360,get4 s36360 0) p36360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h52 h54 h64 h84 h90 h94 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s36360 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R Z7421 u52 52),(R u1 Z5 1)⟩,⟨Z777,(R Z4759 u84 84),Z777,Z777⟩,⟨(R u1 Z1666 1),Z5280,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R (R Z6789 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4082,Z7605,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z967 u84 84),Z4922,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1863,Z5519,Z1863,Z1863⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6922 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4326,(R (R Z7778 u44 44) u108 108),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z5054,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z5635,Z2030,Z2030⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7080 u52 52),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z596 u108 108),Z4538,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1392 u123 123),(R Z5163 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2213 u44 44),Z5792,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3512,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,Z7463,(R u65 Z29 65)⟩,⟨Z801,Z4801,Z801,Z801⟩,⟨Z1714,Z5308,Z1714,Z1714⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R Z6825 u44 44) u108 108),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩⟩,⟨⟨Z298,(R Z4138 u84 84),(R (R (R Z7648 u28 28) u44 44) u108 108),Z298⟩,⟨Z1054,Z4959,Z1054,Z1054⟩,⟨Z1911,Z5546,Z1911,Z1911⟩,⟨Z2855,Z6959,Z2855,Z2855⟩⟩,⟨⟨(R u90 Z480 90),Z4374,(R (R (R Z7828 u44 44) u52 52) u108 108),(R u90 Z480 90)⟩,⟨Z1212,(R Z5090 u84 84),Z1212,Z1212⟩,⟨Z2067,Z5669,Z2067,Z2067⟩,⟨Z3351,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z646,Z4590,Z646,Z646⟩,⟨(R (R Z1470 u30 30) u61 61),Z5215,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,Z5843,Z2332,Z2332⟩,⟨Z3589,(R (R Z7289 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3974,Z7489,(R u65 Z64 65)⟩,⟨(R u65 Z847 65),Z4845,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,Z5456,Z1779,Z1779⟩,⟨Z2646,(R Z6867 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z333 71),Z4193,(R (R Z7701 u44 44) u108 108),(R u71 Z333 71)⟩,⟨(R u54 Z1086 54),Z4986,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u54 Z1940 54),Z5578,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2910,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2910,Z2910⟩⟩,⟨⟨Z529,Z4432,Z529,Z529⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5116 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2086 57),Z5714,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,Z7173,Z3413,Z3413⟩⟩,⟨⟨(R u110 Z685 110),Z4666,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R Z1579 u63 63),Z5235,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2402,Z6723,Z2402,Z2402⟩,⟨Z3642,(R Z7322 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4033,(R (R (R Z7562 u44 44) u52 52) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 Z907 90),Z4886,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1815,Z5485,Z1815,Z1815⟩,⟨Z2700,Z6894,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z365 71),Z4217,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z5016,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5606,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7055,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4478,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1341,(R Z5136 u84 84),Z1341,Z1341⟩,⟨Z2136,Z5758,Z2136,Z2136⟩,⟨Z3451,(R (R Z7211 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),Z4739,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z5258,Z1614,Z1614⟩,⟨(R u127 Z2443 127),(R Z6762 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3713,Z7378,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,Z7437,(R u1 Z15 1)⟩,⟨Z783,(R Z4764 u84 84),Z783,Z783⟩,⟨(R u65 Z1689 65),Z5287,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6796 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4094,Z7612,(R u71 (R u65 Z233 65) 71)⟩,⟨Z973,Z4926,Z973,Z973⟩,⟨(R Z1868 u108 108),Z5528,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6928 u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4338,(R (R Z7793 u44 44) u108 108),(R u65 Z430 65)⟩,⟨Z1194,(R Z5061 u84 84),Z1194,Z1194⟩,⟨Z2042,Z5645,Z2042,Z2042⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7105 u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z602,Z4543,Z602,Z602⟩,⟨(R u90 Z1424 90),(R Z5175 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2238 u108 108) u123 123),Z5808,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3522,Z7267,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R (R Z7470 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z805,Z4823,Z805,Z805⟩,⟨(R u114 Z1744 114),Z5429,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6837 u52 52),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4148 u84 84),(R (R Z7669 u44 44) u108 108),(R u71 Z320 71)⟩,⟨Z1064,Z4967,Z1064,Z1064⟩,⟨Z1921,Z5551,Z1921,Z1921⟩,⟨(R u127 Z2860 127),Z6971,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u90 Z486 90),Z4386,(R (R (R Z7844 u44 44) u52 52) u108 108),(R u90 Z486 90)⟩,⟨Z1224,(R Z5098 u84 84),Z1224,Z1224⟩,⟨Z2072,Z5685,Z2072,Z2072⟩,⟨Z3357,(R (R Z7148 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z651,Z4610,Z651,Z651⟩,⟨Z1487,Z5220,Z1487,Z1487⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5848,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3596,Z7296,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,Z7501,(R u65 Z68 65)⟩,⟨(R u65 Z854 65),Z4852,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z5462,Z1790,Z1790⟩,⟨Z2655,Z6875,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),Z4200,(R Z7716 u52 52),(R u7 Z337 7)⟩,⟨Z1103,Z4991,Z1103,Z1103⟩,⟨(R u110 Z1955 110),Z5584,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z7018 u44 44) u108 108),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z538,Z4442,Z538,Z538⟩,⟨(R u121 Z1276 121),(R Z5120 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5729,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3424,Z7177,Z3424,Z3424⟩⟩,⟨⟨(R u110 Z696 110),Z4702,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u127 Z1583 127),Z5239,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2423,(R Z6729 u52 52),Z2423,Z2423⟩,⟨Z3649,(R Z7333 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,Z4042,Z7573,Z163⟩,⟨Z919,Z4899,Z919,Z919⟩,⟨Z1819,Z5492,Z1819,Z1819⟩,⟨Z2709,Z6901,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z369 71),Z4226,(R Z7754 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),Z5027,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z5612,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z7060,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z574,Z4494,Z574,Z574⟩,⟨(R Z1364 u28 28),(R Z5145 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5766,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3458,(R (R Z7223 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),Z4743,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5263,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6767,Z2454,Z2454⟩,⟨Z3722,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R Z7444 u28 28),(R u65 Z20 65)⟩,⟨Z790,Z4771,Z790,Z790⟩,⟨(R u65 Z1698 65),Z5293,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6808 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z4112,(R Z7621 u52 52),Z269⟩,⟨(R (R Z994 u28 28) u52 52),Z4930,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1873,Z5533,Z1873,Z1873⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6936 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z447,Z4350,(R (R Z7808 u44 44) u108 108),Z447⟩,⟨Z1199,(R Z5065 u84 84),Z1199,Z1199⟩,⟨Z2048,Z5653,Z2048,Z2048⟩,⟨Z3321,Z7111,Z3321,Z3321⟩⟩,⟨⟨Z626,Z4554,Z626,Z626⟩,⟨(R u90 Z1432 90),(R Z5188 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2295,Z5814,Z2295,Z2295⟩,⟨Z3545,(R Z7276 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R (R Z7475 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z809,Z4835,Z809,Z809⟩,⟨(R u114 Z1754 114),Z5441,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R Z2634 u52 52),(R Z6843 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4160 u84 84),(R (R Z7684 u44 44) u108 108),(R u71 Z325 71)⟩,⟨Z1073,Z4975,Z1073,Z1073⟩,⟨Z1925,Z5556,Z1925,Z1925⟩,⟨(R u127 Z2865 127),(R Z6982 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z509,Z4408,Z509,Z509⟩,⟨(R Z1231 u84 84),(R Z5103 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2076,Z5700,Z2076,Z2076⟩,⟨Z3376,(R (R Z7154 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z657,Z4632,Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),Z5225,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5866,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3615,Z7300,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z4002,(R Z7512 u28 28),Z88⟩,⟨Z876,Z4864,Z876,Z876⟩,⟨Z1796,Z5470,Z1796,Z1796⟩,⟨(R Z2663 u123 123),(R Z6881 u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z341 7),Z4206,(R (R Z7727 u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4999,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1963,Z5595,Z1963,Z1963⟩,⟨(R (R Z2930 u118 118) u128 128),(R (R Z7031 u44 44) u108 108),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z544,Z4455,Z544,Z544⟩,⟨(R u90 Z1316 90),(R Z5127 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2117 121),Z5736,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3430,Z7191,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),Z4716,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1589 127),Z5244,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2432,(R (R Z6744 u44 44) u108 108),Z2432,Z2432⟩,⟨Z3656,(R Z7341 u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z189,Z4056,(R (R Z7584 u44 44) u108 108),Z189⟩,⟨Z928,(R Z4907 u84 84),Z928,Z928⟩,⟨(R (R Z1844 u44 44) u52 52),Z5503,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u54 Z2725 54),Z6909,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u1 Z389 1),Z4240,(R (R Z7761 u28 28) u52 52),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z5038,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z5617,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7069,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z580,Z4504,Z580,Z580⟩,⟨Z1373,(R Z5150 u84 84),Z1373,Z1373⟩,⟨Z2171,Z5772,Z2171,Z2171⟩,⟨Z3489,Z7237,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z749 71),Z4748,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,Z5268,Z1649,Z1649⟩,⟨(R (R Z2479 u44 44) u64 64),Z6779,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3739,Z7404,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,Z7454,(R u65 Z25 65)⟩,⟨Z796,Z4779,Z796,Z796⟩,⟨(R u65 Z1704 65),Z5303,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2589 114),(R (R Z6814 u44 44) u108 108),(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z293,(R Z4124 u84 84),Z7634,Z293⟩,⟨Z1044,Z4935,Z1044,Z1044⟩,⟨Z1900,Z5539,Z1900,Z1900⟩,⟨(R Z2850 u63 63),(R (R Z6942 u44 44) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u90 Z469 90),Z4360,(R (R Z7819 u44 44) u108 108),(R u90 Z469 90)⟩,⟨Z1205,(R Z5070 u84 84),Z1205,Z1205⟩,⟨Z2059,Z5660,Z2059,Z2059⟩,⟨Z3333,(R (R Z7124 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z637,Z4576,Z637,Z637⟩,⟨(R Z1445 u84 84),Z5210,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5830,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3572,(R (R Z7283 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,Z7482,(R u1 Z42 1)⟩,⟨(R u1 Z823 1),Z4840,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5450,Z1760,Z1760⟩,⟨Z2640,Z6857,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z329 71),(R Z4178 u84 84),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u71 Z329 71)⟩,⟨Z1077,Z4980,Z1077,Z1077⟩,⟨Z1931,Z5568,Z1931,Z1931⟩,⟨Z2874,(R Z6992 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z518,Z4422,Z518,Z518⟩,⟨Z1235,(R Z5111 u84 84),Z1235,Z1235⟩,⟨Z2080,Z5708,Z2080,Z2080⟩,⟨Z3385,(R (R Z7163 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4644,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1558,Z5230,Z1558,Z1558⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6716,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3620,Z7308,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4018,(R (R Z7542 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z889 u26 26) u50 50),Z4876,(R (R Z889 u26 26) u50 50),(R (R Z889 u26 26) u50 50)⟩,⟨Z1805,Z5477,Z1805,Z1805⟩,⟨(R u114 Z2694 114),Z6889,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z361 71),Z4211,(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 Z361 71)⟩,⟨Z1129,Z5009,Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z5600,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7043 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z548,Z4464,Z548,Z548⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5131 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2125 121),Z5747,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3441,Z7199,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),Z4734,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1597 127),Z5253,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2437 127),Z6752,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3689,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z194,Z4072,(R Z7591 u28 28),Z194⟩,⟨Z958,(R Z4914 u84 84),Z958,Z958⟩,⟨Z1854,Z5511,Z1854,Z1854⟩,⟨Z2758,Z6918,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z405 1),Z4248,(R (R Z7768 u28 28) u52 52),(R u1 Z405 1)⟩,⟨(R u71 Z1169 71),Z5048,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z5628,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z7074,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z589,Z4524,Z589,Z589⟩,⟨Z1384,(R Z5155 u84 84),Z1384,Z1384⟩,⟨Z2207,Z5783,Z2207,Z2207⟩,⟨Z3500,(R Z7246 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z768,(R Z4755 u84 84),Z768,Z768⟩,⟨(R (R Z1656 u94 94) u128 128),Z5273,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2489,(R Z6783 u28 28),Z2489,Z2489⟩,⟨Z3759,Z7412,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,Z7427,(R u1 Z6 1)⟩,⟨Z778,(R Z4760 u84 84),Z778,Z778⟩,⟨(R u1 Z1669 1),Z5281,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2521 57),(R Z6791 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4086,Z7606,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z968 u84 84),Z4923,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1865 u108 108),Z5521,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6923,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4328,(R Z7780 u52 52),(R u65 Z424 65)⟩,⟨Z1182,(R Z5058 u84 84),Z1182,Z1182⟩,⟨Z2032,Z5636,Z2032,Z2032⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7099,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z597 u108 108),Z4539,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1393 u123 123),(R Z5169 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2226,Z5793,Z2226,Z2226⟩,⟨Z3517,(R Z7263 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R (R Z7464 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z802,Z4809,Z802,Z802⟩,⟨Z1723,Z5310,Z1723,Z1723⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R Z6829 u28 28),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4142 u84 84),(R (R Z7650 u28 28) u52 52),(R u7 Z317 7)⟩,⟨Z1056,Z4962,Z1056,Z1056⟩,⟨Z1914,Z5547,Z1914,Z1914⟩,⟨(R u127 Z2856 127),Z6965,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u90 Z482 90),Z4376,(R (R Z7829 u44 44) u108 108),(R u90 Z482 90)⟩,⟨Z1217,(R Z5092 u84 84),Z1217,Z1217⟩,⟨Z2068,Z5670,Z2068,Z2068⟩,⟨Z3352,Z7145,Z3352,Z3352⟩⟩,⟨⟨Z647,Z4594,Z647,Z647⟩,⟨(R (R Z1472 u30 30) u61 61),Z5217,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,Z5844,Z2334,Z2334⟩,⟨Z3591,Z7293,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R Z7491 u28 28),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),Z4846,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z5459,Z1782,Z1782⟩,⟨Z2649,Z6869,Z2649,Z2649⟩⟩,⟨⟨Z334,Z4194,(R (R Z7708 u44 44) u108 108),Z334⟩,⟨Z1088,Z4987,Z1088,Z1088⟩,⟨Z1951,Z5579,Z1951,Z1951⟩,⟨Z2911,Z7009,Z2911,Z2911⟩⟩,⟨⟨Z531,Z4434,Z531,Z531⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5117 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2089 57),Z5718,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,Z7174,Z3415,Z3415⟩⟩,⟨⟨Z689,Z4668,Z689,Z689⟩,⟨Z1580,Z5236,Z1580,Z1580⟩,⟨Z2403,Z6725,Z2403,Z2403⟩,⟨Z3644,Z7327,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z4034,Z7567,Z141⟩,⟨(R u114 (R u90 Z908 90) 114),Z4887,(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨Z1816,Z5486,Z1816,Z1816⟩,⟨(R u114 Z2703 114),Z6895,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u71 Z366 71),Z4218,(R Z7749 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z5017,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5608,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7056,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4482,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1355,(R Z5138 u84 84),Z1355,Z1355⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5759,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3452,Z7215,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z736 71),Z4740,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5259,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2444 127),Z6764,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3715,(R (R Z7379 u44 44) u108 108),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R (R Z7440 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z784,(R Z4765 u84 84),Z784,Z784⟩,⟨(R u65 Z1692 65),Z5288,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z6802 u44 44) u108 108),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z247,Z4102,Z7613,Z247⟩,⟨Z976,Z4927,Z976,Z976⟩,⟨(R Z1869 u108 108),Z5529,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6932,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4340,(R (R Z7799 u44 44) u108 108),(R u65 Z431 65)⟩,⟨Z1195,(R Z5062 u84 84),Z1195,Z1195⟩,⟨Z2043,Z5647,Z2043,Z2043⟩,⟨Z3317,Z7107,Z3317,Z3317⟩⟩,⟨⟨Z609,Z4544,Z609,Z609⟩,⟨Z1426,(R Z5176 u84 84),Z1426,Z1426⟩,⟨(R (R Z2239 u108 108) u123 123),Z5809,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3524,(R (R Z7268 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,Z7471,(R u65 Z34 65)⟩,⟨Z806,Z4824,Z806,Z806⟩,⟨(R u114 Z1746 114),Z5433,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2613,(R Z6839 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),(R Z4150 u84 84),(R Z7671 u52 52),(R u71 Z321 71)⟩,⟨Z1067,Z4968,Z1067,Z1067⟩,⟨Z1922,Z5552,Z1922,Z1922⟩,⟨(R u127 Z2862 127),Z6973,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z488,Z4392,(R (R Z7845 u44 44) u108 108),Z488⟩,⟨Z1228,(R Z5099 u84 84),Z1228,Z1228⟩,⟨Z2073,Z5690,Z2073,Z2073⟩,⟨Z3372,(R Z7150 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z652,Z4614,Z652,Z652⟩,⟨Z1490,Z5222,Z1490,Z1490⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5850,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3611,(R Z7297 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,Z7503,(R u65 Z69 65)⟩,⟨(R u65 Z856 65),Z4855,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z5466,Z1791,Z1791⟩,⟨Z2658,(R (R Z6878 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z338 7),Z4202,(R (R Z7719 u44 44) u108 108),(R u7 Z338 7)⟩,⟨Z1105,Z4992,Z1105,Z1105⟩,⟨Z1957,Z5588,Z1957,Z1957⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7020 u52 52),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z540,Z4444,Z540,Z540⟩,⟨(R u121 Z1277 121),(R Z5123 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2099 57),Z5730,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3425,(R Z7178 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z699 u94 94),Z4704,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1585,Z5240,Z1585,Z1585⟩,⟨(R Z2426 u63 63),Z6732,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3651,Z7334,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,Z4044,(R Z7576 u52 52),Z164⟩,⟨Z922,Z4901,Z922,Z922⟩,⟨Z1822,Z5499,Z1822,Z1822⟩,⟨(R Z2717 u84 84),Z6903,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z370 71),Z4228,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),Z5032,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z5613,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z7061,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z575,Z4498,Z575,Z575⟩,⟨(R Z1365 u28 28),(R Z5146 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5769,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3470,Z7227,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),Z4744,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z5264,Z1637,Z1637⟩,⟨Z2463,(R Z6769 u28 28),Z2463,Z2463⟩,⟨Z3733,Z7398,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R Z7446 u28 28),(R u65 Z21 65)⟩,⟨Z791,Z4772,Z791,Z791⟩,⟨(R u65 Z1700 65),Z5294,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6810,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z4114,(R (R Z7623 u44 44) u108 108),Z270⟩,⟨(R (R Z996 u28 28) u52 52),Z4932,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1879,Z5535,Z1879,Z1879⟩,⟨Z2825,Z6937,Z2825,Z2825⟩⟩,⟨⟨Z453,Z4354,(R (R Z7812 u44 44) u108 108),Z453⟩,⟨Z1200,(R Z5066 u84 84),Z1200,Z1200⟩,⟨Z2053,Z5654,Z2053,Z2053⟩,⟨Z3323,(R (R Z7114 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z628,Z4562,Z628,Z628⟩,⟨(R u90 Z1433 90),(R Z5190 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2310,Z5819,Z2310,Z2310⟩,⟨Z3546,Z7278,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3895,(R Z7477 u52 52),(R u1 Z39 1)⟩,⟨Z810,Z4836,Z810,Z810⟩,⟨(R u114 Z1755 114),Z5443,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2635 u52 52),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4162 u84 84),(R Z7688 u28 28),(R u71 Z326 71)⟩,⟨Z1074,Z4976,Z1074,Z1074⟩,⟨(R u54 Z1927 54),Z5557,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u127 Z2866 127),Z6985,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z512,Z4410,Z512,Z512⟩,⟨Z1232,(R Z5105 u84 84),Z1232,Z1232⟩,⟨Z2077,Z5702,Z2077,Z2077⟩,⟨Z3378,(R Z7156 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z663,Z4636,Z663,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),Z5226,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5869,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3616,Z7302,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4006,(R (R Z7518 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u26 26),Z4865,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1797,Z5471,Z1797,Z1797⟩,⟨(R Z2664 u123 123),Z6885,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 Z342 7),Z4208,(R (R (R Z7728 u44 44) u52 52) u108 108),(R u7 Z342 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5000,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u110 Z1965 110),Z5596,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2940 57),(R (R (R Z7032 u44 44) u52 52) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z545,Z4456,Z545,Z545⟩,⟨(R u90 Z1317 90),(R Z5128 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2119 121),Z5743,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3434,(R Z7192 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z714 7),Z4722,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1592 127),Z5245,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2433 127),(R Z6746 u52 52),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3663,(R (R Z7349 u44 44) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4062,Z7585,(R Z190 u84 84)⟩,⟨Z932,(R Z4908 u84 84),Z932,Z932⟩,⟨Z1845,Z5504,Z1845,Z1845⟩,⟨(R u54 Z2726 54),Z6911,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u1 Z392 1),Z4242,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z5039,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z5620,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7070,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z583,Z4506,Z583,Z583⟩,⟨Z1375,(R Z5152 u84 84),Z1375,Z1375⟩,⟨(R u110 Z2180 110),Z5779,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3491,(R Z7238 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z751 71),(R Z4751 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1653 u94 94),Z5269,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6780,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3756,(R (R Z7407 u44 44) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,Z7456,(R u65 Z26 65)⟩,⟨Z797,Z4780,Z797,Z797⟩,⟨Z1706,Z5304,Z1706,Z1706⟩,⟨(R u114 Z2590 114),(R Z6816 u52 52),(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨Z294,(R Z4130 u84 84),Z7636,Z294⟩,⟨Z1046,Z4953,Z1046,Z1046⟩,⟨Z1903,Z5540,Z1903,Z1903⟩,⟨Z2852,(R Z6944 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R u90 Z472 90),Z4362,(R Z7821 u52 52),(R u90 Z472 90)⟩,⟨Z1206,(R Z5071 u84 84),Z1206,Z1206⟩,⟨Z2061,Z5661,Z2061,Z2061⟩,⟨Z3337,(R Z7126 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z638,Z4578,Z638,Z638⟩,⟨Z1447,Z5211,Z1447,Z1447⟩,⟨(R u110 Z2323 110),Z5832,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3574,(R Z7285 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3939,(R (R Z7483 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),Z4841,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,Z5451,Z1767,Z1767⟩,⟨Z2642,Z6858,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z330 71),(R Z4180 u84 84),(R (R Z7695 u28 28) u52 52),(R u71 Z330 71)⟩,⟨Z1079,Z4981,Z1079,Z1079⟩,⟨(R u54 Z1934 54),Z5569,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2878,(R Z6993 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z522,Z4426,Z522,Z522⟩,⟨(R u57 Z1248 57),(R Z5112 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2081,Z5710,Z2081,Z2081⟩,⟨Z3386,(R Z7165 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z679,Z4654,Z679,Z679⟩,⟨Z1559,Z5231,Z1559,Z1559⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6717,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3632,Z7309,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4022,Z7547,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z895 90),Z4879,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1808,Z5478,Z1808,Z1808⟩,⟨(R u114 Z2695 114),(R Z6891 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u71 Z362 71),Z4212,(R Z7741 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),Z5010,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z5603,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z7045,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,Z4470,Z551,Z551⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5133 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),Z5748,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,(R Z7200 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),Z4736,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1598 127),Z5254,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2438,(R Z6754 u28 28),Z2438,Z2438⟩,⟨Z3707,Z7365,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4074,(R Z7592 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,(R Z4917 u84 84),Z961,Z961⟩,⟨Z1856,Z5512,Z1856,Z1856⟩,⟨Z2761,Z6919,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z415 65),Z4318,Z7769,(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5049,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z5629,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z7075,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z593,Z4526,Z593,Z593⟩,⟨(R Z1389 u123 123),(R Z5157 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2209,Z5784,Z2209,Z2209⟩,⟨Z3505,Z7247,Z3505,Z3505⟩⟩,⟨⟨Z770,(R Z4756 u84 84),Z770,Z770⟩,⟨(R (R Z1658 u94 94) u128 128),Z5274,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u110 Z2495 110),Z6785,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3760,(R Z7413 u28 28),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R (R Z7430 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z779,(R Z4761 u84 84),Z779,Z779⟩,⟨(R u1 Z1672 1),Z5282,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z6794,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4090,Z7607,(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,Z4924,Z969,Z969⟩,⟨(R Z1866 u108 108),Z5522,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2771 u125 125),Z6924,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4330,(R (R Z7783 u44 44) u108 108),(R u65 Z427 65)⟩,⟨Z1187,(R Z5059 u84 84),Z1187,Z1187⟩,⟨Z2035,Z5643,Z2035,Z2035⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7100,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z598 u108 108),Z4540,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u90 Z1421 90),(R Z5170 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2228,Z5794,Z2228,Z2228⟩,⟨Z3519,Z7265,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R Z7466 u52 52),(R u65 Z31 65)⟩,⟨Z803,Z4814,Z803,Z803⟩,⟨(R Z1735 u50 50),Z5421,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z6835 u44 44) u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4144 u84 84),Z7654,(R u71 Z318 71)⟩,⟨Z1058,Z4963,Z1058,Z1058⟩,⟨Z1919,Z5548,Z1919,Z1919⟩,⟨Z2857,(R (R Z6967 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u90 Z483 90),Z4380,(R (R (R Z7838 u44 44) u52 52) u108 108),(R u90 Z483 90)⟩,⟨Z1222,(R Z5094 u84 84),Z1222,Z1222⟩,⟨Z2069,Z5678,Z2069,Z2069⟩,⟨Z3353,Z7146,Z3353,Z3353⟩⟩,⟨⟨Z649,Z4602,Z649,Z649⟩,⟨Z1484,Z5218,Z1484,Z1484⟩,⟨Z2336,Z5845,Z2336,Z2336⟩,⟨Z3593,Z7294,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u84 84),(R (R Z7497 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),Z4847,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z5460,Z1787,Z1787⟩,⟨Z2651,(R (R Z6870 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z335 7),Z4195,Z7713,(R u7 Z335 7)⟩,⟨(R u54 Z1092 54),Z4988,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u110 Z1952 110),Z5581,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2914,(R (R Z7012 u44 44) u108 108),Z2914,Z2914⟩⟩,⟨⟨Z532,Z4438,Z532,Z532⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5118 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2091 57),Z5722,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3417,Z7175,Z3417,Z3417⟩⟩,⟨⟨(R u110 Z691 110),Z4694,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1581,Z5237,Z1581,Z1581⟩,⟨Z2406,Z6726,Z2406,Z2406⟩,⟨Z3645,(R (R Z7328 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z161,Z4036,Z7569,Z161⟩,⟨(R u114 Z909 114),Z4894,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1817,Z5490,Z1817,Z1817⟩,⟨(R u114 Z2704 114),Z6896,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u71 Z367 71),Z4221,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),Z5019,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z5609,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z7058 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4484,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1358,(R Z5141 u84 84),Z1358,Z1358⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5764,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3454,(R Z7217 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z739 71),Z4741,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5260,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2446 127),Z6765,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3716,(R (R Z7384 u44 44) u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,Z7441,(R u1 Z18 1)⟩,⟨Z785,(R Z4766 u84 84),Z785,Z785⟩,⟨(R u65 Z1694 65),Z5289,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6804 u52 52),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z267,Z4108,(R (R Z7614 u44 44) u108 108),Z267⟩,⟨Z982,Z4928,Z982,Z982⟩,⟨(R Z1870 u108 108),Z5530,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6933,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z436,Z4342,Z7802,Z436⟩,⟨Z1197,(R Z5063 u84 84),Z1197,Z1197⟩,⟨Z2044,Z5648,Z2044,Z2044⟩,⟨Z3318,Z7109,Z3318,Z3318⟩⟩,⟨⟨Z620,Z4546,Z620,Z620⟩,⟨Z1427,(R Z5185 u84 84),Z1427,Z1427⟩,⟨(R (R Z2240 u108 108) u123 123),Z5811,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3525,Z7273,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7472 u52 52),(R u1 Z36 1)⟩,⟨Z807,Z4826,Z807,Z807⟩,⟨(R u114 Z1750 114),Z5439,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2632,(R Z6840 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),(R Z4154 u84 84),(R (R Z7674 u44 44) u108 108),(R u71 Z322 71)⟩,⟨Z1070,Z4970,Z1070,Z1070⟩,⟨Z1923,Z5554,Z1923,Z1923⟩,⟨Z2863,Z6976,Z2863,Z2863⟩⟩,⟨⟨Z493,Z4394,(R (R (R Z7849 u44 44) u52 52) u108 108),Z493⟩,⟨(R Z1229 u84 84),(R Z5100 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2074,Z5691,Z2074,Z2074⟩,⟨Z3373,Z7151,Z3373,Z3373⟩⟩,⟨⟨Z653,Z4616,Z653,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),Z5223,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5863,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3613,Z7298,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R (R Z7508 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z859,Z4856,Z859,Z859⟩,⟨Z1793,Z5468,Z1793,Z1793⟩,⟨(R Z2660 u123 123),(R (R (R Z6879 u44 44) u52 52) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z339 7),Z4203,(R (R Z7723 u44 44) u108 108),(R u7 Z339 7)⟩,⟨Z1114,Z4995,Z1114,Z1114⟩,⟨(R u110 Z1959 110),Z5590,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7021,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z541,Z4450,Z541,Z541⟩,⟨(R u121 Z1279 121),(R Z5124 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z5734,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3427,Z7179,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),Z4712,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1586 127),Z5242,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2428,Z6733,Z2428,Z2428⟩,⟨Z3653,Z7337,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z185,(R Z4050 u84 84),Z7577,Z185⟩,⟨Z924,(R Z4904 u84 84),Z924,Z924⟩,⟨Z1825,Z5500,Z1825,Z1825⟩,⟨Z2719,Z6905,Z2719,Z2719⟩⟩,⟨⟨Z386,Z4237,(R (R Z7757 u28 28) u52 52),Z386⟩,⟨(R u7 Z1149 7),Z5033,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z5614,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),(R (R Z7064 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z577,Z4500,Z577,Z577⟩,⟨Z1370,(R Z5148 u84 84),Z1370,Z1370⟩,⟨(R u110 Z2167 110),Z5770,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3471,Z7232,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),Z4746,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,Z5265,Z1638,Z1638⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6770,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3735,Z7399,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R Z7448 u28 28),(R u65 Z22 65)⟩,⟨Z794,Z4773,Z794,Z794⟩,⟨(R u65 Z1701 65),Z5295,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z6811,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z289,Z4116,(R (R Z7627 u44 44) u108 108),Z289⟩,⟨Z1023,Z4933,Z1023,Z1023⟩,⟨Z1894,Z5537,Z1894,Z1894⟩,⟨Z2826,Z6938,Z2826,Z2826⟩⟩,⟨⟨Z458,Z4356,(R (R (R Z7813 u44 44) u52 52) u108 108),Z458⟩,⟨Z1201,(R Z5068 u84 84),Z1201,Z1201⟩,⟨Z2057,Z5658,Z2057,Z2057⟩,⟨Z3326,Z7120,Z3326,Z3326⟩⟩,⟨⟨Z631,Z4570,Z631,Z631⟩,⟨(R u90 Z1436 90),Z5208,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5821,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3547,(R (R Z7279 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3899,(R (R Z7479 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z4838,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1757 114),Z5444,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2637 u52 52),(R (R Z6846 u28 28) u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4170 u84 84),(R Z7689 u28 28),(R u71 Z327 71)⟩,⟨Z1075,Z4977,Z1075,Z1075⟩,⟨Z1928,Z5562,Z1928,Z1928⟩,⟨(R u127 Z2868 127),(R (R Z6988 u44 44) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z514,Z4414,Z514,Z514⟩,⟨(R Z1233 u84 84),(R Z5106 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2078,Z5703,Z2078,Z2078⟩,⟨Z3382,Z7157,Z3382,Z3382⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4638,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,Z5227,Z1553,Z1553⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6713,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3618,(R (R Z7303 u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4010,(R Z7520 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u50 50),Z4872,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1799,Z5473,Z1799,Z1799⟩,⟨(R Z2665 u123 123),Z6887,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z343 7),Z4209,(R (R Z7729 u44 44) u108 108),(R u7 Z343 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5002,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u110 Z1968 110),Z5598,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2941 57),Z7037,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z546,Z4458,Z546,Z546⟩,⟨(R u90 Z1322 90),(R Z5129 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 Z2121 121),Z5744,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3437,Z7195,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),Z4724,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1594 127),Z5247,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2434,Z6748,Z2434,Z2434⟩,⟨Z3665,(R Z7353 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4064,(R Z7586 u52 52),(R Z191 u84 84)⟩,⟨Z938,(R Z4909 u84 84),Z938,Z938⟩,⟨Z1847,Z5506,Z1847,Z1847⟩,⟨Z2735,Z6912,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),Z4244,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z5040,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z5622,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7072 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z584,Z4514,Z584,Z584⟩,⟨Z1378,(R Z5153 u84 84),Z1378,Z1378⟩,⟨(R (R Z2186 u108 108) u122 122),Z5780,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3495,Z7241,Z3495,Z3495⟩⟩,⟨⟨Z758,(R Z4753 u84 84),Z758,Z758⟩,⟨(R (R Z1654 u94 94) u128 128),Z5270,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u110 Z2482 110),Z6781,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3757,(R Z7409 u52 52),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R (R Z7457 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z798,Z4781,Z798,Z798⟩,⟨Z1712,Z5305,Z1712,Z1712⟩,⟨(R u114 Z2596 114),Z6818,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z295,(R Z4132 u84 84),(R (R Z7639 u44 44) u108 108),Z295⟩,⟨Z1051,Z4955,Z1051,Z1051⟩,⟨Z1905,Z5542,Z1905,Z1905⟩,⟨(R u127 Z2853 127),Z6947,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u90 Z476 90),Z4364,(R (R Z7823 u44 44) u108 108),(R u90 Z476 90)⟩,⟨Z1207,(R Z5088 u84 84),Z1207,Z1207⟩,⟨Z2062,Z5663,Z2062,Z2062⟩,⟨Z3339,(R Z7128 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z641,Z4582,Z641,Z641⟩,⟨Z1461,Z5212,Z1461,Z1461⟩,⟨(R u110 Z2325 110),Z5833,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3575,(R (R Z7287 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3947,(R (R (R Z7484 u44 44) u52 52) u108 108),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),Z4842,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,Z5452,Z1770,Z1770⟩,⟨Z2643,(R (R Z6859 u44 44) u108 108),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z331 71),(R Z4182 u84 84),(R Z7696 u28 28),(R u71 Z331 71)⟩,⟨(R u54 Z1080 54),Z4982,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u54 Z1936 54),Z5570,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2888,(R Z6995 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z523,Z4428,Z523,Z523⟩,⟨(R u57 Z1250 57),(R Z5113 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2082,Z5712,Z2082,Z2082⟩,⟨Z3388,(R (R Z7167 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z680,Z4658,Z680,Z680⟩,⟨Z1564,Z5232,Z1564,Z1564⟩,⟨(R u110 Z2396 110),Z6719,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3633,Z7311,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4024,(R (R Z7548 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u114 Z897 114),Z4880,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1813,Z5479,Z1813,Z1813⟩,⟨Z2697,Z6892,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z363 71),Z4214,(R Z7742 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z5012,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z5604,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R (R Z7049 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,Z4472,Z557,Z557⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5134 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2128 121),Z5750,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,Z7203,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),Z4737,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1600,Z5255,Z1600,Z1600⟩,⟨(R u127 Z2439 127),(R (R Z6760 u44 44) u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3708,Z7370,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4076,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z964 u84 84),(R Z4918 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1857,Z5517,Z1857,Z1857⟩,⟨(R (R Z2766 u118 118) u125 125),Z6920,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4320,(R (R Z7772 u44 44) u108 108),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5051,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z5630,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z7077,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R Z594 u108 108),Z4534,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1390 u123 123),(R Z5161 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2210 u44 44),Z5786,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3506,(R Z7248 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z771,(R Z4757 u84 84),Z771,Z771⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨(R (R Z2505 u108 108) u128 128),Z6786,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3762,Z7416,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R Z7434 u28 28),(R u1 Z12 1)⟩,⟨Z780,(R Z4763 u84 84),Z780,Z780⟩,⟨(R u1 Z1678 1),Z5283,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6795,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4092,(R (R Z7608 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z971,Z4925,Z971,Z971⟩,⟨Z1867,Z5523,Z1867,Z1867⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6925,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4334,(R (R (R Z7792 u44 44) u52 52) u108 108),(R u65 Z428 65)⟩,⟨Z1193,(R Z5060 u84 84),Z1193,Z1193⟩,⟨Z2041,Z5644,Z2041,Z2041⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7103 u44 44) u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z599,Z4542,Z599,Z599⟩,⟨(R u90 Z1423 90),(R Z5174 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5799,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3521,Z7266,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,Z7469,(R u65 Z32 65)⟩,⟨Z804,Z4822,Z804,Z804⟩,⟨(R u114 Z1741 114),Z5427,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6836,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4146 u84 84),Z7668,(R u71 Z319 71)⟩,⟨Z1062,Z4964,Z1062,Z1062⟩,⟨Z1920,Z5549,Z1920,Z1920⟩,⟨(R u127 Z2859 127),(R Z6969 u52 52),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u90 Z485 90),Z4382,(R (R Z7843 u44 44) u108 108),(R u90 Z485 90)⟩,⟨Z1223,(R Z5095 u84 84),Z1223,Z1223⟩,⟨Z2070,Z5684,Z2070,Z2070⟩,⟨Z3355,Z7147,Z3355,Z3355⟩⟩,⟨⟨Z650,Z4606,Z650,Z650⟩,⟨Z1485,Z5219,Z1485,Z1485⟩,⟨(R Z2347 u125 125),Z5847,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3595,Z7295,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R Z7499 u52 52),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),Z4849,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z5461,Z1788,Z1788⟩,⟨Z2652,(R (R Z6874 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z336 7),Z4196,(R (R Z7714 u44 44) u108 108),(R u7 Z336 7)⟩,⟨(R Z1097 u30 30),Z4989,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1954,Z5582,Z1954,Z1954⟩,⟨Z2923,Z7017,Z2923,Z2923⟩⟩,⟨⟨Z535,Z4440,Z535,Z535⟩,⟨(R u121 Z1274 121),(R Z5119 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2093 57),Z5728,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3422,Z7176,Z3422,Z3422⟩⟩,⟨⟨(R u110 Z693 110),Z4698,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1582,Z5238,Z1582,Z1582⟩,⟨Z2408,(R (R Z6727 u44 44) u108 108),Z2408,Z2408⟩,⟨Z3647,Z7332,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z162,Z4038,Z7572,Z162⟩,⟨(R u114 (R u90 Z910 90) 114),Z4898,(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨Z1818,Z5491,Z1818,Z1818⟩,⟨(R u114 Z2706 114),(R (R Z6897 u44 44) u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u71 Z368 71),Z4224,(R (R Z7752 u28 28) u52 52),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z5026,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z5610,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z7059,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z573,Z4486,Z573,Z573⟩,⟨(R Z1363 u28 28),(R Z5144 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5765,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3456,Z7222,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),Z4742,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5261,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2449,Z6766,Z2449,Z2449⟩,⟨Z3719,(R (R Z7392 u44 44) u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7442 u52 52),(R u65 Z19 65)⟩,⟨Z787,Z4769,Z787,Z787⟩,⟨(R u65 Z1695 65),Z5290,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z6806,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z268,Z4110,(R (R Z7619 u44 44) u108 108),Z268⟩,⟨(R (R Z992 u28 28) u52 52),Z4929,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1871,Z5532,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6934,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z440,Z4344,(R (R Z7804 u44 44) u108 108),Z440⟩,⟨Z1198,(R Z5064 u84 84),Z1198,Z1198⟩,⟨Z2047,Z5650,Z2047,Z2047⟩,⟨Z3319,Z7110,Z3319,Z3319⟩⟩,⟨⟨Z621,Z4548,Z621,Z621⟩,⟨Z1430,(R Z5187 u84 84),Z1430,Z1430⟩,⟨(R Z2241 u123 123),Z5812,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3528,(R (R Z7274 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7473,(R u1 Z37 1)⟩,⟨Z808,Z4834,Z808,Z808⟩,⟨(R u114 Z1752 114),Z5440,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2633,(R Z6841 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z324 71),(R Z4158 u84 84),(R (R (R Z7683 u44 44) u52 52) u108 108),(R u71 Z324 71)⟩,⟨Z1072,Z4974,Z1072,Z1072⟩,⟨Z1924,Z5555,Z1924,Z1924⟩,⟨Z2864,(R (R Z6978 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z503,Z4396,(R (R (R Z7851 u44 44) u52 52) u108 108),Z503⟩,⟨(R Z1230 u84 84),(R Z5102 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2075,Z5699,Z2075,Z2075⟩,⟨Z3375,Z7153,Z3375,Z3375⟩⟩,⟨⟨Z654,Z4622,Z654,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),Z5224,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5864,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3614,Z7299,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R Z7510 u52 52),(R u65 Z71 65)⟩,⟨Z864,Z4861,Z864,Z864⟩,⟨Z1794,Z5469,Z1794,Z1794⟩,⟨(R Z2661 u123 123),(R (R Z6880 u44 44) u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z340 7),Z4204,(R Z7725 u52 52),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),Z4998,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u110 Z1961 110),Z5594,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R Z2929 u128 128),(R (R Z7027 u44 44) u108 108),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z543,Z4453,Z543,Z543⟩,⟨(R u121 Z1280 121),(R Z5125 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z5735,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3428,Z7183,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),Z4714,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1588 127),Z5243,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2430 127),(R Z6738 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3654,(R (R Z7339 u44 44) u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4052 u84 84),(R Z7578 u28 28),(R Z188 u84 84)⟩,⟨Z926,(R Z4906 u84 84),Z926,Z926⟩,⟨Z1831,Z5501,Z1831,Z1831⟩,⟨(R u54 Z2722 54),Z6906,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z387,Z4238,(R (R (R Z7759 u28 28) u44 44) u108 108),Z387⟩,⟨(R u71 Z1158 71),Z5037,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z5615,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z7068,Z3071,Z3071⟩⟩,⟨⟨Z578,Z4502,Z578,Z578⟩,⟨Z1372,(R Z5149 u84 84),Z1372,Z1372⟩,⟨(R u110 Z2169 110),Z5771,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3472,(R (R Z7234 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),Z4747,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,Z5266,Z1640,Z1640⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6775 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3737,Z7400,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z795,Z4777,Z795,Z795⟩,⟨(R u65 Z1703 65),Z5296,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z6813,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z292,(R Z4122 u84 84),(R (R (R Z7628 u44 44) u52 52) u108 108),Z292⟩,⟨Z1032,Z4934,Z1032,Z1032⟩,⟨Z1898,Z5538,Z1898,Z1898⟩,⟨Z2848,Z6939,Z2848,Z2848⟩⟩,⟨⟨(R Z461 u26 26),Z4358,(R (R Z7814 u44 44) u108 108),(R Z461 u26 26)⟩,⟨Z1203,(R Z5069 u84 84),Z1203,Z1203⟩,⟨Z2058,Z5659,Z2058,Z2058⟩,⟨Z3328,Z7121,Z3328,Z3328⟩⟩,⟨⟨Z635,Z4574,Z635,Z635⟩,⟨Z1439,Z5209,Z1439,Z1439⟩,⟨(R (R Z2318 u46 46) u61 61),Z5829,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,(R Z7281 u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3903 u84 84),Z7480,(R u1 Z41 1)⟩,⟨(R u1 Z817 1),Z4839,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 Z1758 114),Z5445,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2638 u52 52),(R (R Z6852 u44 44) u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4174 u84 84),(R Z7692 u28 28),(R u71 Z328 71)⟩,⟨Z1076,Z4979,Z1076,Z1076⟩,⟨(R u54 Z1930 54),Z5564,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z2869 127),(R Z6990 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z515,Z4416,Z515,Z515⟩,⟨(R Z1234 u84 84),(R Z5108 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2079,Z5705,Z2079,Z2079⟩,⟨Z3384,Z7158,Z3384,Z3384⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4642,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1554,Z5228,Z1554,Z1554⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6715,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3619,Z7304,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4014,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z888 u26 26) u50 50),Z4873,(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨Z1802,Z5476,Z1802,Z1802⟩,⟨(R u114 Z2693 114),Z6888,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u7 Z344 7),Z4210,(R Z7735 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5008,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z1973 u118 118),Z5599,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2946 57),Z7040,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z547,Z4462,Z547,Z547⟩,⟨(R u90 Z1328 90),(R Z5130 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2123 121),Z5745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3439,(R (R Z7198 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z719 7),(R Z4733 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1595 127),Z5249,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2435 127),Z6749,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3668,(R Z7357 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4068,Z7587,(R Z192 u84 84)⟩,⟨Z940,(R Z4911 u84 84),Z940,Z940⟩,⟨Z1848,Z5510,Z1848,Z1848⟩,⟨Z2757,(R (R Z6913 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z402 1),Z4246,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u1 Z402 1)⟩,⟨(R u71 Z1167 71),Z5047,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z5623,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z7073,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z586,Z4518,Z586,Z586⟩,⟨Z1379,(R Z5154 u84 84),Z1379,Z1379⟩,⟨Z2189,Z5781,Z2189,Z2189⟩,⟨Z3498,(R (R Z7244 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z759,(R Z4754 u84 84),Z759,Z759⟩,⟨(R (R Z1655 u94 94) u128 128),Z5272,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u110 Z2484 110),Z6782,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3758,Z7411,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,Z7461,(R u65 Z28 65)⟩,⟨Z800,Z4782,Z800,Z800⟩,⟨Z1713,Z5307,Z1713,Z1713⟩,⟨(R u114 Z2602 114),Z6820,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z296,(R Z4134 u84 84),(R Z7646 u28 28),Z296⟩,⟨Z1053,Z4956,Z1053,Z1053⟩,⟨Z1909,Z5544,Z1909,Z1909⟩,⟨Z2854,(R (R Z6955 u44 44) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u90 Z478 90),Z4372,(R (R Z7827 u44 44) u108 108),(R u90 Z478 90)⟩,⟨Z1210,(R Z5089 u84 84),Z1210,Z1210⟩,⟨Z2064,Z5668,Z2064,Z2064⟩,⟨Z3341,(R Z7132 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z644,Z4584,Z644,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),Z5214,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u110 Z2330 110),Z5835,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3579,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R (R Z7485 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),Z4844,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z5454,Z1773,Z1773⟩,⟨Z2645,(R (R Z6865 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z332 71),(R Z4184 u84 84),Z7698,(R u71 Z332 71)⟩,⟨Z1082,Z4983,Z1082,Z1082⟩,⟨Z1937,Z5577,Z1937,Z1937⟩,⟨(R u54 Z2894 54),(R Z6996 u28 28),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z525,Z4430,Z525,Z525⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5115 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2083,Z5713,Z2083,Z2083⟩,⟨Z3390,(R (R (R Z7168 u44 44) u52 52) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u110 Z682 110),Z4662,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1574,Z5233,Z1574,Z1574⟩,⟨Z2401,Z6720,Z2401,Z2401⟩,⟨Z3635,Z7320,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4030,(R (R Z7557 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 (R u90 Z899 90) 114),Z4885,(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨Z1814,Z5484,Z1814,Z1814⟩,⟨Z2698,Z6893,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z364 71),Z4216,(R Z7743 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z5014,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5605,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z7054,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4474,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5135 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2131,Z5757,Z2131,Z2131⟩,⟨Z3447,Z7204,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),Z4738,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5256,Z1606,Z1606⟩,⟨(R u127 Z2441 127),Z6761,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3710,(R (R Z7373 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4080,(R (R Z7595 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z966 u84 84),(R Z4919 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1860,Z5518,Z1860,Z1860⟩,⟨(R (R Z2767 u118 118) u125 125),Z6921,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4322,Z7777,(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5052,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,Z5634,Z2024,Z2024⟩,⟨(R u127 Z3257 127),(R (R Z7078 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z595 u108 108),Z4537,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1391 u123 123),(R Z5162 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2212 u44 44),Z5791,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3510,(R Z7252 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z774,(R Z4758 u84 84),Z774,Z774⟩,⟨(R u1 Z1663 1),Z5278,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6788,Z2507,Z2507⟩,⟨Z3763,(R (R Z7419 u44 44) u108 108),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36360 ok36360)
