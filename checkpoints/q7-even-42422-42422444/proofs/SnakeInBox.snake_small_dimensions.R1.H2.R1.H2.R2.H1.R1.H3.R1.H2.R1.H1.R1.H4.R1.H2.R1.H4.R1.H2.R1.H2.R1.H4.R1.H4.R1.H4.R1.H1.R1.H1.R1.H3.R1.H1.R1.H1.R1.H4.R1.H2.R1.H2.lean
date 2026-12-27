import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s38019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 7674737351848366751806) (lf 90117)) (node (lf 14966841503) (lf 8855464059666025971736) (lf 14966841503) (lf 14966841503)) (node (lf 1630403) (lf 112163608428616) (lf 1630403) (lf 1630403)) (node (lf 23891607653) (lf 7969903241739952013320) (lf 23891607653) (lf 23891607653))) (node (node (lf 7527046286980976582794) (lf 102266795638791) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282355879) (lf 131951865233436) (lf 12282355879) (lf 12282355879)) (node (lf 12175202411205714526218) (lf 126458065109076) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856913457) (lf 7969714097152671875092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46731190509573) (lf 131950455947350) (lf 46731190509573) (lf 46731190509573)) (node (lf 1450033) (lf 1116991671688151092) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 16108044400) (lf 132505178595529) (lf 132505178595529)) (node (lf 3326221) (lf 8191327228716233981974) (lf 3326221) (lf 3326221))) (node (node (lf 119309428007061) (lf 7379508360984463310872) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974297) (lf 1117004870257147980) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307448473) (lf 8781280757807751200776) (lf 119311307448473) (lf 119311307448473)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 1105931) (lf 8191291226307494019142) (lf 1597579)) (node (lf 106113677910173) (lf 8264952078723155656732) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369609417) (lf 8486529204579442917448) (lf 15369609417) (lf 15369609417)) (node (lf 135805189808295) (lf 7305586270103599759372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 12483354710) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 7822320301741961707564) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1117018059967332438) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 7969885233938512265236) (lf 1859763) (lf 1859763))) (node (node (lf 954862087250813074) (lf 1080987063388209163) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106114751766673) (lf 131953475846196) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 114358605185036) (lf 14698586323) (lf 14698586323)) (node (lf 3408153) (lf 7674737332057157451802) (lf 3408153) (lf 3408153))) (node (node (lf 120407060603027) (lf 954865385785163800) (lf 120407060603027) (lf 120407060603027)) (node (lf 9150449853405433594008) (lf 1117015865373425760) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122060489244826) (lf 7305586267904576503816) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490121) (lf 8191327237512327004198) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1630343) (lf 10201653272) (lf 1071978764487688286) (lf 1630343)) (node (lf 8265006124671624741008) (lf 105563585773596) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 113812943986883) (lf 13690912844) (lf 113812943986883) (lf 113812943986883)) (node (lf 13282160193960349040712) (lf 8191102043237306908684) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5436219409) (lf 12886007872) (lf 5436219409) (lf 5436219409)) (node (lf 8633913991695749628042) (lf 123156845821996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 128658297274470) (lf 6375989323) (lf 6375989323)) (node (lf 136905708208312) (lf 7969714098252183502870) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 819738705199775878) (lf 15435874315) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 6863008549520194945170) (lf 116560447045686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118761551708308) (lf 108862389141536) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162407) (lf 7305703374689027883040) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635340) (lf 900803494129762328) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405495) (lf 109964048269376) (lf 106115691405495) (lf 106115691405495)) (node (lf 123160269275294) (lf 7969714090555602108424) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391829) (lf 101166881767472) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155211) (lf 94567060389932) (lf 1155211) (lf 1155211)) (node (lf 15369347235) (lf 8486511165991677591580) (lf 15369347235) (lf 15369347235)) (node (lf 57730333810761) (lf 1117009263874195540) (lf 57730333810761) (lf 57730333810761)) (node (lf 1648378493358686254) (lf 972854492306014220) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10134659219) (lf 13690830859) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 105565196386356) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1053968771943546980) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))) (node (node (lf 10330573015638421454856) (lf 702645110525100056) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 135802505339063) (lf 131953610063926) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106505241) (lf 13288407110) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178801) (lf 855771897110446112) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 119856968679448) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 14631305280) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 891813890416492552) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391845) (lf 972886383511928902) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 8781541996272953114686) (lf 286731)) (node (lf 35736342732825) (lf 8855473066865280729112) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 8855392028460266979400) (lf 13624729795) (lf 13624729795)) (node (lf 23891607653) (lf 936823496263729160) (lf 23891607653) (lf 23891607653))) (node (node (lf 385055) (lf 918834388602028086) (lf 385055) (lf 385055)) (node (lf 127005875364007) (lf 8412535047308448284716) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 131955623329876) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792662138928) (lf 8191102047635353419796) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 86321931657363) (lf 125358956404836) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446957) (lf 14631206964) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 87970057289736) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260687) (lf 1071939182069088278) (lf 3260687) (lf 3260687))) (node (node (lf 7969714099905612644488) (lf 8855247886883911794712) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 136902151184567) (lf 14228602964) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930329) (lf 828743704423596040) (lf 136904298930329) (lf 136904298930329)) (node (lf 3473729) (lf 1071957877524906022) (lf 3473729) (lf 3473729)))) (node (node (node (lf 873787397950750854) (lf 819738704125280280) (lf 8781623065464292442182) (lf 873787397950750854)) (node (lf 106113677893785) (lf 9150395794262824747036) (lf 106113677893785) (lf 106113677893785)) (node (lf 125358017413314) (lf 125357748158536) (lf 125358017413314) (lf 125358017413314)) (node (lf 1108012517094375590) (lf 7010456379322219577356) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695919) (lf 126456320548966) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 8265060173910305767468) (lf 102816082665643) (lf 102816082665643)) (node (lf 182524299550732) (lf 1117019159478976598) (lf 182524299550732) (lf 182524299550732)) (node (lf 16712130743) (lf 7969930269934786052116) (lf 16712130743) (lf 16712130743))) (node (node (lf 47830836387863) (lf 15033524320) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174817457) (lf 12483739702) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 82473304375316) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 8781587012478017601562) (lf 3162395) (lf 3162395))) (node (node (lf 120409073901723) (lf 7822284261949826400280) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 1117018064396681316) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 675614717875765256) (lf 1826911) (lf 1826911)) (node (lf 3293515) (lf 7305703380186586021930) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205138888510980100) (lf 954848891969896476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368227) (lf 8486457122796149047324) (lf 1368227) (lf 1368227)) (node (lf 927851487757353094) (lf 1053968770332934220) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407411765419) (lf 792710507210866700) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940557) (lf 1008916276754251848) (lf 14026940557) (lf 14026940557)) (node (lf 1351106279510458380) (lf 15704883244) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 1917146) (lf 7449862223) (lf 7449862223)) (node (lf 1974497) (lf 828753600967917590) (lf 1974497) (lf 1974497))) (node (node (lf 18143619768341) (lf 1916939) (lf 18143619768341) (lf 18143619768341)) (node (lf 20669964308) (lf 12214517814) (lf 20669964308) (lf 20669964308)) (node (lf 52232641372183) (lf 130852622024736) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 792721502327144480) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 918817892639277080) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372703) (lf 112163071557696) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 828753600028393480) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539285) (lf 891809490222497840) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1155085) (lf 11543085067) (lf 1155085) (lf 1155085)) (node (lf 1876149) (lf 123155772080156) (lf 1876149) (lf 1876149)) (node (lf 12101532535098593321030) (lf 8412724220483030745172) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 132507192058063) (lf 828744804740546580) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 1080992568731107428) (lf 62128917192781) (lf 62128917192781)) (node (lf 3547567) (lf 7969849206241004863510) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462613) (lf 8855139800492854706200) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 1080969476168351808) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 14496366680) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326257) (lf 7969903254934091546656) (lf 3326257) (lf 3326257))) (node (node (lf 4228112407) (lf 1080947480969527320) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 8855446067257749012544) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101272225) (lf 999900281473581064) (lf 15101272225) (lf 15101272225)) (node (lf 3539301) (lf 972888582535184458) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 8191327250706466537534) (lf 548899)) (node (lf 53328528744465) (lf 15704719384) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235375299) (lf 128656282927176) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 999873891047030792) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 1026920779659116598) (lf 1187975) (lf 1187975)) (node (lf 1368201) (lf 12483657772) (lf 1368201) (lf 1368201)) (node (lf 120410416439491) (lf 1026943867054456918) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194289) (lf 7969786154746709934100) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108525670547) (lf 1785863) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161333678096) (lf 8855464075059188760628) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085524113) (lf 9127657480) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195157) (lf 720660609754202138) (lf 3195157) (lf 3195157))) (node (node (lf 7969822190145161560200) (lf 7822239225953552613400) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953526453) (lf 123159933567072) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454554264) (lf 7969660047360073564168) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3457347) (lf 7674737338654227218470) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1105927) (lf 954846692946640920) (lf 936859780147445834) (lf 1105927)) (node (lf 123708011454621) (lf 1026922980091658268) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 1080992566852059208) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 6493974566855176880140) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 1523847) (lf 2214731789) (lf 2214731789)) (node (lf 129205167038635) (lf 116559775957036) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027432077) (lf 16107044950) (lf 14027432077) (lf 14027432077)) (node (lf 206716307046488) (lf 1071938082557460500) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 84023517546408279848181766) (lf 15301640199) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550840499) (lf 8855301946572114755638) (lf 12550840499) (lf 12550840499)) (node (lf 186922882998292) (lf 118757188632596) (lf 186922882998292) (lf 186922882998292)) (node (lf 3293467) (lf 7305658338692754096160) (lf 3293467) (lf 3293467))) (node (node (lf 8043618172539944263818) (lf 8412580072309605793816) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816283967642) (lf 15436562534) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913153249393488019486) (lf 6125039683181291503624) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457357) (lf 7453376411968333201450) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13490069641) (lf 1026906486276390940) (lf 13490069641) (lf 13490069641)) (node (lf 11476983971) (lf 1026906483659030556) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 131955086458956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857655943338) (lf 7453376395475658784780) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879587985) (lf 1080973870792310856) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292621) (lf 7822239241346715402292) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 8855464099248444571744) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 8191102048734865047574) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233367) (lf 16107044875) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416622741) (lf 9150593966940080570422) (lf 12416622741) (lf 12416622741)) (node (lf 53332287348821) (lf 118759067680816) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244331) (lf 936849888300892192) (lf 3244331) (lf 3244331))) (node (node (lf 87971467575444) (lf 954846689658306584) (lf 87971467575444) (lf 87971467575444)) (node (lf 864796144299327662) (lf 116561118134336) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1585320401457315872) (lf 7969741112153366380552) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3318163) (lf 8781623053369664536624) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000834017446539126980612) (lf 98965106901044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239724199971) (lf 125354795368476) (lf 30239724199971) (lf 30239724199971)) (node (lf 119311039013063) (lf 9150593983432754987092) (lf 119311039013063) (lf 119311039013063)) (node (lf 1080995317913796814) (lf 675621314945531924) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14161240211) (lf 14227767307) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 8265096207105371308084) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 131956697071716) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260681) (lf 7969885235038023893014) (lf 3260681) (lf 3260681))) (node (node (lf 119307817394327) (lf 7822194189957278826520) (lf 119307817394327) (lf 119307817394327)) (node (lf 7010591510958326464662) (lf 1008916280176803912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 5903588682303826657288) (lf 66526963769417) (lf 66526963769417)) (node (lf 3506485) (lf 8191327234213792120864) (lf 3506485) (lf 3506485))) (node (node (lf 10805829783) (lf 14630977560) (lf 10805829783) (lf 10805829783)) (node (lf 12953575585) (lf 125357211287616) (lf 12953575585) (lf 12953575585)) (node (lf 15772459235) (lf 7969849198544423469064) (lf 15772459235) (lf 15772459235)) (node (lf 3342697) (lf 114361558171728) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 7969903275824812474438) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 9150359765465805717532) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295867587) (lf 14631370824) (lf 14295867587) (lf 14295867587)) (node (lf 131407143526567) (lf 666609717644263436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 1116992772206690358) (lf 1302667) (lf 1302667)) (node (lf 1515697) (lf 8265006130714777223212) (lf 1515697) (lf 1515697)) (node (lf 8043708269824413548682) (lf 15033172054) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 972878684514615316) (lf 2023651) (lf 2023651))) (node (node (lf 117110136316053) (lf 1026943869403299936) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686383) (lf 9150620987438333214772) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 96766418878476) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3227927) (lf 7674638252865355120666) (lf 3227927) (lf 3227927))) (node (node (lf 87421711769747) (lf 8855256894083166552088) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 136354073100408) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 6124994647185017716744) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260743) (lf 7674755353052736733222) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 1026904286984699928) (lf 8781623070961850581072) (lf 581639)) (node (lf 7084274890716363292816) (lf 8486367050803601473564) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 56630687948871) (lf 131954818023496) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 7969714092754625363980) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473609) (lf 954868683179196480) (lf 3288473609) (lf 3288473609)) (node (lf 6862972516324592599178) (lf 128657491591212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 128658163056740) (lf 5436465223) (lf 5436465223)) (node (lf 16712130777) (lf 6272613643467817746454) (lf 16712130777) (lf 16712130777))) (node (node (lf 100615985504407) (lf 1080990363466727526) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388643) (lf 8412634131997808754742) (lf 12282388643) (lf 12282388643)) (node (lf 14564368595) (lf 118757322850326) (lf 14564368595) (lf 14564368595)) (node (lf 3211553) (lf 7305676353091263610912) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 9150449835259330035736) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 16107651184) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269373646) (lf 7010483398720960593928) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260753) (lf 891813893100847152) (lf 3260753) (lf 3260753)))) (node (node (node (lf 106507) (lf 10469212171) (lf 106507) (lf 106507)) (node (lf 15235113123) (lf 1026940572277702684) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 1026937269984608340) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897071) (lf 891789699013197836) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 13422362635) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 1080966177230815284) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 15705309280) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 855785094336987158) (lf 3227907) (lf 3227907))) (node (node (lf 48929945329673) (lf 6641530511643681980440) (lf 48929945329673) (lf 48929945329673)) (node (lf 170428463505446) (lf 125356540198966) (lf 170428463505446) (lf 170428463505446)) (node (lf 53332287348809) (lf 14899675230) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440941) (lf 1071957877122252832) (lf 3440941) (lf 3440941))) (node (node (lf 1302559) (lf 8486457120597125791768) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 12885606464) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025179345) (lf 7674638242969750470664) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473761) (lf 999903583229689918) (lf 3473761) (lf 3473761)))) (node (node (node (lf 112711552966797) (lf 12080021511) (lf 112711552966797) (lf 112711552966797)) (node (lf 88859811120685952352403462) (lf 126454307012636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270217) (lf 9150611997831264501844) (lf 14564270217) (lf 14564270217)) (node (lf 1080995317645164718) (lf 6125039689778361270292) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29139004497941) (lf 123154362794070) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 9150539922645040398388) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 9150666050922397696102) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195149) (lf 909809595080851478) (lf 3195149) (lf 3195149))) (node (node (lf 88520954912905) (lf 8855211858086892765208) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651826838) (lf 112162668986444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493385) (lf 7453115184498247565320) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522871) (lf 1071944679627227168) (lf 3522871) (lf 3522871))) (node (node (lf 12819095707) (lf 8855446045267516456984) (lf 12819095707) (lf 12819095707)) (node (lf 12953460897) (lf 9150666030031676768320) (lf 12953460897) (lf 12953460897)) (node (lf 15772442819) (lf 7969885227341442498568) (lf 15772442819) (lf 15772442819)) (node (lf 3309935) (lf 122058139566174) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 7969885257028256448574) (lf 155653)) (node (lf 8191210140627843104918) (lf 9150611964845915668504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 954873077937373256) (lf 1663171) (lf 1663171)) (node (lf 23891607653) (lf 909801898499457032) (lf 23891607653) (lf 23891607653))) (node (node (lf 918828892453707914) (lf 102266795638795) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15503581351) (lf 136349911810076) (lf 15503581351) (lf 15503581351)) (node (lf 1486230763019452426) (lf 1117021364676395092) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 62129856716849) (lf 8191075026037589147668) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 131948912230411) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622125) (lf 12080300084) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 16644915320) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162383) (lf 972859989864153110) (lf 3162383) (lf 3162383))) (node (node (lf 119307817394313) (lf 8264952076524132401176) (lf 119307817394313) (lf 119307817394313)) (node (lf 136901614297269) (lf 116560715497556) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026649) (lf 5534689829625983565832) (lf 136903762026649) (lf 136903762026649)) (node (lf 3375425) (lf 972878685722574886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 702645113813434392) (lf 936857581124190278) (lf 1335443)) (node (lf 123705863954589) (lf 8412526031313100505116) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674953) (lf 1053967670552854600) (lf 15369674953) (lf 15369674953)) (node (lf 1108016365720846534) (lf 675616916899020812) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695879) (lf 14631256203) (lf 1695879) (lf 1695879)) (node (lf 10994466657705893576714) (lf 900814489246040108) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 15301640278) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 8191246162823429537812) (lf 1728691) (lf 1728691))) (node (node (lf 954862087519248530) (lf 1117015861950873696) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132504104607917) (lf 136351522422836) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 118756651761676) (lf 14295916739) (lf 14295916739)) (node (lf 3424537) (lf 891797395594592282) (lf 3424537) (lf 3424537))) (node (node (lf 120409073885339) (lf 1026922979823222808) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 15033909344) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489179290) (lf 7674521149379438624776) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162443) (lf 972868785957175334) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 10200743947) (lf 1122313) (lf 1122313)) (node (lf 8265006124671490523280) (lf 8855337961075482624028) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127007083520195) (lf 9150593979034708475980) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282196226605860044872) (lf 747674510937079820) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9731940489) (lf 12885426187) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 1053967668673806380) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1080990369036763238) (lf 7449731147) (lf 7449731147)) (node (lf 2040049) (lf 8191075027137100775446) (lf 2040049) (lf 2040049))) (node (node (lf 819742003801809030) (lf 15436177510) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1482805) (lf 1008906378532274230) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 114359947362336) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211559) (lf 7674638256163890004000) (lf 3211559) (lf 3211559))) (node (node (lf 1279038238836817932) (lf 8265042148516679974936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405487) (lf 8486421113790339317824) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610177917086) (lf 8191075019440519381000) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424597) (lf 7305766433879904206896) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1269899) (lf 1080958476085461003) (lf 1269899) (lf 1269899)) (node (lf 15369412771) (lf 1053965468576776220) (lf 15369412771) (lf 15369412771)) (node (lf 48933703852041) (lf 14227783764) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192090855) (lf 999876090070286348) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403094675) (lf 116557292945492) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 7527172400960118521908) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 8855473108646722584676) (lf 53331750412365) (lf 53331750412365)) (node (lf 3449251) (lf 101165136936982) (lf 3449251) (lf 3449251))) (node (node (lf 10330573015638421438472) (lf 8412417942723020161048) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 135802102669479) (lf 136351656640566) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 118760812511306) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211569) (lf 7674737335355692335136) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 1008889885857857560) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8412724209487914467392) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321377) (lf 909828288926007304) (lf 15101321377) (lf 15101321377)) (node (lf 3424613) (lf 999907981276201030) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 7969930293024530235454) (lf 548875)) (node (lf 53328528777241) (lf 9150620972045170425880) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 9150539933640156676168) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 8191327221019652587528) (lf 1876195) (lf 1876195))) (node (node (lf 647215) (lf 954863185621057590) (lf 647215) (lf 647215)) (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 136353669906516) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657386792661942320) (lf 747678908983590932) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 99516071190675) (lf 125358956118027) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672337) (lf 8855446060660679245876) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 108860778528776) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293455) (lf 828750302701420570) (lf 3293455) (lf 3293455))) (node (node (lf 7969822190145161576596) (lf 9150395792063801491480) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 131953878499414) (lf 12416639129) (lf 12416639129)) (node (lf 136903761928345) (lf 7305577260705321746440) (lf 136903761928345) (lf 136903761928345)) (node (lf 3506497) (lf 7305766428382346068006) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 102264783036440) (lf 999907975907491910) (lf 872488965)) (node (lf 123705863938201) (lf 98966515908636) (lf 123705863938201) (lf 123705863938201)) (node (lf 125358554284226) (lf 8855473093253559795784) (lf 125358554284226) (lf 125358554284226)) (node (lf 1108016365720617126) (lf 7453178237092054122508) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7600842271574581133446) (lf 15704997899) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204361732267) (lf 8855355984270085161004) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027432139) (lf 15435874390) (lf 14027432139) (lf 14027432139)) (node (lf 16577781943) (lf 936830093333495828) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 1035953267681312868) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686353) (lf 981890284097372214) (lf 16174686353) (lf 16174686353)) (node (lf 981901281160872082) (lf 87970862596116) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195163) (lf 972862188887408666) (lf 3195163) (lf 3195163))) (node (node (lf 120409073868947) (lf 864774697110732824) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454634) (lf 15302344804) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690001999) (lf 8781325793804024987656) (lf 53332690001999) (lf 53332690001999)) (node (lf 3342667) (lf 891813892698193962) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205143287027277830) (lf 85770967367708) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400995) (lf 8855392004271011168284) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 126457528238156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129207851638955) (lf 891813890684928012) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715081) (lf 1026930675263766600) (lf 10805715081) (lf 10805715081)) (node (lf 164929764409356) (lf 9150666019036560490540) (lf 164929764409356) (lf 164929764409356)) (node (lf 14027448523) (lf 1117024663613931632) (lf 14027448523) (lf 14027448523)) (node (lf 1974465) (lf 7305658333195195957270) (lf 1974465) (lf 1974465))) (node (node (lf 13745439023113) (lf 1917067) (lf 13745439023113) (lf 13745439023113)) (node (lf 20669964308) (lf 14631223350) (lf 20669964308) (lf 20669964308)) (node (lf 1540282755513507862) (lf 12349390886) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3326247) (lf 8781442900588476366880) (lf 3326247) (lf 3326247))) (node (node (lf 86322065875085) (lf 8412634115505134338072) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309487) (lf 954868679890862144) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332689952801) (lf 7305658325498614562824) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359063) (lf 7969930285327948841008) (lf 3359063) (lf 3359063)))) (node (node (node (lf 42334217805837) (lf 819754097288069172) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369412781) (lf 8486529180390187106332) (lf 15369412781) (lf 15369412781)) (node (lf 14027399367) (lf 8486511196778003169364) (lf 14027399367) (lf 14027399367)) (node (lf 132507192058031) (lf 7305586274501646270484) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 1080980467862077524) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 8855355988668131672116) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395921) (lf 1117021365750136932) (lf 53331750395921) (lf 53331750395921)) (node (lf 3178761) (lf 8191210135125922136086) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507029) (lf 9150287705672744402968) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 12886425664) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 130856380121176) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391797) (lf 909815092638990368) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 1116976278525362200) (lf 6375596055) (lf 6375596055)) (node (lf 12953575609) (lf 9150593972437638709312) (lf 12953575609) (lf 12953575609)) (node (lf 15101206689) (lf 101164197412872) (lf 15101206689) (lf 15101206689)) (node (lf 3178857) (lf 111063023288394) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 972881980096708670) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 9150666008041444212760) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758963907) (lf 1080973869248593992) (lf 13758963907) (lf 13758963907)) (node (lf 57731273252903) (lf 828743704692031500) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302673) (lf 1026920779927552054) (lf 1302673) (lf 1302673)) (node (lf 12416589991) (lf 7822284272944942678060) (lf 12416589991) (lf 12416589991)) (node (lf 129206509461699) (lf 128657893621846) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507191877809) (lf 792714905257377812) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136283283) (lf 1785991) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 9150611980239078457396) (lf 11879702701) (lf 11879702701)) (node (lf 132505178546321) (lf 81373255860236) (lf 132505178546321) (lf 132505178546321)) (node (lf 3227925) (lf 7305658335394219212826) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 819738700836945944) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 125358956822628) (lf 106115288703129) (lf 106115288703129)) (node (lf 1117012018828214424) (lf 8191020976244990836744) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3162439) (lf 7969885243834116915238) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 83571944112152) (lf 972888577166475338) (lf 73735)) (node (lf 106113677861009) (lf 1116994972639232028) (lf 106113677861009) (lf 106113677861009)) (node (lf 47833655337027) (lf 1117021363871088712) (lf 47833655337027) (lf 47833655337027)) (node (lf 66528037642343) (lf 828750301761896460) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473613) (lf 1523723) (lf 3288473613) (lf 3288473613)) (node (lf 102816082649251) (lf 1008900880974135340) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362968260748) (lf 16643981398) (lf 114362968260748) (lf 114362968260748)) (node (lf 25233924200) (lf 6125012669280108625942) (lf 25233924200) (lf 25233924200))) (node (node (lf 84023517546408279781031942) (lf 15301927012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 9150449851752004452406) (lf 12148170915) (lf 12148170915)) (node (lf 186922882998292) (lf 87970996813846) (lf 186922882998292) (lf 186922882998292)) (node (lf 3391773) (lf 7969741125347505913888) (lf 3391773) (lf 3391773))) (node (node (lf 8043618172539877081226) (lf 8486367048604578218008) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 136355146842232) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1576312102153994270) (lf 6272613635771236352008) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3490125) (lf 7674737340853250474026) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13490135177) (lf 1035913685262712860) (lf 13490135177) (lf 13490135177)) (node (lf 12013854883) (lf 128653330137116) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 136353133035596) (lf 1646665) (lf 1646665)) (node (lf 129207784521898) (lf 7674737324360576057356) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14027071633) (lf 1117002667811340360) (lf 14027071633) (lf 14027071633)) (node (lf 11611234445) (lf 100067638165556) (lf 11611234445) (lf 11611234445)) (node (lf 13893198023) (lf 125359358771296) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 747680008495218710) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346057) (lf 16107266160) (lf 48929945346057) (lf 48929945346057)) (node (lf 101167217918100) (lf 123157516910646) (lf 101167217918100) (lf 101167217918100)) (node (lf 48934106603593) (lf 13289062470) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260715) (lf 972878685319921696) (lf 3260715) (lf 3260715))) (node (node (lf 87971467575436) (lf 981901277200547864) (lf 87971467575436) (lf 87971467575436)) (node (lf 864796144299327646) (lf 119859653034048) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457250336) (lf 8191102041038283653128) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342687) (lf 891817192172601406) (lf 3342687) (lf 3342687)))) (node (node (node (lf 95118293082253) (lf 1026919680415924276) (lf 95118293082253) (lf 95118293082253)) (node (lf 10846928735012479320070) (lf 1053968767111708700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125705) (lf 123159530176596) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080995317913796782) (lf 828747003763834900) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7748434236364146507923) (lf 14228217940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 8412670159695316156468) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 136354743648356) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293449) (lf 8191246163922941165590) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462601) (lf 774702704563159064) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 1080973874214862920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 6124949611188743929864) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522869) (lf 972865487422292000) (lf 3522869) (lf 3522869))) (node (node (lf 12819112095) (lf 8412724187497681911832) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 8855473088855513284672) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 8191210127429340741640) (lf 15772475619) (lf 15772475619)) (node (lf 3211631) (lf 999917876880851032) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 8191264204709729747014) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 94568469331996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369609411) (lf 1053965471529566280) (lf 15369609411) (lf 15369609411)) (node (lf 127008828350631) (lf 5903633720499123699724) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 12214919222) (lf 1433739) (lf 1433739)) (node (lf 1450121) (lf 1053947877464211500) (lf 1450121) (lf 1450121)) (node (lf 8634004080183119200394) (lf 1035953265466703958) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023635) (lf 999900282278887444) (lf 2023635) (lf 2023635))) (node (node (lf 117110136348821) (lf 1026943867054456843) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 126455917625396) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609906966672) (lf 12349177868) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3277079) (lf 792718203792261146) (lf 3277079) (lf 3277079))) (node (node (lf 102815008792731) (lf 9150404799263056248856) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 1786042) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 6272568599774962565128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293511) (lf 909818391173873702) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 1035911486239457304) (lf 999913473465630800) (lf 1122439)) (node (lf 8264866511433774596240) (lf 1053947876390469660) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 98530627489893313900199942) (lf 136352864600136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 8191075021639542636556) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957257) (lf 105562176667712) (lf 5435957257) (lf 5435957257)) (node (lf 8633859947400709554314) (lf 14631141420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 1080989269525135460) (lf 6376005711) (lf 6376005711)) (node (lf 16712130745) (lf 6493974572352735019030) (lf 16712130745) (lf 16712130745))) (node (node (lf 100615985488019) (lf 1117019160485757030) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 112162400469046) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 10067181590) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244321) (lf 8191120068630932701216) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 105563317338136) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432179870104141854) (lf 16644522104) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1008928926708908190) (lf 7305631303900850290696) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293521) (lf 936849889374634032) (lf 3293521) (lf 3293521)))) (node (node (node (lf 221195) (lf 810742499986800684) (lf 221195) (lf 221195)) (node (lf 1417379) (lf 1080983767806246940) (lf 1417379) (lf 1417379)) (node (lf 57730333745223) (lf 1035944469373567060) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503521126143398363182) (lf 8781541968785162420236) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1543675923) (lf 13422911560) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 12483723316) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 9150666047623862812768) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 891813891356016662) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233353) (lf 6715317487938654404632) (lf 48930482233353) (lf 48930482233353)) (node (lf 170428463505430) (lf 8855473083357955145782) (lf 170428463505430) (lf 170428463505430)) (node (lf 66526963769431) (lf 1507432) (lf 66526963769431) (lf 66526963769431)) (node (lf 3457325) (lf 7674701306558673305632) (lf 3457325) (lf 3457325))) (node (node (lf 2214846491) (lf 8855392002071987912728) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 1008926176184107072) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 7969786148149640167432) (lf 15101321433) (lf 15101321433)) (node (lf 3490145) (lf 104465953521726) (lf 3490145) (lf 3490145)))) (node (node (node (lf 774704907479523466) (lf 12080701492) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745419427) (lf 1117021360918298652) (lf 11745419427) (lf 11745419427)) (node (lf 119311039013001) (lf 125358553464916) (lf 119311039013001) (lf 119311039013001)) (node (lf 1076488969238724782) (lf 828750302298767380) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46731190542357) (lf 125353386082390) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 116560312827956) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 131956831289446) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244301) (lf 7969930271034297679894) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349909) (lf 9150359763266782461976) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653868811560468630) (lf 1026932877709574220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930389) (lf 7674476113383164837896) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162431) (lf 792724800862027814) (lf 3162431) (lf 3162431))) (node (node (lf 14966579355) (lf 9150593950447406153752) (lf 14966579355) (lf 14966579355)) (node (lf 869299194036617376) (lf 131954281152576) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442787) (lf 8191246156226359771144) (lf 15772442787) (lf 15772442787)) (node (lf 3342703) (lf 1071978769453793374) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 8191246185913173721150) (lf 286725)) (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 8265096218100487585864) (lf 1728707) (lf 1728707)) (node (lf 23891607653) (lf 7969930263337716285448) (lf 23891607653) (lf 23891607653))) (node (node (lf 647185) (lf 864791193073483830) (lf 647185) (lf 647185)) (node (lf 15503646887) (lf 98967589650476) (lf 15503646887) (lf 15503646887)) (node (lf 113813212455107) (lf 15705210964) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454063665) (lf 720657311219318804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83417800140907063963435012) (lf 136348502523990) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446959) (lf 128657491656756) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178579145) (lf 136355548954736) (lf 132505178579145) (lf 132505178579145)) (node (lf 3211535) (lf 8781623039076013375510) (lf 3211535) (lf 3211535))) (node (node (lf 119309428072601) (lf 8412526029114077249560) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953526455) (lf 1026937275756085332) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930377) (lf 5903624711100845686792) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408193) (lf 999900283486847014) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 774702707851493400) (lf 8191327255104513048646) (lf 1597587)) (node (lf 106113677910169) (lf 8486313007608072929308) (lf 106113677910169) (lf 106113677910169)) (node (lf 15369674957) (lf 8855464086054305038408) (lf 15369674957) (lf 15369674957)) (node (lf 1108016365720846502) (lf 6272586616372495335436) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433759) (lf 125356808634375) (lf 1433759) (lf 1433759)) (node (lf 10994466657705893576714) (lf 8265042159511796252716) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 182524299550794) (lf 128658296324182) (lf 182524299550794) (lf 182524299550794)) (node (lf 135255098540210) (lf 891794097059708948) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 954862087519273109) (lf 15033491552) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 132503030833297) (lf 918836590779400246) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 9396092940) (lf 14295916691) (lf 14295916691)) (node (lf 3490073) (lf 7674755346455666966554) (lf 3490073) (lf 3490073))) (node (node (lf 102815008776339) (lf 1080966175351767064) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 128658162794596) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410617757850) (lf 7969669054559328321544) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195211) (lf 999890383721447462) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 810733703893778460) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1335331) (lf 109961632350236) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 123158993305676) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411962059) (lf 7453250294686092181516) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715085) (lf 954873081225707592) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131661) (lf 125355869110316) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 15436824678) (lf 6375989319) (lf 6375989319)) (node (lf 2040033) (lf 720658410730946582) (lf 2040033) (lf 2040033))) (node (node (lf 819742003734659206) (lf 136355146457208) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2523189) (lf 1026920777310191670) (lf 2523189) (lf 2523189)) (node (lf 52232775720983) (lf 118757993938976) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227943) (lf 7969786161343779700768) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305586188) (lf 9150485864056349065240) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691405471) (lf 1053954475876253760) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 720650714149552136) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 7674737344151785357360) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1400971) (lf 1116987274648551468) (lf 1400971) (lf 1400971)) (node (lf 1482925) (lf 8855446047466539712540) (lf 1482925) (lf 1482925)) (node (lf 57729796874249) (lf 128657491918932) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192090831) (lf 5903633724897170210836) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 1008922873824018516) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 8855337974269622157364) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 9150621013826612281444) (lf 53331750395977) (lf 53331750395977)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023))) (node (node (lf 88520954929301) (lf 8486204919017992585240) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802102669463) (lf 954868686601748544) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 118761215164496) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244337) (lf 7969885240535582031904) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 1026904284635775000) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 8486511185782886891584) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101272273) (lf 936849886690279432) (lf 15101272273) (lf 15101272273)) (node (lf 3457381) (lf 108864000032838) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 8191291221909447508030) (lf 286739)) (node (lf 53330676293661) (lf 126454038577176) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 116561655005256) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 972852293282758664) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 100064618528822) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450151) (lf 918836590108311596) (lf 1450151) (lf 1450151)) (node (lf 129206375243971) (lf 131956025983062) (lf 129206375243971) (lf 129206375243971)) (node (lf 1657386792259289136) (lf 7969759133148945661972) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 117108257235091) (lf 126458468032614) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215908654132681342992) (lf 123157382692916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178579089) (lf 118756383326216) (lf 132505178579089) (lf 132505178579089)) (node (lf 3326223) (lf 7010483408616565243930) (lf 3326223) (lf 3326223))) (node (node (lf 7969822186296669536392) (lf 98966247473176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711622839) (lf 136351925076054) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454554312) (lf 7453151213295266594824) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522881) (lf 855775195645329446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 102264783069208) (lf 8781650087062056714310) (lf 1409359877)) (node (lf 106113677893777) (lf 7822239228152575868956) (lf 106113677893777) (lf 106113677893777)) (node (lf 125358554316994) (lf 9150620998433449492552) (lf 125358554316994) (lf 125358554316994)) (node (lf 62129454243941) (lf 7674539165976971395084) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 136351925198968) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 954857684774584364) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 1917014) (lf 114912724082829) (lf 114912724082829)) (node (lf 136356019617974) (lf 972858890352525332) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 84022336846697872777953286) (lf 1080989263955099748) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497320592) (lf 8265006136212335362102) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 12349243412) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 999883786651680794) (lf 3244315) (lf 3244315))) (node (node (lf 6862900449933387776138) (lf 981890282084106264) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454618) (lf 128658297012326) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690001951) (lf 5903651732698609958920) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391821) (lf 972878685991010346) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10268844169) (lf 1008892087498440732) (lf 10268844169) (lf 10268844169)) (node (lf 1466531) (lf 9150539909450900865052) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 15705145420) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857656139978) (lf 972878683977744396) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 11879456905) (lf 1035937874518523976) (lf 11879456905) (lf 11879456905)) (node (lf 164929965760524) (lf 131952938975276) (lf 164929965760524) (lf 164929965760524)) (node (lf 14027448519) (lf 16107913328) (lf 14027448519) (lf 14027448519)) (node (lf 1843393) (lf 7674593214670058078230) (lf 1843393) (lf 1843393))) (node (node (lf 48929945346069) (lf 1117024658043895920) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622771) (lf 8412724203990356328502) (lf 12416622771) (lf 12416622771)) (node (lf 1540279456911376406) (lf 108863462883376) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3162411) (lf 855785095008075808) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 9150503878454858579992) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 981901279884902464) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287299617) (lf 7453232278088559411208) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162463) (lf 936845486496284720) (lf 3162463) (lf 3162463)))) (node (node (node (lf 80999653353768227677749252) (lf 900818890580885556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125356406571170) (lf 8855464061865049227292) (lf 125356406571170) (lf 125356406571170)) (node (lf 14564270279) (lf 1053965472334872660) (lf 14564270279) (lf 14564270279)) (node (lf 131407411994831) (lf 7969669061156398088212) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 112162266251316) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 15705342052) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211529) (lf 855766399552307222) (lf 3211529) (lf 3211529))) (node (node (lf 88520954929289) (lf 85772107743256) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322663) (lf 954873084648259656) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972287513) (lf 5534653800828964536328) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424565) (lf 936836690403262496) (lf 3424565) (lf 3424565))) (node (node (lf 6375858207) (lf 10201251864) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 123158187999296) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976446263456) (lf 1071957875511640072) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3228009) (lf 972891881070067792) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1071961172301643838) (lf 1138823)) (node (lf 53330676293649) (lf 131951596797976) (lf 53330676293649) (lf 53330676293649)) (node (lf 14295834819) (lf 1117002666804428872) (lf 14295834819) (lf 14295834819)) (node (lf 61029808136231) (lf 7010429357724455305228) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 1035927978913873974) (lf 1433745) (lf 1433745)) (node (lf 11879637129) (lf 864785692227010604) (lf 11879637129) (lf 11879637129)) (node (lf 129207314800843) (lf 1080987063388209238) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174948529) (lf 891813891221798932) (lf 16174948529) (lf 16174948529))) (node (node (lf 99516339658901) (lf 1785867) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 125356405981236) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966728) (lf 84671790792716) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3162391) (lf 8191102050933888303130) (lf 3162391) (lf 3162391))) (node (node (lf 10404098780955983101962) (lf 8412535036313332006936) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136902151184565) (lf 15705260218) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454455960) (lf 666607518621007880) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3211591) (lf 8191246172719034187814) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 119856969080856) (lf 8191327260602071187536) (lf 188423)) (node (lf 123705863905425) (lf 12483526684) (lf 123705863905425) (lf 123705863905425)) (node (lf 47834058006599) (lf 15705112648) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243913) (lf 7010483400919983849484) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957261) (lf 1523851) (lf 5435957261) (lf 5435957261)) (node (lf 129205167055019) (lf 1116987273641639980) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 15034171488) (lf 1695823) (lf 1695823)) (node (lf 25233924184) (lf 7305604289999667413014) (lf 25233924184) (lf 25233924184))) (node (node (lf 87421443301523) (lf 15301640203) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170899) (lf 105565330604086) (lf 12148170899) (lf 12148170899)) (node (lf 22817710100) (lf 12349259798) (lf 22817710100) (lf 22817710100)) (node (lf 3440925) (lf 8191102054232423186464) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 1053947876122034200) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1917114) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 6493974564656153624584) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178833) (lf 936842187961401386) (lf 3178833) (lf 3178833)))) (node (node (node (lf 900803498022609030) (lf 1116978478555529244) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15235080355) (lf 1116978477548617756) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 119860995211348) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071985919098699946) (lf 7969885229540465754124) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14027202705) (lf 13422362631) (lf 14027202705) (lf 14027202705)) (node (lf 11879686285) (lf 918836590645182516) (lf 11879686285) (lf 11879686285)) (node (lf 14966972619) (lf 1053968771675111520) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 828755799991205910) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 16644104312) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 8486529194683838267446) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 13960151120) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309867) (lf 999900283084193824) (lf 3309867) (lf 3309867))) (node (node (lf 86321998758028) (lf 8265096191712208519192) (lf 86321998758028) (lf 86321998758028)) (node (lf 864796144299262110) (lf 128655746056256) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12986944728738332016672) (lf 747672311913824264) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408225) (lf 936853188446388286) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112710479126669) (lf 1080962874132037643) (lf 112710479126669) (lf 112710479126669)) (node (lf 10847144907794593103878) (lf 8855473069064303984668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564335817) (lf 8486529211176512684116) (lf 14564335817) (lf 14564335817)) (node (lf 8855513644349823500462) (lf 7010456383720266088468) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 14630838358) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 8486457135990288580660) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298454544) (lf 1080992568865325158) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326217) (lf 891795196571336726) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507017) (lf 8264916047727113371672) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925142) (lf 1117002671233892424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 6493884492663606050824) (lf 66526963769369) (lf 66526963769369)) (node (lf 3359031) (lf 8781623044573571514400) (lf 3359031) (lf 3359031))) (node (node (lf 14966595743) (lf 8486511163792654336024) (lf 14966595743) (lf 14966595743)) (node (lf 12953526449) (lf 126456722931776) (lf 12953526449) (lf 12953526449)) (node (lf 15504007363) (lf 855758702970912776) (lf 15504007363) (lf 15504007363)) (node (lf 3244399) (lf 118759604682840) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204363) (lf 83571943604235) (lf 909835983359918150) (lf 1204363)) (node (lf 87046201075363972919787536) (lf 6715425576528734748700) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369674947) (lf 9150593976835685220424) (lf 15369674947) (lf 15369674947)) (node (lf 135805726941383) (lf 6124994649384040972300) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 109963646132296) (lf 1695883) (lf 1695883)) (node (lf 1515657) (lf 9150449846254446313516) (lf 1515657) (lf 1515657)) (node (lf 8634058123378647646346) (lf 128658162090070) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023603) (lf 101165002719252) (lf 2023603) (lf 2023603))) (node (node (lf 810733705035423890) (lf 1035951068658057312) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879686289) (lf 15704948788) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906933904) (lf 104463000387596) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3293463) (lf 972878684917268506) (lf 3293463) (lf 3293463))) (node (node (lf 120407194837147) (lf 100065759117336) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 1026943872825852000) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 6493929528659879837704) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342663) (lf 8191291208715307974694) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 1080947482513244184) (lf 999917871512141912) (lf 1237127)) (node (lf 8265006124671624773784) (lf 8855301932278463594524) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98531217785703672605851654) (lf 116561923440716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 720652913172807692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 1035933476472012864) (lf 3288604689) (lf 3288604689)) (node (lf 8633913991695816810634) (lf 8855446056262632734764) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 1117018066544164964) (lf 7449747535) (lf 7449747535)) (node (lf 136905775325369) (lf 828750302432985110) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6715326495144419672198) (lf 15435874311) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824099) (lf 954863182332723254) (lf 12550824099) (lf 12550824099)) (node (lf 14295916693) (lf 91270202834976) (lf 14295916693) (lf 14295916693)) (node (lf 3277089) (lf 765699904562872352) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 7527172385566955733016) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893667069982) (lf 7822320312737077985344) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269373598) (lf 7453205256490795139080) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342673) (lf 972878686393663536) (lf 3342673) (lf 3342673)))) (node (node (node (lf 352267) (lf 900814492534374444) (lf 352267) (lf 352267)) (node (lf 1482915) (lf 14631010332) (lf 1482915) (lf 1482915)) (node (lf 48933166964745) (lf 128657088233556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648379043718479918) (lf 7969903243938975268876) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1812111379) (lf 112159246434380) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 8412580087702768582708) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 131956428636256) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 936849887629803542) (lf 3318163) (lf 3318163))) (node (node (lf 10330573015638421454868) (lf 7379400274593406222360) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 170427993604118) (lf 126456051843126) (lf 170427993604118) (lf 170427993604118)) (node (lf 53332287348761) (lf 130854635290686) (lf 53332287348761) (lf 53332287348761)) (node (lf 3506477) (lf 7969849211738563002400) (lf 3506477) (lf 3506477))) (node (node (lf 2214846487) (lf 9150539907251877609496) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 128657491755072) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179297) (lf 792708308187611144) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 1071961177267748926) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918820095555379338) (lf 12080021515) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12282290339) (lf 15704752156) (lf 12282290339) (lf 12282290339)) (node (lf 972891882211819656) (lf 8855473099850629562452) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1974385) (lf 7010483405318030360596) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 125351037157387) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 1008905279020646452) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 136354877866086) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260685) (lf 8191291199919214952470) (lf 3260685) (lf 3260685))) (node (node (lf 119307817394325) (lf 94568200896536) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115288719541) (lf 1035940076964331596) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493337) (lf 7969624018563054534664) (lf 123709622493337) (lf 123709622493337)) (node (lf 3277119) (lf 855785095410728998) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 123155503644696) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 136352327729216) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 891787499989942280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408241) (lf 130854232637544) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 891817186803892286) (lf 548869)) (node (lf 35736342749209) (lf 1053968766843273240) (lf 35736342749209) (lf 35736342749209)) (node (lf 1859779) (lf 1053958874459701320) (lf 1859779) (lf 1859779)) (node (lf 2916453) (lf 8191291192222633558024) (lf 2916453) (lf 2916453))) (node (node (lf 385035) (lf 900819990092513334) (lf 385035) (lf 385035)) (node (lf 127005875298467) (lf 837769597792206892) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 9150666041026793046100) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662138960) (lf 7305658332095684329492) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 83418980732527781374738436) (lf 1106006) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605713) (lf 1080983769416859700) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724066449) (lf 82472499068936) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244303) (lf 999881587628425238) (lf 3244303) (lf 3244303))) (node (node (lf 6789122479188201341064) (lf 8486313005409049673752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 1080980471284629588) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622395033) (lf 6124985639985762959368) (lf 123709622395033) (lf 123709622395033)) (node (lf 3440961) (lf 101166210678822) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 810731504870522904) (lf 972886378143219782) (lf 1597603)) (node (lf 88521223381137) (lf 8855247889082935050268) (lf 88521223381137) (lf 88521223381137)) (node (lf 116561924391106) (lf 9150611991234194735176) (lf 116561924391106) (lf 116561924391106)) (node (lf 1071983720075411622) (lf 828747003226963980) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695903) (lf 125356808953956) (lf 1695903) (lf 1695903)) (node (lf 1342097980609806346) (lf 109962706092076) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1495239061920104460) (lf 1080990361923141718) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712130791) (lf 909808495569223700) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 15033171979) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 1026922981836488758) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 130851279847436) (lf 14698569923) (lf 14698569923)) (node (lf 3522841) (lf 936833391868379162) (lf 3522841) (lf 3522841))) (node (node (lf 120407194820755) (lf 12483493912) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 1080989267377651812) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 8191029983444245594120) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244363) (lf 8781650069469870669862) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760533807327459983364) (lf 819740903148535836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2886000675) (lf 8412670146501176623132) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 125358016593996) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407411962027) (lf 7305703363693911605260) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456909) (lf 109960223178824) (lf 11879456909) (lf 11879456909)) (node (lf 164929965760554) (lf 126455380754476) (lf 164929965760554) (lf 164929965760554)) (node (lf 7449731143) (lf 131957100593264) (lf 7449731143) (lf 7449731143)) (node (lf 2040001) (lf 8781370837496880168982) (lf 2040001) (lf 2040001))) (node (node (lf 1253401) (lf 1916935) (lf 1253401) (lf 1253401)) (node (lf 20669964308) (lf 1116992771199778870) (lf 20669964308) (lf 20669964308)) (node (lf 48934106488855) (lf 10738270240) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260711) (lf 8191147090228696973344) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 109961363914776) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372719) (lf 9150503900445091135552) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018385) (lf 8781370829800298774536) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490133) (lf 7969885249331675054128) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1663115) (lf 11543830572) (lf 1663115) (lf 1663115)) (node (lf 1876141) (lf 9150593952646429409308) (lf 1876141) (lf 1876141)) (node (lf 57730333745161) (lf 14631469140) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192090799) (lf 6124994653782087483412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 1026937272333533268) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 9150485879449511854132) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 126459138850916) (lf 62127843418185) (lf 62127843418185)) (node (lf 3514795) (lf 7305766419586253045782) (lf 3514795) (lf 3514795))) (node (node (lf 84122774184073) (lf 1053928084912439320) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 105565599219776) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 13959495760) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309873) (lf 891800694129475616) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 1035911484024733720) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 1053965470992695360) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622460577) (lf 972878683709308936) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506533) (lf 1071965575314260038) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 936853183077679166) (lf 548883)) (node (lf 35736342700049) (lf 1117021360649863192) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161633475) (lf 1008916274136924232) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 8781623031379431981064) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187979) (lf 1008906381149601846) (lf 1187979) (lf 1187979)) (node (lf 1515687) (lf 1116994973712973868) (lf 1515687) (lf 1515687)) (node (lf 129207314784459) (lf 1785942) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194321) (lf 828759098391920660) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516339626131) (lf 136354072682616) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914795126800) (lf 8486529193584326639668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353737) (lf 122054918258696) (lf 132506252353737) (lf 132506252353737)) (node (lf 3178773) (lf 7969714100451206758426) (lf 3178773) (lf 3178773))) (node (node (lf 7969822190145161576584) (lf 837769596450029592) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136901614297241) (lf 1523798) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008925627771322520) (lf 7674512142180183867400) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3547567) (lf 8781505954281794551846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 900803497418096664) (lf 8191291228506517274698) (lf 1409392645)) (node (lf 123705863938193) (lf 8412535038512355262492) (lf 123705863938193) (lf 123705863938193)) (node (lf 125358554317000) (lf 126457259802696) (lf 125358554317000) (lf 125358554317000)) (node (lf 66527500755045) (lf 7969687071156861091852) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 1523719) (lf 1140957193) (lf 1140957193)) (node (lf 129204227498147) (lf 9150539918246993887276) (lf 129204227498147) (lf 129204227498147)) (node (lf 13758980237) (lf 1117024657037197398) (lf 13758980237) (lf 13758980237)) (node (lf 2039929) (lf 999880488116797460) (lf 2039929) (lf 2039929))) (node (node (lf 84023517438318590189256710) (lf 1117018060974129252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 8412580088802280210486) (lf 12282405043) (lf 12282405043)) (node (lf 22817734741) (lf 108861583835156) (lf 22817734741) (lf 22817734741)) (node (lf 3277083) (lf 828753601639006240) (lf 3277083) (lf 3277083))) (node (node (lf 8043492070650799079562) (lf 8265006119719660945432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155389082) (lf 1117019163908309094) (lf 104466155389082) (lf 104466155389082)) (node (lf 1576312652513787934) (lf 7674539163777948139528) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3440973) (lf 101166479114282) (lf 3440973) (lf 3440973)))) (node (node (node (lf 110511187435657) (lf 1026906486007955484) (lf 110511187435657) (lf 110511187435657)) (node (lf 1859747) (lf 116558702215196) (lf 1859747) (lf 1859747)) (node (lf 1035941177416278150) (lf 9150666036628746534988) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130857656139946) (lf 101164465848332) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14026940553) (lf 128656283328584) (lf 14026940553) (lf 14026940553)) (node (lf 11879686315) (lf 136350985551916) (lf 11879686315) (lf 11879686315)) (node (lf 14966989007) (lf 16644784248) (lf 14966989007) (lf 14966989007)) (node (lf 136355549806784) (lf 7969741119849947774998) (lf 136355549806784) (lf 136355549806784))) (node (node (lf 18143619768329) (lf 16107233392) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170901) (lf 8486511180285328752694) (lf 12148170901) (lf 12148170901)) (node (lf 1777753) (lf 111062486171696) (lf 1777753) (lf 1777753)) (node (lf 3195179) (lf 891813892027105312) (lf 3195179) (lf 3195179))) (node (node (lf 720662262378037388) (lf 112160387203096) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7084410014100092207262) (lf 9150539929242110165056) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457315920) (lf 7674593206973476683784) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277151) (lf 972874283515314224) (lf 3277151) (lf 3277151)))) (node (node (node (lf 81000833945388945089052676) (lf 954862086109429812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1368103) (lf 9150611967044938924060) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 8855446078252865290324) (lf 13490512009) (lf 13490512009)) (node (lf 131407411994799) (lf 8191029990041315360788) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 14228185172) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 954862082821095476) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 9150666049822886068324) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227913) (lf 7674737329858134196246) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349911) (lf 7379472332187444281368) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802505322647) (lf 109963645730888) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865689) (lf 5682227753418909384712) (lf 66526426865689) (lf 66526426865689)) (node (lf 3473717) (lf 8781587015776552484896) (lf 3473717) (lf 3473717))) (node (node (lf 10805829787) (lf 1080983767537811480) (lf 10805829787) (lf 10805829787)) (node (lf 12953575601) (lf 1053967670015983680) (lf 12953575601) (lf 12953575601)) (node (lf 15504023779) (lf 7305766411889671651336) (lf 15504023779) (lf 15504023779)) (node (lf 3309929) (lf 999913478834339920) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 7674755370644922777670) (lf 1204359)) (node (lf 87045020344130017658339344) (lf 136349643374616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369576643) (lf 13422477384) (lf 15369576643) (lf 15369576643)) (node (lf 131407143526599) (lf 7969660049559096819724) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 1080963975187660854) (lf 1695889) (lf 1695889)) (node (lf 12416508041) (lf 981890283426283564) (lf 12416508041) (lf 12416508041)) (node (lf 129207314768067) (lf 1117015860944044118) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507124760752) (lf 936849887495585812) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117108525703317) (lf 1785995) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460911) (lf 8855473082258443518004) (lf 12953460911) (lf 12953460911)) (node (lf 8265082710607389065360) (lf 87970325725196) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211543) (lf 7674611231267590848538) (lf 3211543) (lf 3211543))) (node (node (lf 1270031589404983306) (lf 8486322012608304431128) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416622745) (lf 131956026589296) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187708924056) (lf 5903633718300100444168) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3227975) (lf 891803992664358950) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 1008889888475185176) (lf 972891875701358672) (lf 319495)) (node (lf 123708011454617) (lf 8412580074508629049372) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687899719) (lf 9150666034429723279432) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 7305631306099873546252) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731785) (lf 900825487650652224) (lf 2214731785) (lf 2214731785)) (node (lf 129205167022243) (lf 11543429164) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 1035953273251348580) (lf 5436465227) (lf 5436465227)) (node (lf 206716307046488) (lf 6125039690877872898070) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 100615582834835) (lf 15301959780) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856883) (lf 8265042165009354391606) (lf 12550856883) (lf 12550856883)) (node (lf 186922882998292) (lf 108861718052886) (lf 186922882998292) (lf 186922882998292)) (node (lf 3473693) (lf 747685506053357600) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236565) (lf 8855301930079440338968) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211743) (lf 1117024661466447984) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195679) (lf 828750301493461000) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244369) (lf 972870984980430890) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138699) (lf 10470088732) (lf 1138699) (lf 1138699)) (node (lf 12013887651) (lf 10469687324) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 1008922871206690900) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 8191246158425383026700) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252833928) (lf 13422878792) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634470540) (lf 1026922981702271028) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 126458870415456) (lf 16040714443) (lf 16040714443)) (node (lf 3219847) (lf 7969786155846221561878) (lf 3219847) (lf 3219847))) (node (node (lf 48930482233365) (lf 16643981323) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307581975) (lf 8855464076158700388406) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 14497022040) (lf 48934106603545) (lf 48934106603545)) (node (lf 3391789) (lf 101165808025632) (lf 3391789) (lf 3391789))) (node (node (lf 87971467526284) (lf 8412670144302153367576) (lf 87971467526284) (lf 87971467526284)) (node (lf 864796144030826654) (lf 1116998268757917760) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401054597152) (lf 828759097586614280) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440993) (lf 972881985465417790) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552868493) (lf 1116991672695062580) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144912193109417990) (lf 9150620974244193681436) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027399305) (lf 8855464092651374805076) (lf 14027399305) (lf 14027399305)) (node (lf 1080995317913600174) (lf 7969687075554907602964) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 29139004465171) (lf 14630436875) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 8855392017465150701620) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461164236816) (lf 15705358438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3178765) (lf 8781541974282720559126) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007063) (lf 8412490000317058220056) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 13423296584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 828739306377019400) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424567) (lf 999887085186564128) (lf 3424567) (lf 3424567))) (node (node (lf 10671579287) (lf 1053965468308340760) (lf 10671579287) (lf 10671579287)) (node (lf 12953526433) (lf 15705047104) (lf 12953526433) (lf 12953526433)) (node (lf 15504007331) (lf 7674737322161552801800) (lf 15504007331) (lf 15504007331)) (node (lf 3285391) (lf 1071975470918910040) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 9060401163) (lf 7969930297422576746566) (lf 1335435)) (node (lf 88521357631641) (lf 7084360458003596869660) (lf 88521357631641) (lf 88521357631641)) (node (lf 14295867593) (lf 123158724870216) (lf 14295867593) (lf 14295867593)) (node (lf 135805726941351) (lf 828744804203675660) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 116560715898964) (lf 1302663) (lf 1302663)) (node (lf 101166882275464) (lf 105564659515436) (lf 101166882275464) (lf 101166882275464)) (node (lf 8634058124478159274122) (lf 1080989262411497558) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859795) (lf 7674737328758622568468) (lf 1859795) (lf 1859795))) (node (node (lf 954848893111279762) (lf 1080987064931844192) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16174686381) (lf 9150666023434607001652) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609772716176) (lf 108861046964236) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3326231) (lf 101165405372442) (lf 3326231) (lf 3326231))) (node (node (lf 102814874558611) (lf 918836588766134296) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 1080987068354396256) (lf 16711622809) (lf 16711622809)) (node (lf 122060489244874) (lf 828744803935240200) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424585) (lf 936839988938145830) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1368199) (lf 1116976279532273688) (lf 1071975465952804952) (lf 1368199)) (node (lf 8265006124671624773776) (lf 9150449837458353291292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768159698950) (lf 1117004865827684428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 7305658327697637818380) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436088337) (lf 1116998269764829248) (lf 5436088337) (lf 5436088337)) (node (lf 8633913990596238000266) (lf 9150593961442522431532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 15302606948) (lf 5302214727) (lf 5302214727)) (node (lf 16711884985) (lf 7305631311597431685142) (lf 16711884985) (lf 16711884985))) (node (node (lf 711652314142883974) (lf 15436144742) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824083) (lf 9150539923744552026166) (lf 12550824083) (lf 12550824083)) (node (lf 14564368533) (lf 12349341728) (lf 14564368533) (lf 14564368533)) (node (lf 3326241) (lf 828759099197227040) (lf 3326241) (lf 3326241))) (node (node (lf 1279039888305635348) (lf 7822320290746845429784) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1432179319744348190) (lf 900825484362317888) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1008928926708908190) (lf 7674566185375712411656) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375445) (lf 999900284157935664) (lf 3375445) (lf 3375445)))) (node (node (node (lf 614411) (lf 954857688062918700) (lf 614411) (lf 614411)) (node (lf 1876131) (lf 8412724189696705167388) (lf 1876131) (lf 1876131)) (node (lf 57729259986953) (lf 1080980466318360660) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503521126143398363182) (lf 936825695286984716) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812127763) (lf 1117004866834595916) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 8855301945472603127860) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 136354475212896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326211) (lf 972878684648833046) (lf 3326211) (lf 3326211))) (node (node (lf 10330573011789929414664) (lf 7822122132363240767512) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091735) (lf 9150666024534118629430) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 118760544075846) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522861) (lf 8191210140623480274976) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 116558433779736) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 1080983770222166080) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321425) (lf 855785093397463048) (lf 15101321425) (lf 15101321425)) (node (lf 3539297) (lf 936857586492899398) (lf 3539297) (lf 3539297)))) (node (node (node (lf 918828891648401546) (lf 12080734260) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15503515811) (lf 9150666010240467468316) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 9150621005030519259220) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 7305631310497920057364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465157) (lf 126452897726550) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715651750) (lf 1080962874132316212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573321) (lf 1117024664687673456) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293453) (lf 936831192845123606) (lf 3293453) (lf 3293453))) (node (node (lf 119307280490633) (lf 6715425574329711493144) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639157) (lf 1080976073238118476) (lf 12416639157) (lf 12416639157)) (node (lf 136903762026697) (lf 630578721601978376) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309887) (lf 891813892429758502) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 8486529178191163850776) (lf 14966579351) (lf 14966579351)) (node (lf 177026338701379) (lf 9150503904843137646664) (lf 177026338701379) (lf 177026338701379)) (node (lf 1876069) (lf 7674755336560062316552) (lf 1876069) (lf 1876069)) (node (lf 3441009) (lf 7453376422963449479230) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p38019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427284fc065213d1266033849881070184041407f80c201fa24dc06709351276033849c851700fc14542c180ca0b0215cc06505710aee03282ba857b019415e505780ca415a15fc065057d112e020844a827b00f409e4145807a051202ac03b00a901f6030807c81030184040413f807a04fa825c063209506be03181ae835b018c0d6444d80821132227c041089d41f6204907ca08b00fc822516b82d2459a891d123008945a62fc8028a2cf03840a0c03d02811d6e401875a8e9f02e43a7516583e2050e01e8142a25f44bc1df4451808211428b1c5dd22c307d42e0515fa10e17028aec0d30a311dfe3e8877e8f571e043d54729902a1ca28adc0db029204b28acc0250859455e0718028a2ab07c40555153826e03ca82cc06520b11c2617b867a84eb00dc13a408d8e1202328a8c0d5099a02aa8a7c0d5229b133c055514b862e02aa8a4c3190155451e3c986eaa28b0e2c1b947418e82023286ec2e121b91e563ca87a5902e1e928a1c06505d602aa381c033011a1c0c40a86eb0092001486f4325864a02aa8a0c0d1047543ee04690fb025d44fe1b583d8893f019c24f513d807e0bb4055513b86ae1c7289cc02b00e11b6e05c84c50c261b6a3dac7b509e11c36386808ca26f023438188150dd6012289ac033029e04ba36dc45f00661b6a88cc14f223144ce381808ca1bf437c13a512fa25e0232898c12b171d440e3778764809700cc02550e7829e02dc16d871c8e9300cc86b471d80661c743e8874904e6003400290e68e3b00cc379871d22051d063a08276a25f1c243bec7f70ef91d563e88754a25b02a428e512b807a07fc09f512984960b5a3cec7810f39449e3bf87d10e611c16382808ca24b445c1f25123a1f2085a890c6ef0df5447e0fc911d85de0f52151c05d0545446e0f781d6a23300cc05b81dd042e04b438c873a8dff1d543e886fe80f7018406382d500f5445e40587868dbb1b743de46e78dce1f1a28fc51f0ba1202e406880a8e171c2c04647c190321f0288ac62f1749444e0fc83d8a22318bc82a50f3818a43ca887c4d10155443606186e0a20f024c04c807a8e9b20543a64745900a1d1287cc73b0ddf2014377474f806e1d3a87ac0d30bce090286cc0a707b1433e1a28797a19e1aca3a7c02d00891be640b86f88e87436418742a580ba00dc1239107054a1d0c40b874e8e8343e43a246e180c201ea36ec08d0dc21c32369c7410e921b4c36e86eb0f3643d2383c70701191b6e04687030e0e1b4c36d86eb0f2e43d687a8048a21720143cb510983fa00f41af8142a20f091c13a510587fa152421f5103808a000c09647638df2205c3b1510180ce43fe26580aaa1fb43ec04650f7a1ee023238cc8050e3143ee38c90f9900a1c1a87bc709210204b23b3c6dd0ecd43d6003843ca1e701840e6807a8e2b205438a50d7808a023486b86ea8e5f1fdc39750f188d610a2871d0e30e8143be0f1812ca1db20543a0472b902e1caa3c9c8150f2543ae046872b102e1c12874c3ed07a906c603181b08daf023438286d70e56065238dc71b0fee1d1a873c12d008a439638a90e3902a1baa388c8170e2141ee033907aa1c31b743a450df8e92023436e870a8367018c0d950dd848e09ca0d9c0e90365436e18690d9811a1d8486bc8150e05200604a83d88dcb1b9440050d592e6157c4b743d380c606ca1e8c3d3014a0f423bcc0a707a91ba6374877884ab094c12a86a49def3bdc76586111de91b9e3738810a1a7082c2e850d18c6e1ac2867c8090ed720643b546e390161b8c3c383dea19b034c11f50cb865e0d4a864c20107aa431e05485c0a18b0e3c36050c3849e00a2860c7db0dce42fe3c583e09037084c1f0478386b61e0c3bac81b0ee942f63e088190fa942ee10683e0a173089c08b81d08edb1db41f086e30f0d42de1cb90b2a16b014c23e50b3866204641a950b182560d6a857c7350f8720343e150ad81de1a92392c6e70e491f2e40d87caa1570eb41d7833d057542a685186a4a14f1cd4852c80d0ed9428e01180250bf9428612c82f70575427e17a82b8a13b0bcc15d509b8d6242662e7851f901620343eb45158a2a025c28f50978aa614ba84ac025084d424e1d683b100ca092c17a82baa1230d3c072811ca0c71024831508f80ce134c204849ea11b038408e508ba116381422b8df8a1174214704845b1bed42263a088150ec11dee40a877aa10f025c053823aa10b118422a8dfc8893010422450838076032c0bc8054a1031fdc38d507f813a028c014424f849a093c352507d8082134c224507b89aa127a83cc351023941de26e80aa8a57039c29550758d4e1b02839c025080a101c091834f0d4941c606581f102da08ea837c0cb0076060c23c80548f9b20543e6506d81c2047a121c091013e08fa11ec243012608f2835c4cf0a3941a6052823ea0cf0344196506585e219e2831c06709a6126282fc0670806417a2dec4cd008211ac200844a8b7316f405385b8a0c300ec067847700a9417e25584cb093141761318028a0b715d435a505985ee0af282bc2510571415635990538c06414640487e190321f82827c6a30d360e2c142837689ff13fc28880aaa09b158c35a504b81e206ba637d04b18de155464a504b8ab6159c62f50498a461494014504786121a32822c25105e60a2a821c309058d310e27384ed1885) (ReplayFast.packedGroup 6 0x14c48f7c3470f931dcc3e44f0d80c2018c0e94e7d8a42169271ac4e108f938a601584bf23dd38567148e151cfa06ec71a4e299c523c32374c35b0d6a1ba440952998a3a12ca94bc06100c608ac0e95295803a02640a250538dce14c273ad0530d6138a673a81bd1c5138560db81b91c294a4e0dd8e38a1cb4394096425784ae0964352529180ba0b64385528f8b82024c28d44838f2a120a946c0d50a354a2e26183fd0c2a10fa944c05f09821e8a943c2e503da1c1a942c0b3017a35c2941c1f9074e06b2940c1f3015549fe0fa80aaa4fb0bac167927b84960ae293cc02524ca412408f4c2b8c7a18e46154c258c6618dc3178c24a4ef40fc7d18615204d49d631c9054a4e749b40558063076149c6344926f8dca203a8f4d1e9087546f60f191bca37702bc01591b30bc2145c0da91baa4db019417a80aaa4d702e402250fb806a43ea934c2470545499e065818300a949962fa92638d561a92930c32100ee0b5a92fc4c70c1e10f23b1c763061d49760fb80e9028948f6269923ca1fb077487e8130a4b70e9c84f473780d612a439b81c2a4b3031c03f5257a14a1e1a92ac3c1066e0eaa929c07903ad494617783d8a49f1374832524d8aa214c2925c11506a5492608c839306a5491e07181aca48b1ccc3ea524385ea0f5a920c4dd0cf148fe064851aa47b1024225523b8eae1ff291cc0c900fd48de25792358806109a919c7c924631dcc1a2522f8a421502916c331076148ae3e0852ea453068c0ea5227880a109a912c2b10761488e2aa921ba43614c2910c5f10c99487e247859ea43b068c2d0521b8f8e204435a521985ea0f5290bc2130bad48562ad86b4a427159c29743258a42167a18ac3150649484635a920fa22e0f82906c22f044602aa905c54f0d69482608b8540a40f0c241645205876a0f82901c2b10c9d48060c081d0a3ff0ac41d551fd84960aea8fdd0e10e69129e27484a6a3f3016c02c9113841a0702870c80b0d691ec617a83a722251cde3d887368f3700dc3cd910b21c247de383800904e947d602f84c30f4547ce03080c5015547c6200846d089146ce06991b2a3df0ff422f9147887a451c024514d83ea034c8a651ed8e2a1bda8f5c5f30c9947a68a38046a3cf07dc07481aca3cb166482551e38be619da8f0c5870bd9477e07783310359477636386c5047d476e1ee81df224547661c58144a3af07a41ab812c836306b40d880f10b3d47562f5823ca3a307cc120519183fa04fa8b4c679232219da817c5fb22d1406e26785c0a02f406c25d84c5202d406e81784b920351d4601280e501ce114430bc6170c3a1a92153c24705c20a9c3a8874523a1474e2fe86a4a3a30d5c86e51cf85de0cb28e6c40d08161a9236bc05d05c61b5a871d0e304e9472e1ab80db21ba1c6c09643b98efa0ee28e4c6eb09761e8a8e3c03d03fa02aa8e2c5e10481470e0708351238305a408e51bf85e21a4419651bd81be06528d7d1af07a9455601e9154a377128403751b9815e00ac02251b78152145a8dac5eb0a2d46ce2f0823ea36307940ca51af87ae46b619b83b0a3570f140555077840241da8d4c6790cee469e2f98652a34b199405551a381c2051239cc21900de1be439c51a1a10a10aa8cfc02b0372448a8cec4dd2301466e1b783670d49466626c8450a32f0b6c30886810cb541de17e9076a32b136422751938be2194a389c7130df546462f98628a1f343e410c518f8802463626c8448a20b1bbc3898719220a011a8c5c4cd230d1bfe16286fea3130d143b5878507bd461e2008448a30b10042135183804e10a23dac7a30f69460617e8678a2ff008c136517d821e45ee12e8028a2f3194c2f885fb04d945de2008450a2eb07f40a15173849e09b28b8c6ef009145be26d844ea2db07f48adc0e10279454601180eb06a609b2877d0dd0e3643ba89cc6ef008944d606484b100fd44ce200842a8dff01b437f82a2a20b041c2a9812ea1cf034c11d50dfa1ca0112842c407080a1a920f3c1e70f45206617e83d6902f034c28b481581c204fa406c6eb0e5206521bcc74504e50dc61b8869d06f1201601b90de8e8300dc3a046db85b61b6a369c0390da5200e26091048ff707748ad47f9808245423fbc1dd22691fc60ee90e68fdf016489c42a585c20a923f6c463210901260198048808b00cc02240478066011a139c03704e501c602c8070832b016c0ca419780b6065a21ec039087901b602c806c887700e421d443f807210fa13cc03704f109de01b8276826700d4099412f806a04ba098c035026104b601a812c8903017c240406f80b201ba252c4e909490a9e02e82a68907017c241479f901a1e7a3bbc80d0eed1c8e40687228fc720343f147ad90321eb23abc8190ead1cce40c87328db3201436c47dd900a1fb2389c8050e251e8e40a91328da32054368478f902a1e8a3c6c78f0f191dce3c787728ebf1e3c3af47278f1e1c9a3edc7dd0fb51f1e3ee87c68f671f743d947a18fba1e821ffc80307fd1ec640187b08fcb200c3f247818f021fea3e9c7810fe11f463c087d28f7b1e043de47cf8fa21fe23c8c7d10fdd1cf63fb87ce8dbf1fdc39e46d5902e1b521ffc79107fd004e36f80128db31b6400946d58daa004a368c6d10025448e05b803322450ee60f282e30771437601b90dca1df037c01a90eea1430194850509d80ca)) (q (ReplayFast.packedGroup 6 0x238c45cc5d1217a14da3dfc8852602027c3638091260a051c12088c90a9e4c0c45b81550afe22e497587bf0a654c0e051809f007a17047615147802200148a34885910a00f401d8d06910b1b1c9828885025622ec47c92ff2605221604f86c701224c140a38241014600ec442930d8b82370a442d301013e1b1c0489305028e09044648017116e22142bf8fa19f4204841c692f6a603027c1ca80a30b824c02985c041007a00ec6d484571b414c26020803b1b8a115c6dd5305872a4c14983d2ff26014c1646b88c90b16210297bc03d00764bda980c04100764bd481584651bf54bd622c84571c21440e07e8536919323241ca910325fe010401d8e0b08b24092955c83709da20f2881c39509c2440c97a88c9013e024401e882f25560e741c68241116e221c760812b118d4bd6464839f25fe3fca464c39509c24c0401e803b073e440c97f818f031a2324363824325ea045c6d3846311894bd6463845525e94c063c89103808200ec23e4fa18d520e0c97248c9919215442b288c6919323242a988f89ee34aec3014f01a2060c3a1cad2ff07293bf601f803d00763744767814f1e651e463c88efd11f215cc4634efd8aba15844644791906e20bc2ac8832872b4c041ce8395007e1e447d0803d1e02241c6d393010142027c048930504823dc40a7838d10520d5c1eb90108f230e544839301007a4c1c77e9309073e369c01e80411de6117404f809104823b0c05b815b116e20dc2a88831007a0104779803f1da21abc051809100963c1c379841f0c261e4428d867d0c854c261ce9300a60f4c041ce89070a8e0e546d3815326024c141c68041013e00fc7ca80a110520d5c1eb9004a60b0e7c9804da7808200f401d8e0b1b4e151c6fd5303813e024401d8147042609046e151e38c52478c3155301872a4bfc01e8041007e3fcc7f18ee11f0a151c36086a711fe184c7fc52ff81464bf604f85c0a557027c048803d028e4aac97f815302b64bf475e52ffa556051c04f8091007a3b7c0a792fd1ea54aae0a3809f01224aac97ec6c704814aae955803d00764bee6f381511b3d0e56051809f0b820e5297bd04125ee362401e803b25f305246cf52f7807a4104955c03b1b6d4106820814f02aa39a2820ce7b02963af27f7c14b1db90e5635f8395014602447f7902d8d8614727cec14f1ea937ce01e803b1b4e4aac6e14395a5ee051c051809f012215fc2e08f9d072a40b41ce8240872b027c05185c1028e005c8208121072a0e0c6f95041807a00ec8208da7255705246c95041807a4bfc0aa8e6e9be7027c05185c125f6051c050803d002e0f5c4428df325fe055497e8e6e9be700f401d8da706ae37ca816c03d0076370c97f8ec29f3b410497b857f013e028c2e092fb008200fc01d92f325f24aac7ce902d0d260a7a955c09f0146170401e92aaa0834bdc04f80a30b8200f482086bf25e64be4955c895255623fa97fc147013e024400b814b029e0e741208e8325fb0e6409052fb828e027c048803f007a00ec00b8dd31da2052c0a78f851d123cd409083950481410605180a1008200fc30686791f4f40b47d28f950c1e3e9a816d0412056184481650418c2618548204f9d808200fc81d90210c263e7297bc841073e4be404f80a30b82162c97b92f4a5f3028c0508041007e1a9c314862b0d86478a97bc8d7127e10dc48352f580823f8a979c0a1013e00fc01e83710d520ddc363833707a94bc60d181d0910b223c1098884a5df010401f803d029e05547338e6b0c2639c245bc8c9105e084c45b52ed86ae3d82975c8f9042622ea974c12b25af3adc76286131d7d211642292d6917320c4472821311714b9e020803d00763b6c6f0814f1e9d4b9601f803d065e0dda971c041007e1e662f78628887703f492640478de21e6422c843b000e011a970c6490c96188a369c2db0f3509d63698274a2e30cdc1d647b785ce09d2277c4ef22e21eda96fc0c300a944fe83f844a8f53029c04b817104811d5633685f30c451cc617c913e8e5f100c24c46ff8b320f4a37ec4810cb61f3c3d442a3858a0a8c0ca8003001a1bfa151c7310e5e1d5437e82a3000a01b237fc2d90dfd04ce0f180df02654b7620886a4a5b7024404792d9880600a20b2c165027d09e617082788e9710a4216853f08f90c2e0768144854b185402f8247100a09d4152874b06161e0432d4af3a41e1ada523c5310f861e1a511c4d70c8a104424d4985930a288c4b180fd148d288e07c810313ad26164c28a2301f62bca96bc8231062040c4134845a5ae211407e8848a5af03ec07c886e932f265c3178994a15f01ac85752d58ee60d22969c38121954b4631e8600a59b4b34967c7e50c054b363b78348a59707cc93652c98f661f9a963c5f10556193a962c48909654b0e03c82d6a583105c01450af838a42bc29a52bf8afa48ba8d3c06700ca469a95ec7e30ffd4aee91887e8a5731dac1a450e3a1c6012295bcfaf1c9e0b147e047bf8f7e1f2c2a552b580ce019434c8652a56703d429852b180ce018c2d1519f83b6467a955c12b1dc139ce03380652326018401092aa9c2739ec73981b91c254abe2b792ad81fa4a9a955c4b30a0610aa954c103254f0d1c3b992a590261ad2191c06100ca0c8c16b52a381f20d1a451d29f11454a8632f87cf0e154a7e03380631cf94a762ab8530a537) (q (ReplayFast.packedGroup 6 0xe7c1cb89050f2e21c298dc041200641e6050809f1d431b341eb4e01898a00c40f58549103e02e416d87a321f61bac00180448f231e4422980a30122145c250803f007a00c400b8ea108be3ab47e78fa31e0612ac25880b905b607ac8198e011cc13a863c884530146024428b84a1008200fc01e8031002e3a847e38ef11f2602e40f582db095612c480c8e551c034a2401586f70dd601bc02281b5028e41e23c8c4530082119c22e87911c0223e42e48ea502f63d9a700c5590abe0e7c4914df9a6461b4e020803b26364cf4988862b08a64ccc369879102f64ce4020803d00764cea369c4530146024428b8041007e00f401d80311bb637e46d28dd1098a07ac7068613095612c47008d7d100602cc36953338c56010401d93331bf200f46d28549007e3744706861311fe189c34786c5266d4cce3159335008200f401d8da11bfa151436286c926654cf6020803b1b16364422d8d94a67736846dd85450b9223e299cc03b0a86116c47c85c91b894c6e6f08de708b637aa988c45301460244020803d00760a6498d93231bc2367c6f386950a3a17ac988531b80824c6c99c845d08b23fb299ccfe108c63f7a990c041007637ec99053378c5600f401d93351b4a38342a49332a66b18ac2a18906a667240431f89049bef152447c4723808200ec39187ed266a4ccc6fb533588b611747044723a66a1c8c9995335808200ec8458e0ca65f091c4024dfb88ba1c8e22f8459206d18ae31587231bf6010499793330bbe4094233902aa66701046c9532f88b2117c22e903d0bbe40da995c1e9227537ee3918041007637ec8458dfd008200ec990d08b1c1a010401d908b08aa382298dc041007637846f384551bc94c466db818f262d37ee31587230bbe37ea3cbc797068d218648088bb061221826fdc0410076382c6fd845b1c211c8e31585e50e4618ac01d9311263638442ed862aa2e3068c8b8531b8076115c2ed8e06a6231c8c31580410076176c6fd52ef88be3fc248cc4651fc91c8e31587230bb6246284dcf5108b23d3a48cc041002e24647f1853f0302414e1a881209233116422f85e5207518ae391931b123218ac6d3c45f25dd18ae31580a3013e23e42e08da69d47414c35b49198c561efc4918453123223942b5858d2655246631587230f7e248c84d80410a7e109448c863d204e18ac3df8ea31245426e22980a30122010401d801b0a2e109c29f93112136364c6fb531188a6028c04885170036109c29f80410076364c6fc509b808200ec3f64d939b26118c23290269b27407c23390228e47010401d87231b16364c74f8eaf88ca3a926c9c7231b253a8e2af88f89b2700ec0208d8b1d46028c04f8ea508ce3a842ec85c08e471c8c22c845f08ba3ab47558eaf0bb24bfa391c03b1b26114c84d87230f7e1e442ca8d908e4700ec01e8d832622361498b87231b214c5e0a8854710654c462ee85e11b2211546c7509b8076364c01e8d831b1218ac84d8d85030a364422a85471b1e178447c509b8076364c01e82050312426c391c5d90e454bae37386b0a13700ec84d4723910a363a315c03b0b8a18ac391909ba5fe364a45ec613265a24ea391c8bd0b8a1efc3158453008200ec3918de125d637e245ec5c526411c8e3df93110c564c1c22987bf01460244391932f262e4cd499b851d117a4ccc30a909a917b195c020803f0c1e189c41d82130d9622f299bd3070c564c5c22987bf00764cda99ac4530f7e028c048803b266a147499bd2eb1c094cd622987bf0b2a00ec702868f1c1d4cce01f803b1ba9426e32b87bf260e010401f862721354cbe98b862b0076060497f8e0aa62f114c01d862b262e379a391c03b0baa1f5c405872302c64cbc998c6b5107d4cbe9978de702fa36da997c18102f63702996c6370c7a24aa3d0c7a1102122fe42a820d117d4c0e172913a8c5718ac98187bf265a4cbc977931126554bbe22e92eea65f114c3df92eaa65b114c3df846708be4bac995c0a3013e01042e09024a6534c9428e5327872e048a992c6cb26014bf63658240a5df028c97e903ca137426c49d462ba60e114c0518091007e18ac22f8eab1d16147428b84ab0cfa128475384bf07fa1a3c75882e70c2a1bf2697c03125de077486b462b808234ba313c62b0d32189a980c09f01224c0298fc02b21ad4c0e02093031d2a117c74e5303a63e4c8c0be9302a647010498e53218f7e4c4298ed31d08ce11747f2530388a61efc981531f88a61efc01e931f028e15cc9818edf029e3d4a98fc7bf008200f401d931b031e20fc2b8931d9fc2117c7fa531b88a64c5e3df9316a6331a5414f53178a7e163298ac1070a5a16327d5cfab058a3ee2389c1bd0e2539fe0a58e7ea627123c32650fd86ae0b9487e53118ae21564482530f8076010468553058f7e1632981c53f0b2d4c060c282408f2b1e5424052eb8302165285ec3fd09013e864048dad8ed60d126b7cd6f1ae206ec6d64d6f837a06dc6b748c9813e02440a3824125ed1c4e0378713020d22e640f90fa911f010401d8de108ae37aa442c0410076365422b8d8a8f7f4c1446493010f7e42f409588850afe221c1c692f2910b1efc98290bd025622140a5814f013e1b1c0488147048223242a78017111e22e47d0888a911f051c00b8fa1111d42f644293050f7e052c0a793011192153c46388f90afe) (ReplayFast.packedGroup 6 0xfce01d862b01ea00f40c3881d0dd61c5437683cf08b200b401f80311ea23b747c087fb03ba036c0978433086a0fa61f486d4872b00ec31580f5007a061c22986ed0df20f3c22c802d08ba028c04885e50a2e20dc25084b10e3a0fcc2d4839521324cc238ecebd121e387a1f9c03b0c5603d401e8187103a1bac38a83cf01b60fcc7aa871383d6152409743f38c56036c37587150dda00b41e7803f00621fdc3fd81dd0866152421a86d51f0a0fa613887a2879f0fa4987862b007a01041e78edb02961c4c0168453014602447f284651fbe179c28b851d094212c472580af008a1bb437c806f036a1b2c12143e9a61e010498e83cf8e264c3c02083f3079e3f1c1e787130c564c3c38e83e88e9b024400d807d084e06d43a6471d8082114c05180911ca646d46c943e98e3a036c0a580b901ea114c051809f0122010401f80311b26363c72a8e5108ce3e5c80e82db0e9e1bac37687150df2475c80383e9237620d48154e51829602e4051809f0122010401f80311f26394480c82db0e9e0fa437586ed0df246ec41a90249cab006c255905f245e109a6c7ce5908ce395241ac1eb25111c76020803d26450f3e229862b261e1c4c72d818507e6028404f8091008200fc6c7814b01b6207474983e9260208e42ee81b51d3e11947c88fc520420b6c05c874f03d61bac38e872906aa0f3c0ca883503463c8274fc14b008200fc0188f9720463f2481582db01761d3c0f591c89d27363c020803f1d263e5c8118fc9200e0b6c05d932a9d27010401f84651f223f1480082db01724caa6c7c041007a363a745c30907c9396e05180910bce4ca2728c0b9008200fc01e8ef11f26400c16d932a87e7010422983f31b26028c04885eb0d2a14721f9c3f31ca1394e2588d929ca317a49804d4183d24c0a389c713008235026c7ceef08ca3bd23a6c52d020d1c4e3898d8d261e11943a6862b016e00b46c78e509b1b17146c64e51808200f477a47a183ba448a389c74d0e264c3c31580411fbe00f40208eef03ba036c0aa80b7005a114c39180450f421bb42e28711020e14b49884e4783ba036c0aa80b7005a00c437586ed0de21c543d187110dbe1fdc08382190a5a17142d593048e9b1c4c987862b02aa02dc0488041007a06d40de81b71c8e3bbc7298f2103ba1b84161807b002e00f40208eef007e3e447e28e5b0e9e44ec37590010e9a4a0c9348fb29c8f4c3c020803d08ca3bd49878465008200fc7cb862b036a4c3c2328e47037a010472c930f0c5601ec0ee8017013e06b42328155016e010472d8e931d16394425b901c9d270244257807c9d17017402f8fb1074e44ec7ff4e5b8082005c16d82e505c23f0c9418fa89ca307740aa80b7005a00c486b4e47836e01047914d8f83ba1e82426cd8d10991c4e38981dd007a01040f08ef3261e18ac2ef803d0082055405b802d08a6028c04885170942011425886ed1c421be44874713a61e18ac22980a30122363c28b851d0e263a2c2508155016e00b402080310d2a1a3c02286eb0dda1be44878e471cb60b6c25591f51ca13a2e051809108a6395e25885168e27028c04884530a2e4c3c020862b007e3dfc38984b11c7d1c4e01e8041007e3b2c06d80a30122145c2508155016e00b40de890f0e261bec296910526223e4a6c7d30f0c56055405b802d1b1e44e439d4d8f8b8a4c3c3158155016e0864315930f1d1606f40aa80f5007a0104710803b0bbe395c2f281891b1e3952745c1b501223866258807c9b1f15144194d8d8b964c1a6c5c2e124d1243e0de890e9b0f017412386d49a5f00bc487c0b100dd242647a854f245e238a39cc1bd0e7122160588712900700ec68847d186ae1fc23d0c14f0f2b43e402246d38a9220ca315c6d30c56114c0518091007a006c3d08795084e14fc3e8845908be39c475585490a2e15f42f38833029e3a123e8c03b08a6006c213853f014602444428d8f0bca145a3cac7d10da6114c484862b0f421b4c48787951a5e200c22f85e51d55200e25084c5007e00ec01888031b1d34be01d803d1a5d1e5601d87a10c5600f43ca85491a5f360c22f8e708f2b243c31587a10fa2114c3698d8708be361c25084c50146024401f803d1d563a2c73884ab096214747538e1900be0ff401580af0f2a10fc9458eb10d263a4c16d8d2f264a3a126c3c03b0942131401f803d0062363c6c188039b0e12ac6c683fd10063652487c7a10076116422b8d948dbb1b7427947a1808200ec3d0890f1d3e3abc6c5490f8fa21b4c22989098a7e060435f85928f431b4c2f286d308a618ac2d487d10146024428b84ab262214e42cf86bf084a13842a78909121e18f435b87a108d14c462c6839f0b1d1f4622986d30146024401f803b0fa21794977d3190a39200e3098795100524663d284808fa300ec48c87d125de37923e8c91908b2223a2d8c71f0fa216c248cc03b0082378448c8fde9bf31b9c2974791841a175a369c723007a1b4c98d845f08ba3c0c31593110da637e43c8931b08be11749998fcf1c0217ac0a78f72a66700fc7d1531b8da6010401f931b1f26119c7cb531b8da6010401e931b26473bc42338ef4a6374c44369804126363f1e7e384671f914c6e31593110da637e43c880412636054c0a785eb1ec94c6e16d86d3017218ac0f593111bf21e4438e913b06aa4c6c23385451066)))) (q (q (ReplayFast.packedGroup 6 0x114c0c281470db2128421282170d2a041210bc02f007e00ec10b8db10da6373210bc06908a600ec018812d1b6a36f494282db097e0ff403781eb1b861764982406f806204b4017806900b2036c01d801721ee085c1ab86f91b0e36e40378db3036a4a0c6b7412d805e016406d81dd016204b448746f7830a051c06d8453007e00ec01886f707e61b646bc8d711ae61284378c05f097e0ff40ee86f11aea02f437dc2db0ddd1bc61fe84bf08a61b64250803b007e0fcc6b981051afe19f434986130de2360237bc185028e036c01f803b1bfe373c6df84bf07fa077437b812f0e3e1e7421f86131c111bde01d85491c0e176c97f419580e216c41ca8185028e18ac06d83cf01ea114c0518091007e00ec00d86f70df6109c24c849b0a5a15f43898dcf1b7e077438b8dd9032a0b6c05e8d7b00fa07442cd8e07098a152445c471785320e52389c3cf0e2623742a493068e27010401f84e509ce23e448f8437123a1c463318626832b00bc06d8dbf03ba06f4083870f0e2a1ca438981951c0e166c6d746fb88a616c437b8071072a06140a3862b01b60f3c01f803b0062128425787170e221c8c6e78dbf03ba06f40588d2f025b1bec37c8719042e04bc045843302591c8e315802f00e216c41ca8185028e02d498481dd1b1a1ce2388c071079e00ec388471780760164388cd7b08ae35fa37ec59b035d1bde25586d88ddf246410bc717042e1c1221ac0db0f461c3c98a4217886a04ba082c453014602442f2851c80e3114c08283f3042e0f3c22f85b1072a061401f8f37072a0a6410b81050b620e540c283cf0c5601c405780b91c6101c622986d9094206140a380db0146024437b874f0dd61c5438980710dde38ec33e85d90a391b6605180910036145c2be842680e31d3c37686f9005a1b6403846f788be3d22377c45f0e9e0b6c3798767061e38f436cc2c301b61d3c375871523ae1bb437c845f005a006403782c503763c447b0925b1e79085e08283cf08be18ac0a385b108a6085c36c83f30ddd1bc617386fc8ddf02dc01690df08a6028c0488517094200c422f80db013e1c4c3fb8433086a04b42e08e628db3077405b802d028e036c00d85c50bb215f41f9842709421ce437787131cc5085e08283cf08be18ac01681470b62114c10b857d07e61b62377c0b721bd1b662d885d90c560f3c229803f0036109c25080db1c863e9448791ed0e25085e01680a3012200fc28b84a1042e12ac7218f9b0da7243c25f83fd0dee1e3c24042178146024472b4105879e18ac01685b1072a06140a386d9016e041410b804508b200fc01680db08a61bac37687150f1e1c443fb874d086610d425084af09023e6210bc031042e116422f86d2842f077405b80db0e9e0b6c37586ef0e2a43b43fb8437086a47da082c45908be397c22f8459007e3e7c05b802d08a601140de805903ba02dc01680db0dda1bc472387110dbe0b6c17281052312085a36cc45908be3db2369c2991f9916c61e79321079e1c8c31586d9029600ec07a803d0b62062436985df1039223e0de81b71c5d16c631587230bc217141e786d90296036c2d8881d879e117c22e903c8e4718ac36c814b079e0e54391888f0a922072447c88f079d1c8e1e787231bee223e6d386d88e47114c05180910e46145c25083cf0db21174315814b08be116407a803f00621adc40887db1f4639541f990331cc212fc1fe812d0bad2076482839f10651b6631586d9029a0f3c2a3839501ea20cc1cf89050ad6242236cc62b079e03d401e803b0db2223c0c4881d086a20ca40ec6d9007618ac07a803d111e06246e0803f1ba20e54229881d06aa0d5c6f888bb07e635f40de81d7104522ee01d862b01ea00f40c48dc11c0a363483c8836903b20740ee803b01b6114c0188829117643dc05f80b11c0a0fcc6be48bb807e00ec6e882db05ce376c70787230d26383441e838d0c7e20fa447c3cf26421b641e7862b08a6028c048888f0a3a1b2c01d83cf013e024431586d9111e08fc22980a30a2e363c6be81b50942138410288bb0b82382a45dc62b005e036c1e785490e2623e445d87170df201bc0598e5187ca175c3c5c7db0f15363e22983f2911f036c01d85c50bc2382c2d8c1eb098a15242d88712906b1a6c351837a8db30f3c229862b028e00ec0a48dc1264217ac051809f01221b621cac62b00760e5441a888f029605346f3488f906a0f3c01e803b1b3e117476f48358c5603d41ca92f7028e00ec1e78453007a20d46cf8459111e3fba41ac03b072a18ac0a580f525ee051c2298835111f028c04f80910bce1b6697e851c872b00ec1ca86d9106b223c6f2471d8afa08e236cc03b007e114c05180910e3a4bba096c02f00b2036c0ee890f01621bec37b87190db21e8c138812c8e3b1c741ca83cf0c5603d401e803b0bce17846f3818d1bd2150c419471d807600f41ca8d9f079e18ac07a81871b6e4c5c4198de70a9217646f443f38146024425885170d9214621cac3cf08a6028c048804108b2117c1ca80af016e4c747f88e4f1eae12c42f38516872b18ac0168045079e117c22c84530146024402086eb0f1e4c747f883950bce145c25084ab1fd60fa625f90bc872b1bac38a86ed0c5600b41e7845d01ea114c01f803d007600c40c3881d07e60e547a98edf1f0639543fd81dd01b63fa425f83fd07d1) (q (ReplayFast.packedGroup 6 0x17bc70545358f8e14d2717c3cd06e9388e167829e9c171a9c3114e099f763cfc2e58fbe9c0f040c07e896c9c0b156c2b88c029bff4ae440446fb820637fa378c6fb0de137fe1068df69bf7040c6fbc34724ae0f926f8c7fb038937661f291170d6537462b385368ceb19d40c74dcf814a0902082c55102060834082924c9b9b15942a88c109b8747bc9264dbd8aaa4aa26dcc567255136ce46b8421126536be10692109b4f07bc0554d93935610dc4d9486d802621b26c7c8090d61363610589b09b0f062c23c81869b03040c94d48cf8026233a6bfc3710d59231600988c49afb08340df4d7b985a189a6bcc55918b9256610989589aeb014c0c44d7384a20bcc1604d7188e2189a6b7c0e302452fe61068bf89adb15942b38551182934be2ad89d099cb07bc11f4c2d85ee19da615c62d1ee113be05d84ee854b0b6415242a385ba0a8a613c1ff02891b5e0f286d6984b03848a840478176011a610c037250d247e267928e923b0b8c1df491983d2472a3a8c4db0ea1243e3178c2a872b07ec1ca46fd83f61bf2097c0c7025d01c62f48070805f00bc487416583e20592398c1fd0e61242605c92848c0718b430148f984022062472c1f523651fbe05787ee91bb0cc41d5467383f619ca45ec11525a522ee0fd91e49173191c850488f85e6415a442c4030935213630a8274906f068c2d1481d8346168435183b0900713743fec2f701551fee85383468b9f13a42e747c38dce41323d7c7af0f8614ba3f6c6330d651ede40586b28f3b068c315479580ba0164165878f8eb21d3e85283448e9b0cdc1b9473f81fa4a7239dc6a10c511ce6346926f0d6d1ca605c82748e471a8c1bb471f82aa00b48ed471b86620eb233ac1432346064213cc4d705ee192433a4275a28e09d2123c24704f11c5e2aa854c8e2b223c9498f0e8e271aac226470f8c7618d431f8ce48dff031c16a832c8df71bbc84546f787620b3c84946f18dde38243f68e0c8ddf37ec6c946d98c5a18ec31c8c2c8da7309c6128c208da3182495e86888ce703c437f41318e3604c2338c0c300f918ae29085a08b6307ec92344f38d4a421421ac5f700510fde1d883d887e7094484e43cf81e216741e9439589aa166c2df42718bf21234326421d805a49aa10cc2490515085e33880a90ce504be16886e0825b155c2ae856318e1041e08388e50ab6238a083c5670aaa23e2080c8370aa220ca043c6150f6d004e01e83cf0026021c080845d08be3c0a080c03d0076369422d8da8810f00f401d8013072a0f3c2298101010e365c72d8106810f114c22f803d010e396c7624101820200f400983cf0c5603d42298205025a116422f812f03ae3bfc01e80a30122010401f851d0d1e388c7698f090c4e06f430a8852825f114c1f98086825b18ac009803d007604b46b681bd040a04041e780f508a6028c04881d7109a368c28e803b007a00fc6cc80410d1e36a4313861310a504b601d8013007a363c083410180260f3c3158101025a117c2ec85e7007a04bc0ca81e11e0d065601e8ec4825f117c2f3803d1d8a117c229812f007a0fcc711412f82aa02dc01685c5037a1e52096c03b002600f46834101807a00ec0098101020f4c2c6d14101879e004c043c03d08b2117c77f406f839201f2009c06f08a6004c2d88395079e18ac07a80a3012200fc01d8101010e052c083812f0d7e04b40ca8db11b7e184c49d932d084a145c2ec88ff0a9237ca0cac453007e00ec72d8dcf0c2624ec31f8939264a177447f85491c0d04b60a58453008200fc31380a3012200ec09680711b7e1a3c28e412f80761afc2cb812d8bca17a46df41078076382472d8dc4820b1f043ea85d6820318ac0a4808780262102038c3f7260101be1e7845708b2200a009c3cf0c560e542d88071032a01bc22b803f0076375431583cf072a16c4038819500de06149848453003616c4082857d084e128431583cf072a01c40ca806f0b12115c25c81470a9e036c0838433002618ac1e783950b6201c40ca806f017e077422b84b9028e036c018808700be1bba043c03b1c05004e1e7862b01b616c42a78147072a01c40ca806f0972115c082858908a6006c2be8427020e10cc05f81dd0b8a00c404382db05ce04b438f873f0ff608641388013020203fc1cb886e825b0f3c05f84a10b8a115c25c87bd09e604b447686890ffa1f0484b412da4e21ac2083c0bf03ba1714018881f120a04bc38c90fd21f61cec16d821d0dc61ada082c3cf0c560e542d88071032a01bc0c293090c560f3c1ca85b100e206540378d8d124901be2298185028e00ec00d8105085610a42be8583094201bc083812d1bfe36fc10b80bd0869085e06d803b042e10d614c8dd8842f07741fe84bf00be00c437d412d88a6051c0c28105003610ac2be858300de041c21484a101b600ec01883f31af21bc46b84107807e00ec6e783f31ae501be229801b08521284215852d01b600fc01d802f00de22146d8406f80d2114c00d84290942028c04f8091007600c40968dbf1b7a147425f83fd020e085c6da928500de07ac9864217808200fc01d86931b8a189c45e410785b60b9c6da86931b8d04160c2814701b6114c01f803b0062006c37b8059005e04146ff8dcf1b7e12fc1fe81dd037a02c409684a1084e14b42be8583020e10d438787150da209c43fd41058dee) (ReplayFast.packedGroup 6 0x110c314536f87ae4db617e82f90c4d4dae2ad8c62a6d3451c58e53678eae1e12582d14716094d9619585130d2d4d5e2b7855513c50e0e1c19356a6c71f0494e4f5f80463d7a9b0c3091dad4d7e24592fca6bb03f41a3535b867e4b529acc5510a5d4d5e08d8352a6ab0e6436053538c761b429a8c117269f160c2a04c4d999231343519348989b068c90e85a5189a4c5a3afc75f0fd1431635490c48f130c24823878907bd4d3606581d6a6971dac39053498346424a0b4c16902de0742283c4f90a0d39f60d18e7ca68f04840e85345a62e16923c4c6e50f114d0e0538516a6834a3406a80a906594cfe0768140a67b034c120933b814e146a99cc01311a14cde1cb924aa66b0e4c9254c7186624c840148c7101420f5c46e4d2981fa34a2921c3b124860eb2900c3090d110c1e07e873e86070614900408d860e0c0c046533385d60eaa855c3d721554cc626a849aa65b09fc314532b8ace4082994c39b03214c9610983e4a133426435a531d81fa271298dc1d103aa031403f5263954e18dc56344c38bde498a152cfe91fee130c15249c38ace15ac2b789c2989b0264626529980c2019c047809d2531381624f84b29adb004c417401580c600549834c05980a35b4702931aa61f40dc7b985cb2079455e97e83aaa01730146b6930113ba04b46304c05980a455c98e4c71a61e402a602cc5718e2157c60253238892189a990c063003e4b5298ecc1d0aa6325a152cff31fee3b7c7f08f831f7a3eb47f481eb05494c6e630855918154c6609f837095c713a42768ae2a173045c85c807f03a94c5e26a85c0a62b18a431182830ced4c462218626a61f028415d530da5a60eb4985c1f303a14c2603f81d6a60f0eb41d7806525f94c164bd855d15694c0e0318065075d4c062ba855b0ae22702806c08f01320904786500ba5fa00a47afc19f25a9303e7af85630aee303a7afc9c30abe278a7adcf5b201a17347af4f5b8b92171c7ad4f5d9eba402c2e59010a5fb0cf419f8028a5df018c03081d4a5a707440ea80c504814af6064851ca2270c241ef5057875622e43524e3d884a22126ecc6ab050a17bc3124ca58c52189464ec4db089131360528201215530c615092bc984703d49534bd58eb21e1c1ef83e5076a08141d581d7054201a4164476d8eda0d125e2c58b20e92a6e34f862494a7040c1a3494780d634823fdc7fb0c7218fc61147fb99d218f461846d58d5e1b3a219c30923110ffe0e381ae81ef03dc66440ff841a174207bc6c90d861b2c58e90570f3a03dc29085a10326428407f83ff1a0614842d081a921421e740338cd90866156c201849b014602a404b907f00fa0ab416b92d30602294c5ea8c9d194a18bc6ec443394fa33645fb81931c7a03d407c922f110a1244508858108510ffe68190570a421e742d0819301ee33641ff854f0ab648bc07a8a530ff635f40e18bc500d62a6a1ffd0570f3a03dc66c8a7d0a4216840c983ff17ed03fe03384030846233c01482610846340c66c8bf701fe29f41ffc6b510121ccc626928715910916265888481ef415c365879d083e233c24590a100ce109466c8029163a091429085a1032611fc07b40ff8ab615c460840f797ee340c6768a7d1292251c61a820d0c7a15c435b8809101e204440987330fb61e346be91130ba2175c85d83e501ee03fc05a81ed09760b7438286d5195a10cc1ff52dd8cf61a5a96cc6ab0bee1a9296ac3b1075a0bd415d52d380460cf427983ab0d560f5a95ec3b5075d37661068dd8a5771a841d552938a3e1ad2947c55f1921414682886b0a517100c214528780d6444a942d07d0c4d4a0e19b83cb075549be2c08540a4d71aac2795269866e1aa4352525788061272902c3d7075547de3178cc08acb1594297474d850a1d328fac55519312a2e5458ab7025625f28f7c2bb075547b606286e0a3cb03ec4c651db8d3a1a8431151cb840a48128e4c55b15dd46ee19b91b58d560dda8d9c551182d455e2aa856b181d42f635590bca2a316743525149814a08e28a3cfa10d691cfe8f7873ea2770bdc1d55139865645224c1c20d0412260a57ec55515f9448e95d8606a22f103c96e51058c4e0a3434b50fd8cae189a87dc33707820eb23a6c6ab0e9943e607a921aa1ef4b543f450df8c5e39d286bc567243542f614286288bfb10442fe50a789963e7a850c5290356168284ec4cb0935425e31786b2a117040c83cc3470a6b14d43b85057990a1b0c82b8d030d92396282bcd03204337e435a5019866e4992800c40909a6126a7ffc337079a0eaa7f7c3ab03f206ba7e3c6270d593f16106820913e53f0e03390490a82100c08880289f7f37fc3584fbb8c7218f45724fb38d520e343604a438c7218f45214fb180ce4b627d4c10d22a536366c68a369f4b029c1eb4f9f89ae1a5a4b3c20d12cd3e6e03385410806455a619c6390c7630ca7ccc38506e13e46071811c9f0347c43134f618026235a6d9c0131b653cf600988d29e4730e467d863119e13c860fc83d49e2300940904f0f80460f4a783c5550ace3242283c50701553bfe89286b49d63156c62c4eaf87521a92753c21f01553a7e14286269d27066c0e947e78f8e1f9a72dc5550ad6304272cc5670aaa324a72bc5550ad6304a72ac3751ca707dc07481ae9c8f034c28e4e439f421ada71ed1fb1af938c631c86889c17))) (q (ReplayFast.packedGroup 6 0x5004a1a93f50d9601fc12f942128860e2c602858d281e498c7fa5443a84e373c96e5401a86a0caca00807f05d6510aa22c5ef050a4614a1f544385360a3414c8427246a10042c68c0504e9510610083d484eb3fd47f08fad1c9a379c7f48f83097e117c30980af05c209d288dc0ab22360752714d227286a38a491a93e5276e429c6644e29a12a50d4195807f04be0a6c1468299180a109c91a834108024214356860d0c4e1a4c2c68e4d1fea3fa47f08de71fda02d4714543f8d5618a2a1eceff17c150d6364825f286a107436594311ec24f5e97e93d6a86b1b2491a9227264250d2a1dc04d01ad50e66c889f0a86f033c14f5435980a333ca19d147161150c6977811720194f5e82493d7005150be331866b058150b634a8691220950ae04a8dcea85307bc1e9542783ae074c0718120a5bb4e4c40b92dca84b0cec1e9542383e6073aa10d27d0582025405482f70a2e1a5aa0fc7b107ae07cc0e9541d8122028c28b53058052067c98352f983e6490a5dfc32f24c92ef65de85550ad62efa55fd305157d41068208db725f23622a0dcb1b0c6e2ba2a0cc4371965505e331864e9cdb4f949f7872f049639b2a0ac5f10cc64f943279413911e4a12a08c06300ca0ec2787cf0f0571503e7d68fbd058a3932a06d3ad0d2d502e10083aca813127c2019331214f489c2cf90a71109127e201849d093e3e7e27e8f9ea80f406c2d14aeb83422baa175c2eb0579501617582f10c9d500e2f8866324fa193aa00c691246a48829ffc2eb05714d0e0499342a7fb07dc09f53fb84960afa9fcc33106a54fde0fb80e902794fd691a93e4a7e707e41e953f18d6a37fe6ff8b08a7db3644417533586624cd2736c0a9057136469f68e811b22053c73653ef8be2193c32986650e5d4fb69f58da502aa3b029f5c1490296370280bc4c1202d103e2078498a3230ddc8c88372a70b024c9c2417786e605dc1bd53e9822a0632893c2fd0cf5247606e91b1224e2472225c4d908951fc67b98e0d1f9e3c0c3f88fa2a7cf06640e881f101e54f962f892210ca6092c9e053e3917a4c629f0c4972441426e84d8db6a5ff4bfc01453dfa0fe00a428b80a125b94f7629481a127b64cc42d253db8b3e168424d81a120fd4f660ce85a0a7af4e9c088819f01e607440b8930ca7ab198c91053d39dbe379c7de8f830fe23d4a9e6d05d277a4f329e8c6ab27721a929e7cb232536322a9e6c10f06a54f2e0e48188a6030afc9e09220981f4c0460753c986ee4f1e07686a4a5eb025404983d4a05740ac97a903aa78b115c2328de0a787068498d5263a4c62b3a9e0c6530cce0ae29dfc10f00514ef6199833500514ee619c93b8a35700fc05091aaa75b025404b867a9cb74eb433d80a720fe04dc72d53ad81420bf49d68028a77716e429093b6a7730cec01453b78b7216940ce85c109ba133c34b53b5a28e2ba29d9c21327613f567ea85cd1e994ec627285d689bf00a49d993b109bd4ece01480ab043e06640e853b18b724ebe0d085a4a75b04dc1b849ab91de154448349a9935226aa9d5c46f1fc14ea60cc8109043e073a9d3d049005204442a053a5843e080a9d1c07909654e8611585eca73f15ac5b7539d9fae3ef41ee8f52a7371ab435253999872139462853978d524e429cac0e501ce1a929c9c097014e09029c8c33b06e53a9e1138ea6a71f07cc1ea538d83aa04849c5c1d302fa07529c3c241039d46ae01e809f1cb70f541b84aeb8a521682572caeb09ca2b925e7c3c323552a8e0cd83ae93c301cc19082d693572a8c5e749a9935215544d4856f1355274e4e985550ade278200dc01b0859315626c847c9797158c4ed49a99796158c4d449d393a6158c62a456da71a4e2c2b6855718292f5e6438a130aae32ba551cbd70aae26e24e8c56b0aee27424b7c96f154615dc4b9496f8abe158c4b74aad803a4e1a4b8c9710aaa15bc4b94971955a158c4b84aa1954215ac2aa8aa295432ab42af8aa098bb396c603855f18b92ef65de855f17954e3663089dd0ac2302a9c5c9c50aa627aa9c1d1fd11b92abe5578ab50aae25ea405d383228e202c58e5377a4ba07429afc62f0c722c5a42ec01310b94d267ab8fc107ba3f6a990c1a30b491b7634186dca5670aec17b82eb0d2d42ae04a809307ad3d7e13e837699f310042264cc7963e18ec5734b0580aa0a7a405c80b0662046c1a98391160931c63188cf898cb143c23e46d186121b42582c3311016046c1a9837f18ca3134198811b2126066c2f48b0503ae097403f809507ae0aec46e4c658662046c849819b06a63d7c9bb8540960b0cc408d909303360d4c7af9321160a006c6384b05883245ea405cc4d0d9a4e0c4058331160a4d7c8554bdd82563b7a405c80b0d9231325eac2ef07ad2ae68a38b2090174e0c9a48c6517ba331c55c83090d6a202440592b317a94e261da9210a157313436683370d46068c90e85a50b6e178c03381d32156025403f535f866e1a8c62681a3243a16942db8067215602849af538782424bba9c1d3831a054ace3e092b2a70b025c2e153838d8a3132285c50b09f602aa9c0c9f30ac63242783c55b0aea2792758cf071d614dfe0958d34a6fb01fc0e9537b8d3e148c65244358bea10d2996c5f726594de696c8028a6ef148c638537583460eb29b9c56313f931c612e837f18e14dc635582850bea) (q (ReplayFast.packedGroup 6 0x241c9728ec112a94bae020803d1fc2152476f4ec1912e2304020803f0d4e24fc00988d71d82162c1cf8ff51fc2184c7c14ec18d52249444d809f012200f41208841042604ac75e86bd1d814b968a3887aa5c71a6c2d052dd87160dc2937c52f11dd44fe06083e49f3b3b847ce8de8912f244c492913f112e46f62ad8906912f028c04f85c1112e21ec492913f0d3649bc48392dd1082413440887db21a646f296ecf610b02308c91750fd807e010487e52798c92126a937d13f204223ba92bc11724dd48de88888fa912f225c48351e98aea130244bc8b1227e24942ad801311ae244c2d4887b0d36487442b92a701ea03e40818841112e23ba8dec8b1243a215a44bc581245d222644b84e911114346868894ca363184c781513f8d8e2552868c4e911bd38d6020803b1c69147e2b8851f21a1446e2b39292a1d70e6c0c75081829605246e250178d421a641bb400f8a92003a72dc041007e00f4355943f0d420dea6d9c6ab25c93276020803f0c4d270e90182b12575248e08388ed0aa2248a3fbc5a9202d05960708164808f009c93c400f829e011c22c90810fee003c00191e8923b425408f47ff84be4b023dbc7b70ffd231619a83528daf034c887452b8afa1502260c0f9254d112e31992ea86df0cec19c86ab25c64b02153ce991bce052c76f4275812a025c33b416f814a029c33b40b584d2099c3648275084a05bc3658597016a005c01d803d0122027c0908241118a3cf400989c327d904ce03180670b4902d6305825f04ea04cc365816f0836130415385290342169424782bf04ea097c365841b098214a40d085a5090e123c255923715d603640da836f1cda41f405a436f81b2112c05a85c12192029409d867b0dae1a5a05ac59707420f446028fed1e3a3eb47268fe11fae12e402d81e523620b8c05a803921d50a9e1538cc885d70dd4147837a854f0bac12f8275026605bca0a93e509561cb415c8c0504ea097c365841b0982165c0da82a701da038407586a527360d941b783551e3a3eb47eb8e9903ca2472153c25f04ea1b2c2cb841b098248dc00e82a72772327429581d4993b03cc07a8b09254e4f3a153c3a107a20a2c7d68fd71dbe0a9c7c142eb85d6332248cc3610d491b5e14c84de85d7097c13a81330d9605bc20d84c101c6165ca0a93e5095648f41758c18898300a4090806300c2023c04c938682df09d42128f6102dd0bfe04c85c1256105be13a825f083605bc34f86a105fe13047d8802900c61692260c10915d6068407985a5026a121c2e0449f826e0dda17fcdb3199105be09988b502dd0a9618c866b0d2d05be13a825f083600a4084816f0a5206842d2923703a905be13a825f083600a408481331b660afc365858d180a16e424f816f071604dc736818d089a0a4414d8e5b054905be2dc810901b206d41e882ff03aa0744258891902de05b46f38fd71f5a3fcc7f48f1d1fda00cc05d84c10dad24661e88147193a06347eb8fad1dbe3a6414889191f05327614c829d0d2e327437893b5199d42e634d869d01e50bfe08480e9217206340c582910536072417f50b985320a3c14e93cb05fd127e0849237093e075414d829901d2063217fc4b303ae13f434782ff1d4d36ce13a842504ea04cc12f93e5246e12ac244872d1ec2019c7d893a901563a9c195943a8e5b0c643338696826709d412f86cb189a106c00a8133091e20dc990852925fd04ce62682750836109436585ff217236cc2cb80150be2097c0da930525fa00a40cf83b1261a0ad40709395180a16e409986ab27aa48dca0f4133889a1ab41aa83611dbe3c747f08ff3237a15243968719026542e613a86cb0836005412f85ff1b66106c98292fd005204240cf83b103aa074403a84af25961994910401580c6019404c809b235e005213ac26704e939b63558285194938a6061807e854702cc15142eb8de2015496f934c84eb1b24714841d04be1b2c13a94311ec24e9a13ace2905d61074a1a941504ea097c29c8e6d0cd2221485c93bb27b542e6a1a82eb282a3322736c2eb1c5209d4365943504be505420e8697283a50c4a07802885d71b2412f94351c521b2ca1882eb119e10749d382751c521074a1a86cb28620baca10853f03ae39b4113940f27bd39b6a1081d725ba0254a2342eb883a097c7368f61274e00a429f93c284eb09d4146825f065601fc714841d286a510c19483010d9250c4348942d2646010483f93a70222153c0eb82051a063bfc5b542758d9209d4a1a9443065238a420e943105d60444467825f0051137e146837085d7107418c832b0652511c1c5844d2356097ca239431083a00a482493dd24ae1a5434884de84eb1b241948f6105320a3414d825f286a510c1758319065638a420e90b904ea153c80693a684eb3d8403f911b022214fc89f8fb104e9446e7b0807f28124e4c12080992235511e03f931b03ae07bc12050b99c520ca412f8f61083a182c3569431217200a482490aca8870c641958e29286a107403f825f1cda4f9424a8f61253e4e9c7d880ab0a7e2bac0d081f5039d508603f92392819503e9ee8cc8a813073c9fb90a6a80302642e04e298d9238a29dbc555182d498e30f86a4846308c40eb50a7a082269a714d095286a4fd49138e29288a5004a0492630126025c9d68697226a205c0e983d3276e429a931ce29288a) (ReplayFast.packedGroup 6 0x152a5cce1712d937de07c8df6a96f009c21554b582364bba8ecc19123b20622a59c285053d52c608a92ee9297252c48b54af853611f24a5c06700c6169434f894aa95b01ac68954ab89d2175aa54d49d0d3e04caa53c5550a61385e38a8e16a94b15e42a042ff813a0bfaa51d22d116912a603584a8a94346a4328549f9e9a053c76c51ad88424a627d5c06500c646b2725c6131f56392a39dc69d0e750ece1d98bb49297252ca4ec06700ca194aa00c09d2801526e3559499850a18a43508372a45b0194031922ca92f009c0128340a83f1694a0f859ea92b00a40d59306a92717c401282b1067e480c8c983b109ae06ac24c549180ca019c8c9475f859a1d7c303535f85fa193a890c4d723011fbe89087ee92ff032c02a495b92fe2644081895a96234d7c58786331621523e200842ca59312a49648608a91b068c87d548b85624952a44c47d28fa3862a43c633140131ae635857513b129362b3856f13e928a652680fd145131e663c8c870c5a31fa994c22926515216319863918e931f663b862f18f929de53b862d14fd520e18c8281053d2c0658080fd13d552062b789e49417282c07e8b18a8ff031c0eb547d8192030c23e547b8d560deaa3cc5f30c9d51de7c38ee306ae3f6a82bc3a91176415aa3ad3fd06f551ce1b9837703fa4f2409f54718b4a16c42cf546f855a0ec2a36c54f1ce951ae0148111010551a6065823aa8cf165481b4837891e20daa32c4dd09aa47aaa05c1fb2815518e2168579085151860158ec0a8bf00cca2f40bd817202f40608dbea8bf00d401c8da0a8bb02ec05b8f42a8ab009c00f801922ad3ea6290833703563ea2a0bc63914d545468a883b08dfb0ac41d783ab0d4203bc37e86529e1717cca0b41b7a8aa3c2c0db545b81c6039c2d054598cc647aaa2bc06505ee1b5aa2ac1bd036d3df67e986131ef932a66548a0b0aae31faa29c2e504ed514616d861300152136263884c9d0302bc0244e7785ee0b02713c4cd089d385e70b8e7703723a020dbce33036e389a785c1bb1e151ede3db868ca5f70bf433b4ed7a5f6056c0a78ede9bb7376c0ad814f1dad376e6ce81511bb5513e011811ca89b4e5408e544b84ae0ae2a24c4d50b361cba755c1f9074e06c2752ceab08b23a92738c14f1ce10b6616282d90619511e2038428a88719dc312543b84ae427aa1ac46b2315470607091c0a85b0ff425f843ca843024c0538518a83f07ec0d6541d83fe050a59dc029083a09b2545ca8b00d62cec4e7812b18815056012842894c3009c0128341210928e65308965042628e27aec0cb03e209027adcf5b1eb9503e96981f103a14ff607493fca813032c12048058286024c02a479b89a61024228400b8f3610f4005801110094fb69f68bed1376082c52053eda7da29a410489fca7db084c106896ca7ab4f5471a8c85142215f466c4661899219829efc48f0b494f565028c7b0afa334a9e7c0fd25713c0605c8f0100914f2e17d8218a787014423e53bb8cd218929a6c55520414cc69de802902160d4a991c3310d494bfe31c8e74a5d7046c86544118d3e16842d2841126612abe08d922e92e325c45574383865e0e0a972c5f30c4949be1e483faa47f125c2cf51bd870e08a41fd47af8b0e4e821bec37d219512b6256923e894b15443d784a4a26f00f498380e9005143fe30a86111fc91ca616d8728a1d30ad41548c4ca05b07bc03180d321fd3d1e0f990e89d8300cc89b4e838d8a40b215ec06505e602aa12cc2bd057209643264c2d8c9230b2737cf471e82152475d4e358be2193a6f9c41f00fd34a67c183571fad0e7605c8048871321ec1ce83890a9e451a3dfc5f324050e26483887b1c6a1efc1ce803d071204ac009895511ae15fc69488ee871338d43df85d30712255244bc03d1be6225c741814f1cdd225e0a581551d850e2644d8389071a23221c4c389112d38d63df8147073a005c09089550afe3d8244bc03f007a0ddc19b88b08f7f21044aa839d0b163d821cec925007a00ec3df839d031a225c71a88410aba0a9a71ac03d0076063448288330d8e232244bc03d0076063444b88330aea0a9a44bc03d007606342ad82a710810e763df887b073a225c4d5c39f12a9225e48389250ab61ad440487c1122648bc937439d920e249404f8091007a00ec420855d1b2209041ce89550d6a20243e0843b11de48bc48947bf8146027c2e0801710f626ac44b87bf023a22c43ce89128f7f241c3df80f5073e4a9c4aa47bf924a010401e855b0aba255442087bf02f615142a185c91d7d225e4d58907124a00f401d88970ab615744aa88410d8e045c121818e912f241c051809f0b824bac44b49ab920e03d4492803d0076005c4d588ef0246048492687c70f8220443ea8e35031e081497585d09c6b028c04f85c1014222c435a89550d8e0e3c48983d7243a248e0d188d38d460eb244bc041007a3b847f985471fc5174e492869b1d82174c44b88d326a221042ae890691a724944d58ec0912f244c76089250a9e225c91789aa912f225c12185d31d82153c01e803b002e04741cf818e8ba7249476091bd1d82225c34d89250ba6248c45f45d390ee225c4928ec10a9e010401e803b25ca090c48285590aba234c41f818901ea0d1c71a87710fb6174c2a285431d7d4b96760869b124724142a7892512461574904883e9d83))))) (q (q (q (ReplayFast.packedGroup 6 0x293aabcc4d70931360e0a88d82aa370bf41ea4e8f9c0e3a3c52780f915f5540600e811c9f7719bc8f54f6fa9fe0be43914af995b628d40818b8894531b4c7fa49dd84b600a20ddc1bb0545262e4c58a2901f603e457c498b93ba25ac081898a9e9703cc21a4f43aa02284a098c1e90261331e7dd8cc697cf3a148408ec494c7298c7a186811edd298e342867f1e9527de19d92c082c71dc439287db02c611942eb46598cb22f9c531820913ed2fe64fc89b7041a25a25d4ccdb17f229fa5c2d04505160bec71a4a3195ae2e145ce8a311b722ea2a6ec69d0d465372521ca4314d954660868028877b07b41de42d981660b628e2c1f523894f7601193dc8547079415154df81aa537a8f0c51123c154261c795088db3035436c508d82ce4232a2ec0b928b93a060158e809ebb05b47ae4f4785de3d1a256c4cb095930b626b8c2c857b00fc15e4015804200529f5c1cd2a3138660e3951a836707dc0d940c981923862023c021008d4f2601d90c2a6af0cec9e449d18d4e18920a6c14d27d515b64e8856ca5b3159c9ab51d786724b628c5d07d231612ca3fec64d0ca6136c3fe471984320a7a037c0c500dd003638c8745001a475aabbc403095e10a2043c4cb010d0ef617483bca0f7166c83d557585ee19248fe476381661d8c03647238d361c8a950c1ed2541545634c86a12a2947760888434a1e3477433a4a3b8c5e26d62aa956e92cf100487846598cb2082c1098a3a8cb3259c4da4305860a19643444e51841a39429acd3590c5a1f9aab9c0fb1a5555c61cf8bc4aadf1f9c297556d809e01cc06b556b8d063d62ab4c5132acf45dc23e55658a4253eaab1c1f522bd55862909256a4e349c4359555f89ba19daaaec2851f31556e07d8ea297bb158c5ee47e78fce18023e1c0fb0f86529aaacc2fb053d555e0358d22a15f03ec8575555aa7a41141d5549fa93e377a98fc059006602bc98f54df89a2537a1c0c3812661554e5e88103148155460d1931aaa9f17cc2fb82c0aa9b03ac1a0554b891e51c4294811eaa93318c2b789ecaa8f194c3268c0385ee19e24e8cc030abe2742601d5470ac615bc6015547937e15544e055458a7e5492aa1c38b06fe04927eacfd51fad55060688240a69704ac9a5553f83464b52764cf2f1d92053c6e4553d85f20a2aa9dc1f907ad54e67148186aa6f539c34f93deaa6b539431255339876307c2ad8c16aa6340bc329552f88f210baa96c63b0c7230eaa95c563118d1e860a787a0aa530cec19c92c0aa4f1b3436283a0aa4b3c442155149a39a112257ac095229128965128af501f6040c4c34af593b203e457a5523818a0202a90d3130d42468221fc4c50a9210faa8fc4cb09314de60478099047d449e384912707552efe1978bbf26f1547607181aeaa37038c0f781aeaa33031403e5517866a05029a5c0f902ba4d2c1a35515a39a1132677c5290a4e4172671c63904d22fc2638d3ed047a3d4a387d3bd0d491b4e369870f18e218f431b8ce298e31c3c6388ceeaa2716dc9ec4c718bfe1c3c6385511a5a218f4828550f804e0ae415f82f704e154362fd94e6aa1713a434355098b161aa43604e2f82720cdc71755078cc61efa8d2c667234954161048af2aa070e2c14f51e1846a4782635c0250239315e62b80fb01fa289a62bca4b01f22bda096c12d284a15bc2ba8c56949b2934635527f80ce135493f550194fe03e458f5425825a325c096856918c13a5e76e8e97029637924eac9d513f627742a889ea9a5f07ec1e942a7866e50920acc2a71a5e39a40ac8d9e9a5f054c0a68d8893ab34bc9ab89d49a5f159c69754ff8d361a8c1ba54fda7fa16543548374a88f08346a2532fa442511c326510f807e443a170c2e1265d531e76b94c6a9f70cdc98b54f9856e4b027d1cfa306ae3c0aa7bc4750a814dde9bb8186a62f487498b9320a9eb1a6c64c94f50d6a53dc34d8c9929ea20243e0852f18e553de34d869d196a2e8c90e8e7d262f502c98b54f58aaa157c2b18c73183e495c4fe54f384021702a78c10f263553be1588652a9db0d841f583d6a9d71064a74c0290bf60adca73c48f0ca53c3e20c802887ff07bc78793f901c60ffaa72c6a10d320dca3d1c4bb03da1e8a940c2fd2501538e0a381252081508e01d8479274d243e0fc94228db30bc4349832c8da71b4c48786d9186d538610b867909ae194a007c0b7001d497e24491eaa21f0924a69408789561462008d0ed0f26021c008925e8e07035488746218e56065a004c0090e05186e30d86210d49498e30c9262a21f0bc4887413186ae04c4a2954df8d261472a6ec257058111c62388e26a9b70b7c3408310a9b3136c22854d783fa0512a6ac6af0b294f1e07593c6a9a74214014400d801a09caa68c0bb00914cbe02e932ea99f1854263910b0e8a10f40088086a113422413b54cd89560912871c7cf0f750026000800921c5532e16a9134a993047c8654c698ade15d46344e13836e384aa63cf531b6e054c75e54c597a22fb42b38bfc9ccb054c0ac815b1cc9265e4cb899a9d1f381c4ef4e159c2a3a3c0db8e7a9d1f0f740db8e8ea98707c409f54c183f203caa5fc13501e54b960d4871aa3cb198c9724a49876207e41d54a2592ca292407e8a249c0f381c8f28a2aa5db3b149768f3687471a941d186528b7f16fc17f80aaa97b03bc0d654bb819e) (ReplayFast.packedGroup 6 0x24940838397113d31962c3886a913f17141c4486b808200ec63242438b020464519410790d621047e888c1207643e449291ab11c6041c90a88110fb6350444f8849041a090c07f489f924a238c90a88090ed600f401d889f030e03d408a834710dd227e0be91e310de4fe444f51e3820e451a6a0d03b21f224947e891ab11c64854409878d10221f6c08388c110d6010401f803d0076063c7f08edf1bce3e0c10285490baa02ec6a083e0a3573d8404f8091007a00ec2c08a33031e045c11f4fd19fa2255443588412656249487ccf611f3b161c700c03b007a063c7b08041007617ac23e424390d62304020803f007a00ec1218ebd1e9e3cbc6db8e011dfd3a6e08a81869cd30b441964991816e02e477f48c98bba4bc2435cfd11182010401e803b002e051c4c88f9d0a5a04840ac9041119217744358877120a03f47348e950a923a6a435c03d0076051c00b852d024205642a790f9255a00ec01e8147002e14b40909041040a00fc43550f9807a00ec0a380170a5a04840ac854f0d6a20243b5935d26fe21c2435c86b10e20dc482683b5241d3e767e8895513223d8401e803b11de3e74a6390e38af20e227cec1471ec2028404f8091007e00f412085791f3a0d541eb90bf1a5334a476f50bf8ac6241a7cec89b007a3d84102803f06e246ac1da91bb08463e742b1923711fd3e7690888c093233e744c888eea06b0cc49ba4991807a00ec4c894c7207640d497b503b9fa225524c8cfd1132224147e88f9d132223b481d80f5040a230401f803d21c604ac44c8371076a42fc3e3929ca1c7155c102815d26c61c824c8c99106aa027c0488147047240ec0e380a107ae1c6c4584991828e40ec07a82051f3a3f44460803f007a26441b883b5242215bc2b188e29323223444589910dcd40ee04f8091028e090401e803b0bd205627cec1471ec2027c048803d00763e7412082390af2046c0ac4f9d9ec23f4446080a3013e00f401d94c725ee4b9c2bc811b124a084c75e903b120a15242e08f9ca07700f449282131d7a00eca63854f25ce00fc764903d20761ad440887db111a211c2a490d2a07b0d5c90846e78d6a1b9ca53503ba7120dc281ac54f21f140c62c283889fa34bcc46080a1013e024401f803d00760f5c7b086c5124a226c7e888410482084c764949f06ae3af27e8cfd1013e024401e803b0b164fa4878501d81460284020803f0d4e478a7e8c6c507113dae020803f24ed3be6020803b0a9e159c23e850f12493ba61da8c33807e00f4a3b4bb3a6261a7c90f4baf8c9e31325d0c5491e092e068018ee896eb1a8cadb8b73856e0ec25b8c2b1244a0ebc3508337040220649014b6f8a42412a547c6a50752512a519c03b007a063245ac64d0ca60bdca2548ad85ea537244ec6cd04ca04641c990b3116a492434e83350d463be44568a330052004c44e4a33a4920cd4351839321661064201841d1742507c5c948ad96e20e4c85988b524921b1c19a8ef916de2a3c4568f6b1f6200a45ba841917422e0451984e500d64b243188c33175e51645d94b6f82320e4c85988b524920cd434e86a31df22e4444e841516e6156c5b7489d80524f2401e889d0b0206325b9c39321662e4420a92ff0d962dca5d0c1190726432c5ced31b0452075c92e9538972315c4a884b71872642cc08c88b524921b1c19a8ef9124a2e847b58b71005210745ce95110a9e48bc5c84f6b882a4cc277cc3332491380e07d94a69b4f009400b917d2b0d003e3fb8e03206240747b5800f1df133ae33f86851fa130ce5db863b16e91fee3fd8ceb186633fa151c0631b4d06e60dc82a2a04b393c0de8f56a0233ddc2e6903a87a7073c62683d2a00b409481a845720793c6e0608f1a9c57016402f8e2a9e831934add4f1b817e3d02724c099245a0f524eacf491c9206e478d465fab5e438c25e82df0d06197a096c12d13a9400e80285490a8a400a802d0050a8e4042addcd7305ad56e635295b78a52149c014556baad63cfaadacff70d063ef27a5c69f1e9556ce0f9823eab630e4c1fd55af897a1a0c27a55ad81a20fb41964f799ef23d9c30a8f36ab57039c09155a98be2569e7dd9546ab4b53bc26b9202ab4715dc2af89e8ab4331bc66d8caf0aa2321aacfc1810a7e0492acec5db2b37025c04985c0ab3317ec157864e9eeb054c7ba559785620b5a98fc14b263d2f2e2aa8bcaa4f3135c93c54bd83562d3e29480f29007019440141e780b6079a1d2c1f9074a52f25a1c0af10992cde59b8b4f086e2d0aac7c093014e147281cc5f90bf654627e6c0f706493ed60f081eb1d89171e7da85c71ed900de01a80371da5171e2e3930e9f6b17249874e8d8212073a689cd131d1a0b147484b479606155457d4b3f8bf2125c32a4b3d892a563a4c9cc5712d2040c4c4499193222cf44cd855513252cf62ab856f168d26464c88b3d0ac62cfa72fcfb51cbe0b147e64fcba0721a047e5559599fa34143168cf2ab270f4497e924292334ee448c5591813a12542d185a520ee1a7c32a558f8b6a168a022c02d016e0554022558d81aa1472ac5cc0f183a15744e25589856238d2ac3c37f21953056291852522f519ce60789eb182a15cc64b45b18ce616c42a04ee78a86151477355858d3a1a8431255838dc212caac0c6310c01454e19d9152aaff13a4346557d89a21472abdca690ace)) (q (ReplayFast.packedGroup 6 0x2840488205041e081c00582e105b60b9c6cd8d9d1b561a4473481d68003010401e803b000236843098da8800323040388213040e083c0aa8001008200f469b8439120d000649288251ec215e4411854f11821ad4409878d10121f043f081950c2616bc00080050c0a211441186af104a153c00d810700621c1c3a2827306aa0e84134853311cd16be41288230a9e1ad440387cb0026012437587cd10923b0440f85af0a95212641288230a9e2304423c6b510261e34422c2e505b60f7a0cac01b020e010401e801720a639aa038c823104a153c46086b510261e344088725101e1b942c281b50036004c04f8091008200f4018815d02c200b40388ebf048243d42ee85c51dde3bcc05d84bb29a213bc37586ed0dea128437c87bd09ea18cc745806d060a38840f3806f1d6901c608388250c2601c40ca48239ec2209442e81068b0b3d8441281070b0a208c42b88549047006c2c2882310961b6c429884f013e024411c8107008200fc01e8849108a217c1bf92e9108d21262c2884b0036208c82688090f82213c94e884890bf006c411803d007605540a48d068b0b006c4278f610db620942a7885f124a1614430883f107620cc41886b510121f04a53884504d2444441c4861909e3d84412809f0122006c11c885f124a161446086db008200fc01e820910c223a447688e325ae006c412854f020e04ac445837f10de2114953486191820824427809f0122006c11c8017023e55ca42fc8250036041c2e2838907321642427c09f0122006c11c8f610db620942a7810700262304020803f007a00ec2bf857921c624941bf884f112a20ec47f893b0256084c75b8d971d7e3bfc94985ab0e51213e4128f610af2249400d90e30afe027c0488239020e010401f803d06fe213c44c883f120a22fc974484f904a3d842bc892521c6041c1bf88c1013e024400d82390a9e09a4427820d10be4444448484fa222213a42fc8c1007e00f490883b525da18bc49946db808200fc36d885f1e7a1a9c31485f3119d217e08386db104a21764aa8857873240c236dc90700261b6c46b482191d638c447346db904a217442f83b51cb621842a788c10d6a2044392801b0146027c0488041007e00f44208821113604ac1db885711de15e449282410b82084c0b08eb71d7e3b0c36d8efe90af006c44d88b1108204ac35a88070f9620243e08e030a96215c2d4921d1225217e412854f0d6a201c3ba88090f82006c420885f2162226a42fc01b1082153c083837f21c621ec88188ee90bb00fc020873b104a006c42e884110c2217c26190551265217e050809f007a0f5c44d812b1dd92176050854f10ba041c357801b00320ed472d83a11162237413282ba90bb00fc02086270cae1cec46086b5101e1b94050809f135617cca1f83d7129e480443391ff1161209642e8825203a255400d8107203a0284020803f0c4e028c8b486ab0742253c00d885f217e210242fc6ab003600f4420889b120e04ac781863904d224ca412c825127d2176412801b0026010401d86c311ae24fc420847d10d632744d58693299a027c00d80910482249441280131182084c42e85750aba241242ec04100763bf46e08f651ed23d1425f8728904b041c009882510ba235c43583990711217642e893310be028430680a30cf222dc01f803d1ed6231c6988ed30c2a3c22698c547120d231e020803f007a00ec6fe81531ded22de316894e90ef184c6cc485f80362102412c82512a921764128f610846217448288ed003620fc08380170aae217c095889906fe21dc09080fd1a61217e020803f007a3b3c8d88ef090bb3d8442e803b0122010423e842101461b1428d485d9ec2108c412886b0d86027c00d8091048224944608041007e20fc47682130ad23baa42dd0151f1e184c80448258036041c0099111116e350431986b310261e344128d6d11960a64133885d118200f401d83091bb63a2a412c8c1222222dc6a086330d66203c3728041007611f42709047104a216c34386571ed6158c47d485ba22222dc6a088c10c661acc40786e50076010423e84e1208e2094020803b0846230431986b3101e1b9423e84e1208e099c42f856f04d2451c42d4825803620e41338824916f444400d88b710121ad44638ef910d624942ba8839084620c2463c8b71012006c0098d6d209a231a45bc7c12222006c45b8d6d107221ac2118925242620c245bc01b1182027c0488041116e21ac49282410aea084c6fd8efc916f1b2400d8013013e0244020803f124a22dc12085751dd73ccc6fdcf650c263dca6a0c01b002620f4468892d084623ac2b790208037006c7b04c65a0063baa4d5c041007e1c423c5c55b2525006e3c5801b1356041c1cf8955129e49d449949ab884623ba495c6331255227e31c862d1275218634f869b008200fc314478b8d92227a00dc107072e241c00d8389020e0e7c01e803b0b0e08ac0c480f5244641e443b43e38f160f8a00dc9ab0036218442588c10a5a041c6a08c65072e37ec4384c658a9e14b4083803d0076005c1028c649a832304083803d0076005c77f8205041a24942c38c65a64e0622430d34d1355006e08383971356319400d854f228e4d34438401b8a5a005c091809f012200f401d8189047e006c9a688608037010401d847d0a06099c00d49ab9356041a632cc65113f) (q (ReplayFast.packedGroup 6 0x2494946808b1d2e222486880df007e00f404f9476811701c441f808b186620a2009c0010d9a000406f83f5124a3cf406f8001065201c41808013107a20bc955863f0ae21ce2009c01301be00041f78071124a3cf42ba803d007e0dc44438595007e00f46944085800202140f340a18ac61302042c0df00020ca40388041007e00f41c8808506fa09a41a9873b014220fc4a68905113224bc97b812b113e0fb47748eec8143037c0008391010a00fc02083530e764fe4134837d013e02841f68fdb1dd2415444840a180e24bdc415408580020e4406f8329014602840428db30cf2255404f8ffd010a000401f803d1f320e4406f83ed1b66027c04880df00020c6c3708071108200ec103801325ce393c0948dea840f00fc01e803b1d9104a61738b42811701c406f8001065220f431c8269107102160388017023e00041c8809101be0c6c370803d010a20fc4328855120a226479e812b1c3e01ac20f88de810b01c400b811f00020e4406f8329060204a40458207107a108c41c91110c7220ec87e8084840f01c4045854f01be0004194803f007a00ec2b194c7111a24041f6842311f618e4a3b412980e2005c08f8001072214fc6ab407192aa037c000803d007601c40948393031e078e1fc8000825304a406f80010032058618d826c825301c406f82690002010401f803d0076005c194839b21d628cc70083ed0452048c2e9837108461e640099339110e2334319947680e3037c0f1820f0252249400083930486153c1808041007e0ca4134807101ea058431386572416202440787c10dca081c9268820840f240471888fa82c309a40008329013e363c3f087c102c2493448088fb0c0623fa04fc26900020ca4139820704e624aa038c001072600ec03880a3013e00f40c383530d46477c8b185a1122509ce31786391271083e0f1854f0026037c000832911a209a497f88ca840f000419482691259078e0f1854f228e21b20f1c5870711037e06f81e283cf1b341c441e3817a0e220cac76b2545058647388eb0c0623a2094c00107263e72083c0fd20f1037e000803f00760e4414f40bd8d9a0002045c08b0aee157c419408baa5620ba018c03106a5021641f9271107901c6000803d007608a474d406d80d60b32024c7e30e6900c6351854080373a2c9b39042801336d475d81531e89000600d88410b0a3d8441281070142027c00485790062081400088f500920dfc036833107ae4dd2036c0011141012600d801702424bc44504001904a3d84004857911de208c412854f0d6a20243e080010062052494e4031820e20942a788231ec2002435a857900920004018812b11160dfc7d0886e809300040188823104a153c00486b510121f0494e814b008200ec6848d0b0bba15246874031904a153c4118f6100121ad4404876b0af2238c036935d10e1002600488c1124a084c04f801b0122090400088230d5e16147b08825014616441c4803129ee01b403885210091002646089250426027c00d80910482000441186af0b0a20942a78389006201b490a88110fb601c42a480090ba901c6020803b1cfe36ea004c823124a2304109801b071220942c286af006201b490a88130f1a0004094809f012209040048013007612e41f280bd28a24204742406d8012000441188250a9e041c460837f207a2232024c5bb0a92225a004c00110461abc2c288250036230404f8091007e00ec00489250482084c6d8814b1cf200c62c8811b0711002641280011ec215e441186db0a9e010401f803b001205240a78dcb0062152436488ff11c624042258532806300ec01f80010012053c41285db1ba5002641280010b0a004c01f8031009201b40a580090bb63cd2004c1b5007e177474481c7039a3c5472081e3001101b601f803b1b6217746e94049904a00047b0857910461b6c2a7854911fe238c35a88090f8214cc07e887104d248da018c1b5008200fc01d8dcb1e62052c2ee8e871f2a071c0e681eb1e2638fc004c0df101a3a02000c03f007a00ec0008d99020e2304018801b002e20940048f608063208c412854f1182012435a88130f1a2044392880f0dca00fc01e803b000236640208ecb0b0a06d400d8013013e02440188eb702ba090487a85dd005a17147668ed129a202ec25c86eb0dda1bd427786f90f7a128427a86331d1601b41828e1d03ce01bc7594049807e00f40008f610db620942a7801b013e024402481611d6e202412087c10af214bc4744049807e00f401d80011b3223047b088250036041c00b8009842605544928e670af2414a000c8c110463d8436d88250a9e00040048049042624942bc88ff11d21ad440387cb0e2e13142a540498012021404580710db6000441186af0b0a20942a7801b020e004c0b088110e4a057401680490dd643b413b8355074222a43748331076a4dd448641619046482c412400980e20004411801b0026027c0488041007a00240b0892504823afc394905b224a23020b0c00100e2002436d88c110463d84412854f002615e447f88e90d6a201c3e587170e523bfa004c8c1104620942a78013041e081c423800882bf1b8c35a40718002208c36d88250a9e010401e803b1b42058447f86b51026201c39387cb02be152c07a84c500e1058641188250a9e058439392a480e300f401d80411b4200042c280131182) (ReplayFast.packedGroup 6 0xe9ca98424385624aeca7741c38c960ec2097c00116ee306461a8243025e070c46d84830b32125c2cd93068b33000429091930b4a0adc0d58585883a00a2241cc19186a090c46d8b772142081c19e83f5856e0eaa0e1cc19025e148461a88db16ee070c9ef81ab000253aa0e1cc19025e30e45bb8c010386307c28a84e909060fd429ad28b1cf90fd66008243186a0fd45bb41c38d8a30045bb8c19186a090c09784830a16291437e8aa700d630a429081c3032613d694585a4838730e4a968c19025e13d42a7922f01ea070c024c0490c01142e290858489073064097820f8a424a2c2cf412f800230d460c88db16ee083c2f8812f0593123c32982b7083656dc01481ab27bd04be61a812f183e090c61c8b7718021454274848305920fd637e8a45154e01ac0418d20859330645bb923507e9083e1218c1916ee10bc10782c90d4616641d642c9987230340978c29085e083c5bb8c350486306424783f50dfa2914164850b0be630bc316853515d2040c966453596ee306461a812f085e30e4614820f0592090c24783f50dfa142c34c93df11ba415ca90450ba7be123c3299313056a2a3c26e86a70cf10fd64919320859330ec60292fe841f30d460c848f11b62ddc850921f0d3e083c329412f800230e461a8c1911b62ddc1fa85b70b6a14d42f886cd17820b242478653262656a4a7795471006142c553860d09660c2403a812f0836353c22482731a990b2616485af8d8a30ea164d22718320fd460b8c0d0aaa300461a853516ee1b345e082430b0a1bf45228aa700d648d461c8309186a464c15082c921c21d622c2c00103464c8424b93068a6b30a460b8c0d18721b1461d952d13690fd60008c39186a306446d8b7707ea17c4241848f243e194c34d86a3056e56e2299d405018e0cb21facc290d8a0fd2225c30900d61d7a1facc3b2a5a4152121c001186a306446d8b7704860fd429a8201089614842a585330be2107497e86a50d4e17048ce84952441152e2a583a727bd14ce60c844b0a4214d410083f5183e090c61c8c3511b62ddc600851509d21614945922f1cfa169407a8a45032606ac06f87370a65161660f8c3518322ddc2c185c1138e125473e8a4522be082c6a1444b8a6a08041fa8c35183216142f8844b181a0fd460f8c391802145427485af236635922d7c3f5183e30e46008c0d0a6a16a42a785cf24561f522c2c53504020fd461a8c1916ee10bc247854b074e16942e0869b09ba54822a5c48f29ce19442f9919c8a6b090c61a8c1916ee0b3429a85210c560c940d483a7251617c471a86c724d2206229acb77183230d416684828a6753bc5534483983248d4913859e859b487c41b869f05990fd63628243848654cc00083f5048630ec61c8c351832236c5bb8c170ac615544e38c0d257e40e4290810d09061074366951925fa0adc327919d24d623e2241cc19257e046457480f5187630a4a96879687eb090ca998001186a306446d8b7707ea428460685210f3a18ac192921f03520e941d38495251638d4366918124d620621fac243276e30ea121cc3b276a0fd461c8243040216a460f8c3b186a306487092ff0fae30a42e785f11802112e989843989ba1702121c00116ee30d460c88db0486303419290a1092e41745bb8c190a4230d446d81e287eb30ec60c83f509062ba421c8c0d0a42112c60c8b77254e03d4277c8c9245d120e60c83f5187230d45bb8483181a148425f8a4509de13d461485f12b124c4c55380830bb6555c60044f5a5fe30ea277cb770662080461a919d05fa17cc9318617287e3a8225fcaaf02362322241c00116ee30641fa8c17040230ec61c8c3511b6438497f875918521b345e085e3090629143e189c7097e38d49f082b7056a0e041eb44bf80020cc447c919d19de130a241cb77066230640d1826703a60ec455380690542481a1facc3b18322ddc1fa8ae908723034290879d0897291426089c7184614aa21ccc1916ee486c07a810301fa29144e3822b25e10fd661c83f516ee236c60c8c3518764bfc6148e35074e0e242d043f580022ddc60c90a1186a236c17e8243181a1484315832503520e9c24a8645040e02aca7086cd23ae42aa121cb7711b6306461a8305187630e429692ff185217c416682430713000467743058002068c5ba921c859b123ca738eab0b4509ce1fe942d097e120a121d2350b3d08c60818534841f0adc103c0012b6e48fc01441e781fe491494341e3800210a49ef81ab29d1040619f83310239037e000902e817b042c051c00122f5027e000825d22f617e4adc4091ab1619ca045c12b1a71021628a8d6480e304ac6994041a182175a01fc001103a487415695b6807b50a40eb403b83de071c11c4019a7d6073420f8124802f00049df4013a78e04fa000c0130d8e0002009c0df00020fbc05e809f000201c400c8017002604841c8803f007a00ec7cc808b0b22531a009c01300020fd406f4013813e000406f832900e24bdc41f883d002649d441c4013803201c404f92f71062028c009808501be000418d8091084201fc11881010081028e04f800101be0e441be92f707de022a04fc1e301bd0106038883f228e209a00cc00101be0fd4009841f0846037c000831b003209b406f80010636024403f80850652028c020803f007a00ec08d837d06a6075c118873b07da)))) (q (q (ReplayFast.packedGroup 6 0x48bc08e80e3272a17cc20846e78a5a15544c286e694c327dc14286ab065e0dfc1bb8991146707f409f80e1219527de9b882850d56252c1c5858700a652cc4fb849f01462184091819120ce0bbe17782f12a69127e19d849e93ef148495f810d10cd248e4fb892319e127de678863f009227dc4a58c7b136a32fa4fbc9f7117a28ca51dc33728ea0eb2519d2af162927de3d186cd140a18fc3d1804912ab0e2c11582850d56252c9b8858700a606440c794b3021204e4383843500524514a1f862504960bf44aa84450ff246bc05585ed03464e124eec287287d27560d08b4e917b1aac45e832f1296369c1bf8285232126d629091d7083e1054014882f0be64f723d1c7a319e124ce02981170b024ca21c3c6ab070e014ca59831b125e1a7c8b9492f870e014ca598317050a24bc49949ab8602057a4c8c2850d560dcc4a593710e0d1e8e3d18baa92ab252c9b8805329664bd41778f47223e0cb437f8e8d10c11e8e3d186d5078218cc4929171196d253e7838a05042648423d1c7a319a524961e083850e99244e11e8d3e8f47244c67840ff841a3bfc35a8de71022204c4c8804b0fb61e3437585d701fe42ec16e87a2922729c45d5863312260dfc4a68ce6922718cc35789250da62c3c489894f071625524a7c94f12ab47a44ff494f8b02326c2ad8d56924b24941c58b1523d22812492cbab0e9a0f343558337050a0ddc31f8049124a33b42f98012924b4dc43a683cd07961aac19b828506ee252c09b8053129e52cc2f98861124a56b463d85810d4a14f48ec494f850a252c21a8932929b099419b894b0d560a141bb8c25014610d48e6943e82c703e40b18346927f4dc414286ab12960cbc132837306ee4bd48f381fd047e0f5488e82fd29663a7c8868473014624ee0708e1692671aac3128933287d24e6a1f91cd1cd924ce2228676925f252c35582852966189418b83270cda24bc1e480aa925f252c14f8371064e24b609c80aa925718fc02449259b722c52491c63319cd244e4898c7492331c1c3524913961e36e4535490da1264fe4483c0e3023d2416ada8fec9203125ca7748ff8e522082277c4ef0f3920060f98801047523ee24b864c91eb52d443248ed823652d447648ef80f2074a476c8650a8123ae9db8c0c91d319b433780aa91cf10bc471c42b080612ca3aac66d0eaa134c8f548dfa7fa1c6a46dc20d11af01ac68b48d1841615749a548cf82563b8a466c1e50a81232ea2d811c9193082474548c781e600a2460c30913a90c4e189831d015522fe6ee83dd1b8922de04a90689163025c05382388e3b1c7411f48a9a45e1504292803c9143037c32a403d807a075244fc11b27f1226e53084289133100439d48978322063410f8144912b033402a4891a7fa503a446d3f7281d222e08d958691130bc4aac47898c721e22443c1f9261520a6193882890f7031c040400180022dd2401c00110050a8e00082a290e30004adc486f800256da436c0011e9521ae000903890cf0004861486580023052430c00113b9217e000951890bb0004ac848578002246242ac0012b251ff600087fc90a700044fb484f800247721c0c0010701212e000913890930004a984847800253e2422c0012a512106000927e886b000421a470f80021c3a41fc001177d20f600091a49077000488048398002534a381c0010e0520ce000928090630004787482f80024f42415c001292916fe00085be905300048a54827800251aa412c0011675208e0009456904300048ab46d780021b5a40fc0012059203600093308fff00043ff47f380024c123f1c0011d4d1f3600093d68ebf00047d8473980024f32394c001179d1c9e00093a68e2f00049de470780024ee2283c0010a0d1bf600092fc8df3000498346ed80023e6a371c0011f8513ce00084f28db70004960467380024b2a32ec0012285011e00080468c4300049364603800249ca18ac0010629177600091f28bab000490645d3800245322ccc00122f91616000907689ff00048a742c980024172055c0010155079e00084fe8053000401441e5800241220d8c55521c104be0d885a281b30cbc8a4404980022ddc46d8c19186a012416481e701b206ac0f2849725fa00a415b83ab025e2ddc60c80d9034629143658bc1076a1b243618c1f2a6636bc61d41e5800206ac8c982b70b0903660008b77009230d460c88db0592079c29085a5092e4bf41d88001183230d45bb88db025e012416481e70a42169424a849708921b2c3158b71154e300433e82b70c9216ec9828029148a020c06c806b1a2a349c68e8d1f098e0ba432e81e50c421fca164c0010be20b220f3d2271802166491a8b771832068c5228193025e012461a86cb178217c42cf94ef0b522a9c36186c9183e30140f34599983248d42d24049986a306446d8b770b32148402484f58832078a024d28b16ee306427a81a3186a174c2cc83250dfa2a9c0979459185e29140c98c010d962f0461486c90d86307c61d92870c5e01222e9cb771832068c522812f186a1b2c5e08c29076a0e9c36486c31e16307c61d8c2f041a18bca998af289eb30642cc852109e916ee31585210b4a12542d7c6c929e5166661a812f183210bc2479459185e30a42cc86c31876301486f4599983230d4097842f091e51646178c0d1852305c51d85ae890700049ef81ab091e) (q (ReplayFast.packedGroup 6 0x24be4f689df131a36f44b6492383ca150420c885e917b17040fd85a48e9b1a7c42785408dcf21bc2cf454d8b3e168407b8f20882355242aa856313bd057e05086cb0d921abc208815f0a9a1654607892f117a24e22a6c15f08221d34497415f88221534496815f01421aac14291e50dce2c74197837f129a26441bb90c9127e07f44918a5c92730dfc63846e7929622f457d89b5161115369b880a10d560a148f2894b0716127c0518b1c8823153420886e7125b24b464c857513d924b62ad93728dcf104437383b501421aac14291e519b21aac14291e50d6a204c3c6881b142122b64a78cd28dcf104405086ab050a479451d8bb4882310442a6c0a10d560a148f28bf688230284357854d082254cc2b8863d251d10462a6892d076a0e2c3558285129622b4208817506ee1cec20087068a9b24b41da838b050a4dc4029948329661044180831f0656153c1ef854d0f0a1dac1a580f50dcd24be574863d1629057e0af87c286871644638415f850a1aac050894b0716127c496815f07920f1c19494b3009a02ac21a93ba82bf057c357852d0b1a3014050892d068618f44568bc0925b0e2c14286ab12964514a4c83712b0a136c09c866b0156212c02694b28687057c3a6852d17e20d0c58a474d87160a14355849f129624e21a1c6af0b1a30141c580a1068622b43a6892d146122b61c582851f061aac24f814723ca0d544a583b50822013421a8e6d287e189422391cd0cd6471c19b88ad1e423b7c7d690ef1e3924b61c582850d56252c8a2949906e2561426d81390cd61f8c425939c82bf057c05047c3a5b24082208c9ab2965057e2969371050a1aac4a5838b00a6127ca4194b3063e0cac0518411076a1534091815f0a9e1b9ead9819082bf0c040af89ab15c1057e0af852d2aa6486a2a6c6ab1296153419b8e2f189a1d54301454d87aa04e4383837688230e2c14286ab129652641b8844512590e1e20a8028814326dc373863901420e1c57f837f129a2e2a1c3c6e70c7a01244aa892f014215340da82850d561b9c31c83870f8625a42088b0692d30cbc1bf837306ee07f409f80e101da52923e1c92f01421534373863916860dfc4a687c3170d255649780a10dce18e44c4837f129a2692497c0a10a9a06d41c386e70c7a1abc497838b050a1aac24f894b130a331c49cc32f086a24e2050c6e70c7225544928b8b0a9a02844b48955124a1b9c31c89a492d32554373863d125f24bc02449558a9a0d0c0da86ab070e1b9c31c863d12aa304c4c289e912d215bc62f8411191925a631c84c113d12556373863d00921b9c31c83870a9a25541a181b50d5625a45e58563082227ba4b4c6e7070e15344aa8343036a1aac4b484110a9a1b9c31c84c113dd25a631c89551b7a13044ed4955836a0a14355894b0716127c4c284351cda1004a1f454d8a9a1b341c3454d8dce15343e5c639196115361c386e70c7225542a68a430f9628cc51347cb8c7225a42b186ab06864ab4525841114b515361c386e70c7a012431c894b0a9a2f2c2b189b513dd15369b882850c72252c58789b5154e1c1c5ef8579129626d435586390d6a201c40987cb0f1a15345a78b968a9b08141f083b50a9a51ec0b28540969f28ec1e583cd03ce17b49c28584961f18e48108c889617472c978495592aa0e1c3738639130a290a4aac38712aa1b9c557c63d009126de37386390b5718bc67d43878dce18bc31c8cfb0dce18f402486e70c722c3c57983870b5632544db8925173d26de31c89f917d2413410488130f1a0f841da899106fe130458545ab8dce18e458783870b562dd431c89e904162bcc0da823d09822bfc1bf8d3e8b571b9c31c8aaf070e0a143738639161e2bcc0da8355047a16ac5a78b208b5718e431785ab098226da2d5c20d0d6a3bfc94988091022204c2d685ab0e661f6c3c691f90bae42ec06082dd0e8234f25bac92517152d3e1bf894d127d2d0e57b87c313112cee19b83c11caa43ea587c6ab12960a149b8838b00a6127ca5982ef014621844979067065a024c587858123b214f44334b0f8d5e1b9c31c95a115712a9e14286ab12963a7c312869f109e11b42a04387870e1b9c31c8aa715012abe4928bb8954f2a9c3738639155d2bce5798c950ac627e2579c5750ab627a256ec2dd0e852abe4a589b519992a9e3738639117a322459092af14290e1e373863915021aac142838b093e252c9b8805310c252cc17783870dfe419c553811703ad0e1e35582850716127c4a5937101460e1a553c6af0dce18e4ad086ab050a0e2c24f894b26e2028c55c4a6b8716252c24f883894c3044c01446e799e218cc3738ce693ef0e1419383fa8dcf1b9c4928baa9363158c2aa89d6925f1aac1428385093e252c9b8892f0d3e219a373c6e7194526164fb8a608dcf18fc37380489247479c1ea85a105fa2a6a3d1c41510bd1b9e49187a3130a298451986e7146e2b7405089b08dcf248c4c287a314c228cc3738c7b14d6158c5024a6b8f4615e49b882850d56252c35a880710261f2c3c68a6b076a26442a685410e0e47041bd454d8d561a7c351943f06f610c4093854c94d70f845388209140928ce14286ab065e0dfc1b98a3306ed29869b882850d56252c1c58053093e52cc43082ef065a4e148f042ef8d560bba4c2c6ab12461e8c4fb8a610dce31ec208c579083e) (ReplayFast.packedGroup 6 0x322407f89ef0aaa32c24f7ca5b01fe27bc31b8a1518720e2c2c38d5693df29144f780ff19f5296e07f8c6f228d27be050825f0be203fc4a586ab050a1e64200870710e229ac4f74a4581fe3402521c6ab050a1e644a5838b093e27ce20089689383252c4b4c25f0051253e0f28126802717bc35587990c4a1114009493b878e0dc2497c0e7024122b604a80a90a35004e355816f25f6004ca3d43798bde253a187c2752af903fe36480fe824f217c29540ff814203fc21180a104ce049c05080ff0d9624ec4a587ff0d5e1084187859106f24ff4070813b115a24bc7148f5d039d22b62899239270d0de618786af025a164449d894b0142097c07f87ff004a049c2108845115a17c41bc93e50d6a20244b480f513e50de64a587f3079a0f2c4a6837900a20a6c41e869692d3275424c80a90cca0ae471a492faace025c9c99308915b049c1d9cc4d17690c3e09380a101fe1b2c4a587ff08422114029838b026e0424a418187031a089c03f830f271e53fc07981a117350c3e0cf938a824f028413383b30d5e04b40508269076603fc050894b0ffe108436586af0b22020c11e88ad024e0c3c35a88110e4a24bc9f68a4f1c0e0572456c1250d5e164411e8c71125e0a746c843b38142099c07f8053127602841d985f1115a25a42a79567014e0de24b4c0a104d21ad440487c10a5e2702472c0d7107922b6050894b01fe1ffc1d985f104d21b2c1c58053026e14044b4847501ea038c9ca818f11ca22b44dac8d521ae488c64c48ada5c64fc21d9c0ff0142252c3ff81370716014c365893b108a0ecc4568a43030d22b64da88ac9487038c513d09317690ece07f80a1129621143ff838b00a6520c8fe8137129a289c0c6818f01c607cc1d94a2788ea03fa49dc0ff0142252c12f88450d5617bc142887123ca33221bcc94b2ace11f404b8a26861f4ff449d4005861e00141bc876493e71f0429b8b8893cf14bc64248ad915a1a5a4ecc139079a0dc24e0d14715f525a6289847708ea06440c688b722a9236623782910f3123569b58c728b0b4e540c64163a69a2c0a03dc6e100f6503207fc0a10cfa1abc05a80ff0b0a1b2c1348c0f27da25a4a0d8163138e23545228c1f11b203720b1c637141a29e40b18cd68f6b28e4104820d13e91616050825f0b0a03fc35780b512960e2c36587b5083a079442f8707005204dc07989c10a9e25a435a88110fb6012431b8a7919ae312c10693b09383062c0c6804d19c91ed605082690d5e0e2c3da8c051aad1ed62a786af014203fc05a941b138218dc3da49c199024aa453c49bf8a721a924c3c1f92a3526062e08885064922b645b93ad115a19ea4b2d34321991f0e03e82d68b0b03fc35780a1016a16143e18c0f084a097c365823d13e60cec4c0837f2a86259414e8d9101da0d9430586a49303028435780b50b0a1f0c3658c0f18e125964c0863712ca27644c38dbd13cd26064ae8981138236f44df49f39296272a4ebd4c713e1272e20d80288f8753542c2c6af014202d44a584250b1a106c383825f071600a409b86cb0b0a06340c5804d0522339439180f28b0b1abc05084250836252c12f8029026e0e2c13480ff016a56ac6b787c3009a0a6c148837113e61a5c2c285a1139630623e1c6af014202d4212894b083609a42c686cb04ce097c0148137071603fc67c9483031e43cc4f986f1136a1a5c25984d70cf6275c3e149b5936a137a4f9c0a10d5e109405a82691ade56ac07a8c05095616949f849cb8c6e33124dac32b2b650e0613183809363143427e80aa92d32fd431b8bc081ff02844a586ab0bde25a405080ff288925a620e895592aa329207fc0ff0141244e04b88ad814e08fa3e1c6af180a2c243daca452552303207fc5ef083639b2050c0a10d9203fa3a1c9b129023162395c963139601ac4bb41c5838a316c2b189d8838b15bc2aa89e6836318dc02441978982281a07fc91301fe334a0afc5810f4648ba07fc15f0c6e244c4da80a10cfa2fc449a893101fe281406e8a71115a0ed465f9171175503762ba86b510261e3440887db10121ccc10990d30bae3bfc1f084bb018207b416e87430f6a1c1403592870e56071406e819681ff244c4988935136a2fc40af8637185206c40a3838b0b02014c651855b01fe29c4ab08cbe8363244c669891303621f0c63d41b192263ac44da89f317e231ec0d886b52436204c07a878d148632fa0d8c913194626d45f883370716252c538820d1b7a2c549fc826504ba06c407a87350fae35f40e285d7032625a465f84e113ae4b52521cb0b22e127ce4898baa93af21bc90f848f136f566cac149ab93e6159c4eb415f9226057c6734913936a057c31789ab141a335c5fa8213148626dc58d837f25d6244a4dbc15f0c5e26ac4db8a4319ae28342ba84c114f255946624a4399ae28342ba86af19024ab458d837f147716446ab4a33882a1c9a4d5c9ab0c5e057c1c58cab19ae156c5198c810b02355a519c55b204128c643785a6944f1e6c3fe49b78c5e057c5d849ab82be26aa4dac6cb014126ae317863d185d26960b28370932308840ce937c84b3096432849858a4251c249cc93906ed25a65388ac500d6311a4aac287129f0794417494d8a02144c055437ba4c61a5a18ac7e301560c54ab6417386e605cc1bd493f87960f340554939865e0d7c09f80e106a5))) (q (ReplayFast.packedGroup 6 0xa7c2a6c41528450de6a4b83790e4d0dee4a581e50f4601f43388387047a024c14f81430c32187c9ca90a6854b06fc0cb86cb0d9200fc63a81bf04ca06fc18f87090d2e19a415281970d961b2401f80130d5e252c12d81e50f460e841c3833f06f60a7c028833f015630cca0583b50a9a24b463447a38b021e8c2a04709832e06fc01f894b0e12096c0f294f7191b044416047098e1206fc0cb851300fa144c18f8c350f8635cca1a86268e131b2c0df81970d9200fc3848c7584b6252c4dac4150f991c264a58197007e06fc289831f04b614043e187090ce60aa48e3894d040226d41d3862b076a1b2449686c918d31ad4409878d27da0f845f049b58b021e8c6ba470998660b0620a8860807f06fc0cb89b5007e0b0428293a3063e4b0c34b8f9f0e110b0601f8197136a06fc282841300264e8c365807912960c7c34b8f9f04b621841608c34984718bc5d84bada94e323a503c71b11ba066c87480aa862b1a3c313403f837e099401f42c1804a1fcc85580251866067c19f8855076207cc16981d2807f06fc4da819700261abc4a5831f04ce00fc04a8093012e144c039805126ca0c5436582d707420f5c12d82c1053e4eb43f9861f18ba00949c683a9221d00fe0cb86c9007e281c9b4854f149a523c85a4a07807e065c36486af26d2153c62e8053025900fe5038bad032e06fc28089b518461b244a5803f0b8208046344c23940e308a634c19b129630cc1d782d303aa074c10f8120940f281c36488d591aa159c8fa4a07976a065c28081bf136a31a418f894b015619ac14182a9140e561422183b1033e2182634c1bf032e26d44a58c6903fa08040f9803f18ea2924169890f01ea4a9c58e4c7592961bf4221873b08ee11d4147818f13ad31a64da819b032e0eb437c869d0d42110c347862298bb11f4221842c936b06fc3648265136a3172518c1a91461317635a88090ed6321458e8a5314f926d6abd88d5168e040c4da4c5b835231242d186a3281531260d485a4987303dc2594c35863e0b5c12d942e9867009441086f9055206940554c29a816490a611d1f719712eb688a8bac982b0e445e74a4d949a18bc4d541bf8d92065c6118423037e3052611c9e7182f396464249e78d6a20243e089e6982b33dc3178cec982706ac9ad4c0d867e52f24d5cc69135530061d281f917bf491c1a94bcf82360d4c5e0c4150e2d225e08b858124ae149444b4a9b84ba2a6a1d9c62720020eca0dfc6c9037d2a6e00b8a738e2e0d4a503c94b0c4e1a5c141894c8767167c34d8a9a837f0ecc53e86c9037d197e060865e837f1b2c118819700262ed4503839714e624b41cb823d066247ec95293ed0f1a0f841da83ab075a0fcc0c993f7037e03d412e91fd053a4acc3358d71288e36444fe4a738d962fda535c4c92541281e4a5833127f2260484980e30cd60a0c98880a293030cc49c1953b212508c658e81971302108c1189147190a155452b4231832e26042118345046232124c0cb1d224633b20cbc049032e09a45e047a9833e1fcc0ea83b103a203cc03985e907e21ea4339419780922c7431b863f130233d45e78a6b13022f045ef8197083a18dc4a5857704be07940938a06832f26045358bc117be107431b894b04be0794093819714e52f7e31b898117be15c466a4bdf94d62f044c0863717be312466a84e521322eb42d48fcd19812f7e2128a6a979f1abc05a8bc18c6e18f44c08ce0977f046c20e85410a4a0b225cec39b17392d3e4c2922e930301244c08b4e973b045c5ce4b9f88b637ba5c5d3c51bca117c7ef49818d922e2c535841d084a26046644b97834a52fa4c0c521130219a45cb859f099e13648824b97a002427488249819c7a14842cf85a503f626025c5c63d19d92e1e0b783d896eb2bac4b44b4f8c7e3402535cc5d14d609a49b44b4391ba424c0fc936e961721bc0d385a4954f157c2b58c5894d72abc6764a5b8c7a291631f8cf0948702541418b04947710d431249bf8c1626fa4f7c097065926260968a3a90a71bc402443798a9e4da21b7d395023d06c603b84b282ef1f8c0eb40ff8bde1e642008ca481b305cc0bb9566814310741bc401380260284211892b0142004c21181b101fe02844a58013083a097c1bc8cfa80270284429826915f60284134885301b218cc58d80d9002615bc050898904d2099c42986ab050a1d541b78799070a0a645708a8523e2274e1848d509313028413488531639004e0098aa701b218cc050826910a62c6a1b7c5f10d560a143cc93570802270206cc0a104d203fc4298b208027004c522863319ed004e05080ff00260dbc07f80a11bb21aac142879909b603644298a431311214e4f7863310a6274c9578c8093a7028452d825f0be2214c4f7894b0d560a146ec87550f3247c4a1a840113821c1c736882f0ea24d5c43888d901da0e1414c947b076a29ac4e98d91040a48445e849d3828e274a535c0fd0ade3aa43428e9090a7214c4f786330142320412f894b0d560a143cc84010e0e29ac4ef485393de18fc31980a11296296c12f8aa7009228346558cc517621ffc42981370aaa52f46c0810914f12a9e050825f0be2252c35582850f321004383887114d627c252dc9ef0c6633dc1b7c63f01fe028461a80139bb21aac142879909b64bec4a5836f228a004a4f7c0ff13de4abc64449ef81fe) (q (ReplayFast.packedGroup 6 0x1b1c6be409191c60242693c225113a16543578d0e994335b41fd49eb8e2e349a471cc0f13d51fee81b8efb203e18ec31f8549194108961c887fb04d209741328d4d044a099488688e30ff5353e033848d1689238e134842f0d9609a4366804d11c6147404e84d104e22d12112c39104d21fec112825d04ca3536217842b080609c401285f90ca60bdc15c811f27f1228645086110c263f9a450cf7f0c1e3e221c9c75f0ca5089636583910ff63534366829f0d8e163460288a10726528c1198225168a00942498719208a0bec6ce449391d20a0c8f58493015522861c886c704d252cc4504d4d8ff636e46a68237044a528c5a28db500920c9c3788d4f19f135366dc86c7062e0a3413283910ff643ac0c882c1069e1b341f78c051a9a528c33a925d01be563c38d804924f61bc483e86529a9b09a46a688a18da635e228cc51909a220ec04e88a09b731b1c366858c8ff31464a1087f909a2189a6dac51529be09c26d9d4e10c9d237e88488de9b630bdc15c4daf9b3a4194a7085f920fd3676327865100ce037a6cdcf731c1a053c7814d8f8bd6439a3fdc6cb0ff502be05780b71c65301e7ec8ee106ae3e123fdc6cd180e1b1c2c682690ff635e26c6c3ed13d135f63fd8ff49af30e447fa4d7588021bc26b8c025023d35b604a80a504750e4e1c986cd2b6216344f44d65a45a0cc44384d4f862e0a3405584470c4e537c3784d4d8d5645126a2c32f0d560dcc1e48939865e1aac49c4d318ebe100c131842a970f0bf45c34ccb851e329265ecccb0c7632f25c5cb8b1a6129ce20c8a7293d735142b9855913d535164fd8561192d3506432854108322e9269ec4250a2926464c8903f1f9e1a0c81b4d378a923f9a698cdeb1fe211647f24d2794c20d4a692ca1719be082c5414d1f93d6325c1058a5496a304ac5a84d1d89ca313a68ac0a921b1324e10094f301520f62636c0d30a35306e836835298233f9c7c486131ff9301e6368c11180e154460d4c6d98da37342a98c9298db35e46364d0f8d8e340a4f2c5770abe2792464cac519e223245024d09a4ca10d44174d079a0e09a46844d0b807e433a684c03f1a031acc40487e11a01341e01f90cf1639340601f8c5f8c0233b25efd1df17bd315e5588555156d2e0e3f98c5700512db65b6855f1705302662f855f181133d6047809b0659272604b9568937b0ec4524951c8f2f03d43cb49619392157c4de495d92c2157c4ae4cef89161692675c2091479315e0cf888710a92aa63af93a293b713b45544993a7da3dca4c1c99318ae276a2eecaf50bb92016781814322d620140f88ead1c1a05547b9495993062562670c41514c129960a0814301d64f9a51eca3d0426299266ac4371fc9258e4b18fc51b1a2f8a60ad4b518292e5e19f8b9685df0bb41774305a5620c1225fc4bf0f392f3ea5a8bce977f52d45df492f8a7a24ba0afd29f02bd331e06991c4995300949ee4a5f80b638aa423c065108d20ae981882a838b0714654482780c2209a426c2e7109928de981913690434c0c410488da2ce2232510d4210285258e51b89630426297a4acc95914413306273904699733a2c54248c5a2ce23140a04ca78832298232cc2650cb1327e5249204993b39dc3134a8ba10a10b235bc5d503a119661348a8b0d6e1b2c35b86c90cb1325664e80488cb300fc5da8c4d0cb108c602982308d6f1adc6804c3384ba0d44466414b82963c0a564c09b1c9123ae56488ea97ef28145f8950514e129f6357854f0a8215b235bc6b7009229f45da90b718662b262af856b18c529f635b8c95176a012464e86cd007e1ac4409878d159228445fb8e8b1016082453e4c9d8abe15dc4f64c958d6e303c6194c75a7da08f46a24c69866246825e5c12d17951ade35b8c33186b32142aa8cac979716447fa4b45872e2f2a545c39716891ade54594b50236219457e8541189a153c35b4c33a5fe33b2242c48526292a2e5458391168b00fc6ad4a8b976a2d1461990b70af229d420f8083007e349469d8a8b14f930ce916937106fe432c5d2c11301452d165da90b7007e196611e86591a8d279e20a8a6103ca529235bc03f0d6e20243f08601174926466758fca8e13156c5a241699e0e4e0201fc169007d08c61cd822926ed05a60b482690e11065e049899082d309a411881970026252c4f3816902121ffa4f3c197084610440cb842313cd2f2e4068023014505a6029822b0b0e35d40c8925d02d116ae2d58cf096b7068c9214afd8af223b2578c3911aad0b5616a925894eb05048b385250a8129b664f862f194d27a60c782c129ad02f61cb80bd27f1159e2b38633282d24b65e58c5f0ade27a2384c19708462c7460b91468acf29d43178a6c86f7159c1bd8af08acf159c8e4466980262d5c3178b5a86f7159c57e42c1832203840c742a592961a6c99681e4837f134433b403f807e340431c8cec807f06fc13282a5007e06fc0cb80130d5e252c18f837b0d961a5c133825b03ca1e8c1d0866905820094a1193cb053d0b060cb81bf12960b0401f466983ca4eb41c390a3083e1f0c73b833f2735186616d8f0086f706fc0cb82a504ce00fc00986af1296096c0f2838729ee428c356939486f307e440c42a5807e065c20f81bf04ca06fc0cb8709063e1a5c1528c350d961b2401f80130d5e252c12d81e50f460e841bd837924c6) (ReplayFast.packedGroup 6 0x26941fd4c0199de1a646d948b98bf2367483f86788a77089429d83910d8e04b42c88db904d222e46bc453b8a7608941e0922d0226099412e83911b9a0a34710453b808e107c11281130a760994724869b072236e46004e49872236e41a7804719de0f2409f837705223844047809d0a36559a708c25d107137be24686528a77011c2bf853b02260e441128db904ca3844600cdef079230047178b9a9bdf1a647248371111e0a046f74e49a7fa44ac720c62b173538ce0098cce9c230e441128db9069e09a467783c9180204fc717837705220fc445c8e409aeb398c7088f77233e3cb2677cd7502ca0dd245cc0132b29089636594a304ba22e400b8225069e1b1c5c3c6ad21091a262fc864d0ca60bdc6a2459988f20a7a112d4a31172166408780470d120d3c12e8265072210d41128c4d182a421434d875f0c9a498c474865980a20a7a112c25d294622e40878599008e110c3448265072208942938cef0826196471781c707f6324c5c383d905f20eca717d3450b4119667178c93040d089602388b907221b1c12e834f2946043c2cc84350d12099411286591a0508962218e2f213e1d7c6a280a527e60892717c3fb044208b447484930c4d22e634494a3069e097413483911c66047c07380e31c921b1c35688b910e2396485183b10c96169245cce490d1238cc3638269294609941c88b9b0d5a0dbc08f80e3069e0ec445c87fb078638bc0968591004a011c2168507120a3332724ce33023e038c344834f04d209941c88e491cb2424c07180e727be456272ccd3128b6558c72ad4f307f539263638ccf1c66011c1c886c70b22047c07180e7004a1a24a51834f04d219645cd87fb076238bc1e18e49085a141c8f58617278623a2724c6c7025a1644616842d095626464c88ccc9c67528c0238113082a028a38dc71b159d38ae6668639197d38861fd88dd0ff6558c6b6820705751fee3fd83fa9c07509450b4d25a7be333a4ccce7519751c6e5418d2511ae314a344d4a3069e0974023829b062e0c9c146871b021e16644cc8c150156110434486c708fa20e43818fc698ef18e43198cb68c13202440787e10f821b943044c15833638ba4ccd4a30e3616640238c15051a0a6c13482650722231463b86c7025a3fd41fc94c713e233bc9288d291336266431c899499df149c0ce8cef032d31de38d8689808e305471046098d12182429b8c768e370c9c14d94a304d209941c880471c06028c61280e701c638ac719871b07da1ca4269844509b2169c70ecccd1c3a39064f88e3f9bd63d5c0a78ee29c7b16444eb4e338d8e38aca518e030146038c073839104ca09a4612825d13d60a3419383170536011c2c8812d1fea2e6c719879b2332169a719c0e301ce11140558e312a961694a2d803f10820804a638d29133538c628d8c5c9c5f0f1438d4e2ba946380c05180e3072209941348c2504ba27ac18b829b008e38ac23e842d0956141c58583ef07f216e41014e2ba946380c12e839113d6388636385909c3f333470eccc50c5a32fa703c6330c72339a302c6b110121f843e086050a6e31ea701c047004a105408f440d888610349cd4e01807e340a6fdc2b91b6537be6d98bb49bbb00fcaca4dd9892e2e6a6eac88f1a8a0bec32a4d7586e60a341fd491d923a1bc2698d0871a2a0fea5ffcd750855052e756814b1c19247629f891c97cf2f9c0aa8e708ffb17c43fe41bb9f9e3cac7db90131d5a06ec7304af18e5e551a41fc0250855011e36386cd107e011c5788dd5022a043c08d94bb17fe4b7c69884b29bab0e4441f804706fa0d4c14d83351baa0fec0eb94d703164b7a6eac22912fd2ffe5788047177f09a460e483f8d8e20fc3668af18b1a22742ca483f8d8e1b2c0238af107221b3441f841b235a1ce241fc04715e20e445398bff0d9a0244365842b004200942028bbf107e28a25dfc391008e2ffc4628bbf1baa05625dfc04715e20e44539842b080610042028bff0d9a1b2c02486f12b1e2efa6eac04715e20e445398bff0d9a0244462842b0806101436594c7038e16947fa8daf8092350665e863f19992efe80d859f13e129cea5a811b14e52bc60238c1d177e2bc260ec8ed085d2bc65ff856d15e12ffe08a932891c730dc5ff84e91839011e1c8804690cb42046d447fb9c321c6a28cd0131f461fc21fbcda906ae3752112c65505fa0fda023c225113a011c02a808f0d9a219436385950a82044c28c802701451466112889d008e015404983270196023c43286cd0d8e16542a08113027e350404b83fb29e6024436580cf13d64b6c200841d064a01248028ccd0ff6139c2768c44808f1b2ca51822504ba1fe428c829f04ca238c44e886513d617e40238daf14863514198926323d5351693d8652808f17e4012837d065e011c41c836d07f61b3484395468ff3019c20189ea8a330c9c18b828d04ba1b1c1128d45294627ac012840108321fe428c83311ba71ab441c4519844a238c18b8327294609744f5840108320094024927d1716508428c47f98e761fe41a9853f10a5351618b828d04ba238c6a282249b5f0a7c38c953d0d9a32826a2c89d06fa35140898dcd24fa36ba6e6d0fb0782372e9fe83709b8302447fa4db9850a3512471c6cd11c536d6509863b1405238e36588e29afb1ab49914d27812228a2471c2251a4e2274363809104d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18269168ce0841f0cc41a7889c827b527441e8d9c819b08943674031844a1824018805525be25fc049820f019a09a44ca86c500922f7c51a8bab177615b438a89d6819b1824018897f00aa033c1078097044a42ac049808f019a0974134829113d6079420c8541069e099407a86c90d8a17b409e88c52486064c024868d0e6e0e444ae89608e6f15842bb8ab5195e30fc39b8a54918b23142e1420f841e2bd24cac33127f2241c921413d984a04f2107c82d041d0e461c88db492c351dc4cd490d825632ba107c03100aa024c5ef86090bb63902018c6090d8a00c49fc8269165e1824364803127f2044c916825d066218244868a61080210641348225041d1cde273873692bb26544b095a309ce25724cad5111a522652107c853284206bc2ef820e92bb43544b0873712b924364868592930b029426f8718921b00c4416c53f27f100c601882250132023c11c9295121a531c416490d806200741128099011e08e4486853f023d25166838944806300c41a989852a2e2cce0ac89a6806309a40188b2f9ae210aa57ac60914031b142c949d78c7a3a8c5c44985930a1b1430449979a0e340a4c2c0310b250e4631f863d140100c61328985006218241128113132e09a42149183080e100c1c88af50572194c4ccc6c512390e464c28a750721265e20c80a2930b14fc1a9825d0d460cd43af941f173524766838bba8cab1a94204861d0c36195493e829e8c13528c304490da52a429a304c2650c11231694589848ff70cc448646098c121fec48e83530d3a089436088c4923b047c134883e918b402c63847fb8b1e182630482250ff60cc49fc898104ba09a40898a61014a02a40d784190b82083a44ed22f1735200635385948ff718245da4781815227ba304c2650c111c365d8863117551826134825d0c123532343cf0b28b2198ca094661984a0502304c25d03ca27ac2fc866108321b0c30480550536033c34b86631afa1a1a346cd29273a2cbca888b328d0f00942fc86868c131984361825d13d610642fc81e504d2182419886a50d5a4a2ca2c46098cc21b0c12e89eb004a0794112823d0a761822344d3c10c991a1e3af93c1265d198612e89eb0bf200940f282250cc20cc49fc86a50d0e0154049959b040e06ba343c02503ca1a1c24b8c49040e170480d84d909ba09c448e80488d0f009411e81af014a137c34386a70e311a1e012860982821822330cb9b0a77009429d46098b2a275a26fc0a501260cb20d7c1af24850ffe9fb916d07590f0e3da89b28723531c4d342258d9a1b1c1c88e01044a0e446874225844a0e4444e8c17072209a435888090fc2317a1c8c225008e014c1c88689245a099499a80bd27f2009c01285f90d960f0c1e0925521f60ad426f83ff092e4b94209860904660a8c22086868c13495415a83c113ee02ac32684dd040d0ffe1ff8e53031d137e0be816b09be0fea1e1c689245a089405e85f9004a009c134889d008e014c1e186c70c12359435684130cc23172304c225113a182436388d5199d182602383c30d8e1a249168225017a17e4012802700a618246b286ad0886104c343c47d0cc3247c10346098d8e0e4434493f901ea0894134889d199e38ac30245ab86620eac1d682b524ba0ffc0c744939c0e16aa1e1c3910d124fe407a922d044a02f4134933504ca22740238053028e0f6c2a7817d0b1605ac30495b1078a0f0c38c8025004e1834221945f08260a7c0418493015a566c06b820709c206bc6678e2b0d621a1c404880f0f821b944cc868d05be35d47da84c90cc22eb43c088f10e191a1e3588809101e1f043728bad0d0e3222304c047044a162c44e868904d20e442a7922d017a4cd4193828d0602011c1f785f9004a009c19883ad0c121ab46b29117035e029caa3460986620eb491684430c4e195c47481a9199e4fe407a8e2b0c121ac2344c265044a528c5a284030d11089636682248a77125ca0f437d98a6322c8578a82862f46a43288b94844b1b2c1c8822506a60cd41be94a30e2e1a8c9fc8317192614ec3fd84030b3d1fee9f983f103a114ee18b8391044a4fe41be8d15008e09941a994a30e2e097484f853b2302324c35086a3074a1fec20485a70caa2e523fdc391044a0d4c18b93f906fa3454023826529461c5c12e909f0a764604a9e86c7066a1a8c1348d9d0ff616642a0812d1bba3fd23fdc391008e08941be93f906a60994a518717066a097418b909f1a2a14ec8c08d9d074a200464988c50d8e1a8c14d8bc10b2238f423e94cd0b4d14ee68a86a10d3a110c8ed93150cde100c6a24317872208941be88c5008e0d4c363833504ca528c38b93f904d20c5c5e785910a7616443fd83fb045a2ed43448497091a01fc01e47fb851a265a29dc6a10d3a110c29d91db0e764c54268829108f90c5e1c8822506fa011c1a9826529461c5c35093f904ba0c5c15c87fb18022ed24cbc29b02b210540968d29132e3fd2600c3171b651fee350869d088614ec39d9315051a34c218bc317194114ee31484031ba908963658225072214ec0878c01078245c460a87fb051a4f8a600c53b021e0894363826504ba0e446dc8cef1296004c0518c01213e333c59f8d0298030e446dc810f0d8e0d3c132825d1af230046814d79814a0a049f14c0185723002677c53b07221b1c08d8bca967f2cfc8ce8206934b) (ReplayFast.packedGroup 6 0xf4e34e88b484eb110c22041af806206bc13a84850d1e12cc0308a9b07a62ed2242c031035e09d40668bb504d2089453983d3153610ac80692b511c50f4e013840704ca0dba163ca9b0bf2543c6f74275835e09d43618031035e019c54d848d123909d60188067153612342458217019a1a9c24241af858e1b0c1638269006206bc92586a30d3a4d44471842e835f0b1c13481af00621c545e7842d22b2009c0108405080e099445c8265044a1a9c31484f305f6223c45a834f235209d40b7955f272601fc2cf83d29173085caa380a91bf51c561348225035e00c42178c1d0852505408d88f5080e09941a9931b0d3a1c540eb807f116a09d2444c095012e19e238ad3932852458c2cf4689842e037c323809b11710b1e01882c724961a8413281af066603343448bb488f7252c54d42c780620b1c47681af0e2a09a409688890e6e11ea444c4530c1a09ce6b182731abd0bc6178832c8e2b00c41638bbe8b5709a4217447b975639d45dd440d911219e44f78718858f00c42ca8bcf0b210afe1488b8a835f00c403384031535046632482be806300c408c922d017a10040d74235a81617020d7c47b081a04649168031017a00941988225058e16ac0d781450a4e167c38a823511d609c4362899691d723e440183aa846b013411a818e8e2b0b1c23d8119245a00c405e8225004a0cc42d581af0a4e176c2cf45ab844a00c408c8331245a02f423d82c7081a1b24013826921660994052940b220e28c44c08271082612cc36286570bca36bc1128ff511d634145fe8cf3159e30ec29bc30926a50b1e23d840d023248b401880bd004e09a485982650662089429b80a5014e502c51882c7130209c42d5805305221c5436190750cf11c562fc8025066248b460289850d361c546678e2b1fe9261660286291832333c66286371ad114de0128331035e149c2cf85c1015213741388980858f04649fc803102fe153c23d840d01ea48b405e8027216609941988225014a502c51889810bf2194c15089850826163435387190602319c29b87c50eb60b1c55d4985823248b401880bd0662421236ccc8925fe31ea23dc40d023248b401880bd004a099419882251a9e122c4c080a5035d103608c922d006202f4198847b13361b14206803108f61b1408c922d017a0cc45c38031023211ec4cd858700a648b405e8265066208942fa908508fa100c4c286270db20a7a23dc47b0d8600c408c922d017a0cc44cd89d7081b102c20649d788f600c408c922d017a099419882250806421435683310cd6516431383f31685266e08c803104d242cc217466b8cc619ac4c0447b844a00c408c826904ca42cc066847b085d26563038cf2930b0a0c30f864d130125e6633921b199d16ae2d581f313d125de6fa900f08b2401a471c58b26a90466132811888831024220954691472eac5dd8b89114618f475147899a9e17cc12e836e823309a45d5878902321b14471496198fa321a471cbbb0e6e4152451cbbb0ad62e223c4c8a30f1241d44cb4789806209745cd8789234e2d12451c031023216242c380490a9e1feea888bba823304645da44858bea423c242447b80a62f142c586c3130a19d4878891301a6559a08cc7fb0062228c08c86c308f5228e3fd8031044a014c5e2858b0d821b0c34c89850cea097445b8dfa823309a408c842e8ff71fec4cb4789804a00843c447fb806209744a58b450ff62e6a450c88f0c4d1fee0128789892e21bca0f447b84ba353c1b785f9253220321b7c6531b621932107cc4311c50466018811906a61a8c107934f1775083e018811906a60cd43518d0717364a7c29d80a280630894107803106de0cc49fc8907132a0eb4a0586c908f518164bc92ff12ed11ee9fc811f214211ec28dc6c5199d11ee9fc811f214207cc1da826504d21b14112847b0bda13842498971135224b43c4874288f74fe423d811e8927333497f8cbe88f709a42a793f901ea18148508e2a86df00c436280310d9209a41078bab1776104497f8bb88687124caca40718c722ee2018c20f044a09941a1803111460cc49fc8995120e502c84983ad0d8609a413293f9014e01c404980a5044a137c33c836f059a146c11e93ed142a298c6a3436f80e208944cd40718d4e17cc1b7403184ca083c01887fb00e100c64b08343006209a4132825d044a083c038833127f22654aaa890728160eb436193f91ae2029c228811f044a460423d90a113ae08f49f68a2711423de2513ccab0aba335a4ebce1f1fe911ee0539181044a261426f93f91ae2114423d899b059a08f49f689d71ef2298c6288acd150242bc64449d794f22b1c62590af1901266e11e93ed1c3e351a4b0c34300620994112823d041e1a9c83a896113360d3c4838a2693370d4c19a814120820a44239873a92c317cc8d3836f06a60cd438b8141088641044aec2910e75231652690551355228e4d3807184ca0894134866100e10d0e1078225025a0d0a416c20b04122faa346c62d142515be5dd8b890ade28d45dd87372ab62e2218bce13146901c611e93ed171e01c4594420f8062097410789e7245a00c412e820f13ce4a7c04e809b00ce01943648316841f0974018868d041e0d4c30480310d1a097410783531146338239bcbab18462eea38ac0df0cc64e6a346c82d0062089429f835308f20cd40a0823d214d)) (q (ReplayFast.packedGroup 6 0x1b3c281847d0886028c60689910d13185c0788645a4860ec40498c2d2b0514c62bc86ce89f72e245c7934d177512fe2988c6688f71d0c31c892c87ef24b45eb437d942e2a0c5678bfd04120df2016c12d18e9003e0078021073200b41128397123a0124977825d069a0fdc5c38b8287ef1b4c344400f80420e640078996872714fc597400f80420a74132800e819b48f48b7864c801f08940108399005a247402486d3019a0e5c12e8299051e003c3448021069a097401680cd073248b41c994151ba50e4e91684fb09561794aa38c330d3231a2007ccf9069a012436986f10d120e4cabb86e123da024c85585db248625dc9fb800e872733e402486d30de2239c1a686ad210a518c2f4852d0a9e171491681e511be1a94259864b0c8a1fec50b951127a906be054828a805b008414e826500420e640168d07177600b43a4891d035d00b60108399005a1d24476854f072611ec0244393844a00841cb8399005a1d24476854f019a23d448e92ef066212fc46f825d05320a3c5c188eb0c4e1064201866f0cda4c6c2ea819b03ae0e4c2e1923900920fdca888945148a003a3a4c91d019a00b401080490f120e5c1cc87488f1344d42f581d68a6f00841cc8996872303548e79333065900b6132853700420e640168391123a2eec0d7c021044a0cc40d7825d051e1e248f887f68f1302a41ff91ee872300841c88399005a2eea1c8c391019a14dc010922d0bca30ca1c8c26500420e640168049177600841cb80cd0a6e0cc491688df005a0e641128789035e0a64147853911d6189c3368391075630b42f485db064a0fde1fb8cbd001d0fde65e8976872342ac9b788f910661b840fc862b072232f43fd439187220fda3c4c53f0a7a23ac378453780420e640168bbb019a0084112833104ca0a3c3c48537085e44cc27d87f79af62d0a29bc789004222e4132822507320e5c01680cd0b2615b446f842f085609c42f586571b2214da3c4c02107320e5c02487498b262ffa1fbc96b142626e4460897a805b012401687890d6620243f08601175506be1478864805b033448e81af1a0e0084024922d066230cc12e81e511d61794010828f0c4e48b4619854f053209941cb88df066208941cc88a3075655d42f485db064a251452d800f8ff640ac4ce800f03da1fdc1fb805f1d4a00b4a2e874905ca0b747bd49459a8225da451c6b510121f849b788f903f218ac45141af80420e640248397035e033448e8021073201241cb8c690d3644cc2c98a7d11be1bc42f58d91072235a248ec351004123ae83e861723d522e60108397165d228e9688cbe88ab115402448658a821a6c9bd47fb97ce21946ca47898c7e18f45d340cd80420e64066470d834e03ca335c66b17751ac638686899776269c5d586010aee4142335c6b110121f845d89581175519860d385a08adf15bc4d343338bf60cca32ad405065906be51a8b89035e228a2fac5f31f7635122d5d01b136d11ee3fd8baa866b244c723433381be1a240328d9c835f03ec4d34115828a061a018c86f0b4100860d786c900420cc4018922d153606bc3628115170d04ce7fa8f5702a23b8a087c6c51a0500865da81af0d8a00c41998353022a008454d949d0d3e04cc5cd4021821e1ab4010809f17350cce01881150d42527454d8335066606bc5cd834f840e125c2da9546822b06bc01882250d8a04549168331113e2a6c132924b069e2604141847b0c4e110c2b6880a88f702a497d913a869f06bc3628031022a48b454d834f08f514de5098a0312f626e429b804888f710346674393a1564dbc03f8e92869f0454916803106622a6c925889f082210341348492822b00c423d8115133206ba08ac5f5006204541a9811b04ca09a49258661035e1b14112834f0816110c32a856d0b2619aa1a7c5f5006204541a9810f04ca09741a782910c4e19bc15c8392869f17d4018811506a6043c12e82650b560a7c93e8392822b06bc3628031069e099408a822b03ae074492e81871c521e2448e434f835e1b14018834f1536469c4a2434f88020d3a335c29b12fe19aa1a7c34f035e1b14018891d0e760a448ed82fb00420cd40a0866d0baa429a368c411177519ae1e8939d134e3fd45dd8bab171e18e45ee8b308b57223c1c9432b8d861ab20d7c031035e48b454d8265189a0cac2fc848588061932206c1a30a4e125c2d243ff81523e92195c32b0d86195c01881af245a0cc41328c4d27f2492c1ff826904ba227c11284852aaa222420685ab206a0eb450381cb038e1344962952f0b72333433585b91c3e171c55d8cbf0da22fb2335cc0716ba2d245a08b5926b22d4a242c225065600c40d7922d15360cc41328c4d0bf24fe407a825d113e19b433786a720ea359488b854f23520a8463385310f8a1d6c5f08ccd20862aea195c1af066209940188c4d245a033424293f9044a19ac333832b107a502c182924b01ea227c0968978865701441958718890b00c40d7833104ca492c44f8225090a1b0c45c888900aa103245cc58f20e916ae8c082fd1f4912160d783310062492c1328c4d04ba48b454d82250d9e19acaaa8485091a1a3c34884b300ea2c12242c1af0062227c2d541af806208940d78484916b4e4c8b147158c22183c7c541af976a06bc2fc8dd90c9906be0188225035e121654d8441a96240320d7c401035d) (q (ReplayFast.packedGroup 6 0xa148f2472b8b56167a304c25d0c111c6e0098bca8dc3372c1d646d98c921a5a368c605040e125c62486650b811ac641e864e8d1724fc1d64689879a4b92335c2810caf3c84a2085a08c8b00a424b88488c0b367403280df11f600a22d9c55f191d165e6b0804908ba34422b7c3a7167d14de08988388927395c6044441a45a103454d43b78aaa323a1cbc2fd05ea193a1a6c5fd28e10c1626e9546858f003c00981a51ab508e61128441058d07065ab863316a906961bf800e811b48b4653400f84d2003a034c2130412299a007c00f0d9200841cc899704ca00841cc822500d2003c1cb81a503822a445d189a7177615d45b58213165222cc45783b70d6a3bfc40883010fb617442eb84bb09c2023434b873d0cc616cc39b812b111a34ea0e0c021073207040348bba838306940108399072e07042a788ed02590706010822500d20e5c5b58ba30d6a204c3c683e10426269a0d2c02107320894034800f072e06945dd81c108a619f44d38a3517462dac45988af01b907063438bbb00922e6c5d5863d0cd6153c805928b169d0696034802107320e5c0d281c1083e15ba0e0c1a500d200841cc8049072e1ac20d2c00f00d23c2c34385050e5a49ea034c26504d214dc0348239044a00841cb8331245a003c1cc83050d92069408d88ed261a09745c1854f033e20c420a8ccf0d6a20243f081c122224b4461741c18d6a20443ed8049188e334c50293b317e1069600786c900420e5c1cc812d00d200841cc8225060a333c1128069060a1ad440487c10a5e319a034c239044a06940e0826900d1070619891270152006a034c225001e06943338331193e191c03482250662327c15b8239245a00841cc834c83275444024406980d2020c00780210d9208941cb823d07321c6c007859700421b24112845304720e5c33e81932222250466b8a79127a283406e8bf4832724740348083001e0084364829d044a0cc41cb849307321644302406980420e64112800f0b2e1b240d283310cce327c32482b704720e5c28284b32b06104c03480932156490c41581930382231470141c1999e1ad440487e10c0e1ccc4b181c114b1165e00786c9044a0cc4010839709260e6411e900b0b2e22e414e8d91142e402c11e85971b222814024863d1325069613480210732265c0d28239044a00841cb8331092648b400783990d920d4412e82990c8a1a5c270865703ca53da32bcccf118a1ad440887db0cae4444662465792c6175c6694605847a258c4d58e391b221caa0d2c26900420e644cb800f044a00841cb8331092648b41a8825d05321a5c322860503ca417c3268651265e17e406f82b5118e06944d84645a45a303405180df11f518162178271085514c691e91950649144696a82bb2a3913ee4dc882d147d08e611c85368577029415d8a488473008400794590cc63c2c15a8239066248b414c828f0d2e189c282894d0886547ca0590a1014508e6010800f0cc651641479284801f09a40108399132e00841cc8239177608e40078bb122222eaa11cc22504ca08e41828021073213ec66743058662068c614830489f7003c65f905518ee330c3178cba847308940108397001e0e6448e84fb199e0d0c35988130f1a415411c44fb844a00841cb8331092648b41cc8c0d0d5a027a249d3f7248607f41d6434d83ca4e6a11cca7111922fc2007c0210732003c4cb41e79ae632720a5c2390bd9006e8fe8c9e801f099448e801b25de003c0108397044a079c1a6814b15fa223420a8492829700840f383990296153c5dd86b510121f0429786d88927028c4ea8b9a829709740f3814b22b21d7c2fa414b84ba008448e801b053a079c2f98399072e0dbc24784af03aa4fdc5dd89a717561b440a586391999079e00d800f044a48b412e81e715fa26d20f3c22500420e64007891d003648b412e84fb2aa2079c2a78493199d079e48e801b044a00841cc800f245a097427d9551072e0cc446f829d18ba48e4288866f193e14c41d6819b03ce208c09694388a63243c1eb4511844a0084007891d003648b412e84fb053a31741cb88df051e189c3028443088a38c485587f289f7104c5c1401b84ca003c0108399044a006c298891d00362274007801b044a00841cc922d04ba279c36742738be6193c44786248037006c010839909f500b606a8654803709cc2a7822500420e641cb922d04ba006c01691590a22176c103451189260df2139c22500420e641cb891d053a0cc491688df003600b4147800f18ba138428886050cae23a452482a104e625c44d483f70612410c91d868a84e748b4112802107320e5c48e829d11be006c016800f18ba1444147860511d2020c3068453185a17ac6c894b9034a028c22182728c0b48b42f986270c4a110c05190b9034a193c15a81e6805b1644016401b80420e5c198891d11be0a741cc82250036153c2c885e50bd21a243228379075630b4259806905421814645852f0f8a1f944ca46058d6a20243ab87c10c0a1fec370852f19111b8631c8ce320862b12344c01b00420a3c007846d0c4d18161658604803700841cb85f30662247491688df051e0a6414e800f07320894370812d12e226a4281847d0886111405186890c4a47ac32790b9095e0a8415a81a50156035c102801b07ed1b8601083970662247491688df05320a7400782250732) (ReplayFast.packedGroup 6 0x156c6584833a0aa18e44198adf0d920372419d0550c7220ca44ed17f023921e682a863914821b2c540482f8be620ba3e2c01320a9037631e862f1a0e012444e81630cfa003c586887d145621e458d820d01ba198c4c68b0300a616043c5855b1a1a35ac9088eff01721f120b1c00f02c62bea44ec00f15c122360078afa911715c473a486d809215c4947485da28e2c420e0c013038121262ad8ca29067003c3658b209063003c58a48238c722c823fec0131ab51d0e82a87428ff71504a0a811c86af52443fe400d86ae00323fcc5f91bdd1fbe20c88c68fc31fa43034177a5de05da373c08f0dcd16ee0079172874f0e9c2dd47c585d229aa3dac0991615152e1ed87b4840f4ac410342cd8a960b323dbc0a92b511ea604b885c8b8f16a42e3400d85ca00323cbc8cb245d1de60f7862a8eaf53bcad284988e930ac49018a4911d236ca36ec2df0db91cae5b68555273d1b8694f8521105d1b463af86e68d1716d424a83248d130e2c6ad460981521de22cbc337078249541f986e08aeb07fc315456f8782495415b882a8a6f08849374531882e1fca288c6fd0e4e0794014853f0f51129615b87cc893f067c98d447f95da330457444418d9a00060d1840d0df20004a8988548733179c7ab437f95d2139c57643738f2e48ba1a6c4ed183e139c622433189ba4882197c25728764ffc1fd412f891e4c4ca77954709ba029c09742c78fde46e215dcb8f16ee10dc5d84269891e1104989426591d2181212ec0932675069684281a48473107c94c81e48043008455f422586121eda0e6c79b29b219420e5c47f0949069612791d281cf0684a7840bd8a2a3fb2051c6a110d9023634f864c804300842ba855b12e500864ba85631565003e010808d245a0cc4007837f0d560a148da90cb01c23842046c021044a0694007832f0d560a148da837303fa2b241ea82fd011a127c51d408d865e46d4355837303fa24e2010c08d073207349168331001e1aa401090851535008604681cd001e1aa41cc825d066209949fc922d0042424c07188388043072c04681cd001e1aa41cc93f9245a008483980bc8043072c112808d001e1b0c0e680a30d520e649fc833104d2008441194c91836241c11e829101ce4f7c70e41cb801e02341cc81cd03964fe20e6c08d073200841a682650d8a08e45da41cb811a1aa41cc853f0d81047e2bf8fb281471b14046c831001e0dfc8658265066248b401081cd0d92023454d8c4d04e21234332868f0966072c03a868a811b003c1bf883104ca073401086c904ba432c198922d011a144484982bb10de038c051848b0e5502360078831039a0084364825d245a023405e82710cca1fec344886f0b82487a046c00f06fe0084418825d21960234163811e839b20c4007837f21960cc49168021058e089429893371116369c54d8d0301be09c424684130d9e551c26e84d10b264b140e685ec8a630b1c6818831001e0b1c132825d06fe432c9168021011a047c05e8d4f0bf209c4220d54711121344ac1411f823e241c0738d2487a70ac44de42eb886e2712087d4191875042e09d94c105d5027e2ca8dc08043069404f810b0662227c13483d3021e00821e9c2c702160cc4132809f04ba0f4ca9f8cce87a7069404f810b058e1104667410b82162ed21becc552acd0d4e17e8656869f023c02a411b97160122085c1a5058e042c010832f04d2043c5dd410b813e069408d8bcf11ea09a412e826506a61fe43f083d2813f042c1a681a50662027c0108269058e340c087c6a91515042e0d2834d1092099413480210d124fe404182c7044a42cc40a810b047a043c36186090f8a4a2c2ca94c7064a044eacd8054821f08941a681a5245a0cc4010825d27f21b3c35485368217027c163810e813f0d3442481a500421a2412e93f9245a027c36481130216181433285c1040d044e04f86c3044a044c163826506f9027e0d28021069a48b412e884910de0cc41a785310d5249a404f85f9035620ac1e68e2e8a630d3c0898269058e32cc6798c8b19fa34149ac8cde869f044c0d2834d245a0974424826527f20b1c11286c506fa02f408585f9069d044e0d2834d245a0974424886f27f2044c4f585310d921b42298c849034a0d34916825d10de27ac24b85a521664fe4089820722560cc4a0582c704ca20cc1128021010615bc46e86e105220a34298823d0f8a566c80d87490eae01a471f880314c514c61a68849034a09749fc922d106609a44f385310da614fc2cb8ff48eaf29fc6278757159521261a681a504ba0cc413293f90a2209a43fd88330d861b146338ccd191e32fc6629359196920ce916811303ca037c934800e8ff70b1c667466b85220dc21a6c1a517360d344188021065e08943548fb311c615fc60d94c921960ddc1ba80e70cd50e5e34c869b072e195a29dc5a103fe38ba1a6c1a5004220c4354826917360cbc29d883304ba1b1417f886f069a21c229dc1a5004220c43548b9b065e212429d87fb0d8a042c17f809e8a77148494f853b174921260d28833a1960082418c2c7177520b66308c7f086e302a411c021065e306c1bb47fb9f661b142c747f79bf602a457847e584fa0a046fd47e18bf210a23e2c23d137225ec4e6896b11b627ea3a4c23d0e911d5e5d488d68e932a7451f8bc709f6235a39ec64f0ca217e424c47338d56)))) (q (q (ReplayFast.packedGroup 6 0x45cab09257082a1a7c292803c84370a1435583fb2aba4e44a6141d9a1120c320d9c3d529fd064e011833904fa46420c0c1e50f4501d60d08109263500ae06e807500f20b0c0c9867d0a9a341c0da86af001e0c7c961959705560f440c0850509fa1434024863d0d6620240d983a100aa37ac7e08e4f1fb60b7401541b382ee03d495c8ada805700ac3b1418180ea064c06e8d07063e4b0c36c93a280eb064c03a8505117101d60c986c900ea415431e841f009102ee00a86fd094a327a03ac6af00ea04b42a686af0bfe341c82a81930c5e060410280dd017617cc33193130d2e0c04a1e418180ea1abc09690550c7a01242a686af0bfe341c82a81930c7a18bc0078075074219f425080dd036a16447f68f530d6a02fc409878d017617cc785866328b24d9434b8ff726261224180865d097a16e42788ff30f761ee42e587cf0dbe196c0ec821b05d20f7a05dccc508721cda03ac1930a9a341c06e80bb036618f4024805300ea153c23e81931296153c007854d01ba0dec3e48180836701d400788e280eb064c2a68d0701ba01d405dc21f044e252c396883d0fc609c4244822280eb01d45578d07032601d40d981470cfa17fc7fa829d17fe02ea0d9c0750d5e163203ac1930a9a03740298075216a1ad440487c1129606062098d070302198ca2c84450d2e12bc42581d703a6066c07a827329ea37445c441818e5a559c4e4879b014e088a05dc4a11c1a40dc05d804b0dea1ef427b84f1261e12dc2dc848f206501d62a681931a0e037403a894b0c5e06042f9866328b24c4c34b84890b72212c0d9819b08da22820d9c1d102d604249d288cb07a106062ff8181091e33120c0c00f0b8501d60c98d070e5a03740298453028e12840d981810606075c06e807525de15346838193082612bc111819d03362e6a111c83d07ae21e412c41b38cfa37ac7f880bb00961bd43de84f1097a12e425b8ffd1fca3fac331879a8327064c2a788df01ba06cc2f580dd036601e40c988df0942341c11282230a06012431e856b0aee239c4d042239ce6003c9d184890caa088c189422591be341c06e81b300f2064c25081470456494c08485d50a06012431e88e70e5506ce0d98225192a064a112c41f0366064c2ff847b032606cc2ff87428367237c06e81b3044a045c3c4422591be06cc28180490c7a13840c9854d177a124c1128aa0836722e406e854d1a0e237c0c9854f04564a5c9d085b5001e17fc20980530366037c014824b0b86193c25788f903a6208469741b38212236c0c481b303a108be8ba8fda8327237c06e822f091a064c2f5c4190cbe17ac9d1806704b61c9a32fc4191e1a494c0888860832703741178079001e237c6838e730326195411185eb258a0c4a32ac079284d175612d8aa8891b03741178079001e237c2ff848d0afa15e42f48654891b03741178079001e237c68385ff1ce6175492981d301c6048403c85870bca12322eac2230bce4e8c24483138baa0c4c15592c2891b12cc246842a845f08bc45c4655aa8a075a117c00f1a0e17fc117848f0b8709b41259178845f107c46f850308a61534357800f03260e842e28d0701ba39cc42e860d0be623d47f685c3044608bc47486551fee197c7de45c39fea18e446f85031a0e104c2f69465125a1bf4a0585c291eb1534683885d0be6237c73986af001e064c1d080dd11ea088c11788e90caa47ac32784890baa0ad448e492da28e2b6247ac85d0a9a341c06e86af001e064c1d085ff001e11e4a13800f11e924762f988e9015622841418473053d243e259864d0ca601d4401485d801e217473a4907833e0ec247dc24b04d91ebe31e90548327064c46f80dd001e341c281841f0f5e39cc2da8e750c721ad4404876b068a2c1a2dac48f0b6a16dc25980750156569c34f80df03424f7a182c3050c9923d62f9853311db09b413f829e91d705fc0c1925291cf0b0cacb829905362372471c6b310121dac1bdc34506f5237e2a686d488731d5c34f843891bb37ac1638e4e8a9b003c1ac43eb95d6081a1acc6cd0d96415431e863901ba01241ac8af3126631ba1acd05511ba2c3c06e86390c7a01245b086b5100e1dd401f8359118a2ee21acc31b12960ed41f5835904de0a7c12d854c91bb1b2c82a863911c6415446e863901ba2e7463788de90bb17fc42e48dd8d9a1b2c46e90550c72238e57988dfa0aa18e455c48dd8d9a1b2c82a863d0c72012420f8c6f01ba415431c86b510121f0431e8049083e08c407a92a715ee529c57f48db833e04240e848a19142193a465c2710c9e0adc0144757891e4c8221cc48f262620dc62d8438807b1d5c01e82d30ca6193c26b840e9193278439448c789ce0122462d1ff0486096c19f875e90f321e43f948c1875a0cfc9a344f5a53e13d230ad0070c2a3e32451c2b1114619ba45ccaaf20a9228e3fc88a2915f01c482a48a3867e218244fc2b1193d13d6290841f09e921e615b88209067148427a48238562208c3fc86fc836326c40d84483891e53bc121869f0905208e15891ff2b4a4984394466f85621efc3378c9e81bb003c891883307b6415443c80dd104521e682a86390d922c82419d05510f220cc44f863d0c5e18e401f88a317f61abc8a38bf51e16092c0248bed298a2f848f4815f1375228e31c86c917f5227e41990550c721b34365914719ba) (q (ReplayFast.packedGroup 6 0x2c400986cd013d02c602586cd0d8e0e142ca8091084a1b2c044c20f0179011602586c7070a01141338089016202de00986cd179502c636686c7070a1b2c3f340898096108c022c04b0d8e0e1402285930ada3a640448385006902263638285050209f44c580b503b6340ca4685f104ce37ea022c6cd0d8e0e142ca8091245e0112025c6cd0005011601a8cce80070e143638003131100d60098ff4800700d4001838500964dc4142870704e20112025c03500060e14022804b06360a5404483ef06e102269fe8165211a074c20f8e2880970e1401a8003008a02c464680b101120e1401a80030d8e01144d280f5009617540098dff0d6502c60448385006a000c02289a50792373492381d881130a440014045808a09f400c8694808b079434a4003870a000c35594b303260582001c6c7070a26241c280db1b9a000c01a804507de0e14193831b06e24ff40b280e1023a37cc0e94045864e0c6c1c28045016e0fb411080b0808b0c6c1c2808907920fb4022885d060645fc0d6408986361b1c1c283710a1a05640f8808882b345fc09f40db851a000a05bcdf303ad02261c28b9900263d5c6f58e9d02aa27c2001c38500060a7a025c3c10a762ed200cc69b0ae9000e00c83c1006a1b1c229838507b60d5439880b7025a16446f38edf009604940da83f100063d4a025cde71f7a02e476f80db02b202240f5804b1fe61bcca7984cf09ba1d9c4828310816f09f401a821d016e14fc51940b7870a02dc10e8019006a0f04398836d04fa0f2436383db18d6491c181826d10c24e5485181cd05a6333c0098f571bd63c7c71f919f1c9d073616b81cd0a7e522210ec019016e0f0439886c7070a41043fe8a1683b30c0c5cd40b787e200661c2829f070a0fec01a86c708a60a040ec80b7025a16447eb8fbd1bce3b7c05c82dd03d2036c092822d038e3c7429b80ab0032016c25a94611c99036e76f8de706aa056474c821d01b6439205bc38507f6091c29b81ef0bd602da123c035070a0a0413e83fb048e09dc11681110156105483f4277a10e363c29f9566848f086c1c283fb03b253fc36586c70a821054236841f10c21c1c079806f048e27542dc8e1f03d9091eab1834303db3f6c7e08deb1fca3fe47278ee31d3a0b7426281ed263d086e13e826c83b727c458480fd18cd07661c293fd07f607c409f80ed1c5e02de87d8b9a806b1b3401a40b3a72204fa058c371008b309409f40358d8e0e142ca8091006a01141e483c10d9628a430686ab050a064c05880b325be1cdc8da833b03ae124c09040b3870a3d4c0ec8f831bce02cc05b831b27fe20a47d684b505c107660ee81db1dbe4ff478e40b386aa1e249e940b1870a3e0c1ed835507da3ef416d82770e8a1d944bf8f831f7a0b6c6f380b9061a0b0c1364045870a086c1de40358d8e02442ca838507b60d5402292df1c9a00d41e383c9078251a47a980b101661834355828503263e0c12382c306363ef416d81d8848f0e141ed835505723eb412387450eca0b6414d8fbc8167165404883bc806b0e14048859525be393410d8a290cfa0ca47de83fb016641c41dc80351dbd011636380910b2a0e1402283bd8d9628a21dccfbd07b60d547eb83fb05ba35b484395630622113c7f987610ece3f840f6877b251213141de8fe925223fdc7d686490cf501161c286ab050a24940c9821b008a3eb4711909e808b086c1e48385050a3e0c6f383db06aa43743a290ed0eca1bac1dc8f53008a3a64246811c8773450411d80c51f7a0b64726421b870a0a147c186ab0326249430683db06aa3f5caae821b28a64ff418d93ff0e8e3c741dc8fac90bb41044f847a1a432447416b4789a7fa1e22001d11900061e820d9cf6f0365212e0f795408e5b13c43964833883a253a205d1950f361134205859e810325ec4e6812513160204a56896a8fef1f9449d8dfa8fcf340c2b7c5f1082e108412f87ff0ade1f9c355828526ad15be2b78cce8fcf1f943fb8dfb10de02941e385b506e11f3e12f89ca8c8f262c0928d1282334164323811926011f2612f841d10be07948a989688f7b1aac14280fe8f7717c498947b98d5217bc142879926ae27ca3d1c6a9032609b23c4c81503a11d8e538876316291de63548539083a24623b1c10318f50f4e2fc890107a509c635582708e87125c18283ea8e6f20540eb472d8d520a141b8939729ca18940b7813e8e574c7457346df801e123409046d9a6ae00a234ac4790a81197e0e482d68bd7558c3bc45d5999e52345dd453b87920c0c0d080df078e14ea2e5c305064914ee365800f0a75170e9cb93188b6b4ff4717453b91f636ca281c2850a064ff429d85778d5215d634f86a328e5159628193fd001e22442468165268d14369fe85750605140e14291bb236a0dc439183532b0913de2908339243e4f7c35093fd06ea20cc86444f18d5241d414285f30c4a50fc26d91f0896f106439344938d56064c1428865091a464444c8028891b0cec070827289132c7c3168b1888f70cdc8ff44138092159431d87e686f72224178420f841e336c68e8c368673487c98994e727be566c0fd8802821f043c67e43138b0641d2181c5211c5d0c062c18fb28557487c247830484e70a148da4271a36a03848c84227865a419ca3f42258d2a12ca111c2ad28a9059e43088991071045e0b38370807b) (ReplayFast.packedGroup 6 0x21c2126c24d2a990b26067824501b609dc265872f0a2617c4211840300ce0b2412f875f10de0fac606870f17122e3c51a8ba30aa20b666c08ada8593100c2f88067272a0b24014886702460484125859d274a1ac203ec07f00fa09841f540db819e144c12284cb0e5e09dc34d80db08d61c4419540db84922e143af8f0b0cc20af2067c24509961cbc13b85f100ce48d440b85170a4218ac067829501b609243af86ed01c603a416c828f170a061c40042d98ef20d8c0c3859481b709142f884cb0e5e48d429082770c560a5428b80d5019e036c35480b52a060a9e31585210b2a1bb4131879681b7091420184cb0be21cbc91a852104ee18ac14a84490e22145c06a80cf01b60a9c35642d39f26151476542a784be1c6435e86ec852b1a9412780ef0ebd09de13b86c9203509de265872f0b361a3c05284030be2193c37c827184ce49ea134c1471472152c1058be4848f28f41058ceb17d1054e82a894b007e18f42f98f0b0cc6054c8f2862304a201242368a3282a7415401f86631e16054c088824704961812123d055007e198c009815300560444a2c8f0b20c6189c128875e82a7415401f86c90d36252c009854d28b23c2c31e85410806129433194591e16012423681530c4d08b60308067096508865c58c1882a7094444786e3063e11d434b40e7845a024c210821c81270874364822d0496019436d80932472144c28080e70a62067c33981d2823305440a98dc481cf024c91c822d00ca092c11086db08464f94365905f07d6039c03a8cc7284d024e116824b00ca024c298927d02321a5a049c221045a019412586db05ea496c12386db0be21b2c98d8691272a09a404981f326f909a640c883d29da0db432c42478d2e1b2c16a931b03a604240f99540845b1b0c05a821c844331349fd421d8496086e007826c825f04bc13441dba44a1a84a7741d9891e1d5c41b8c5b0d3e177c48741cda3261edc93d40afab120ac43fc88210dfa0bf444f4043807e1aca008c58326a21a6c36040078bfe3d649108011000e3d3a008d221080638d412585f11296004438380ae8023488426984031c6a3d642f885ff1eae010c224922108063d5c4a58e35049600a47ac842308d611bc2368f511b6e3d4c83a82c10cfe004434b83f68087411406685bd1e5e114c7a882e70c2219fc25e865b0c821f743fa4011a442010c0088f4f09a60a348bb922108063d5c4a58e35049600a47ac85f1250a2744211846b08da3d447a982c10cfe0fdc364812c815f134c83e879b08421aac438872e802348847ac85ff000f131c7ab80071b6e0a44797829b1e7e465c3fa94cf08a6115c7a880cf099612ac04386c90a2d001e307845f000e1904340867f1e7e3d4414694cb1e5e02bc42640078c1e131c3f587d30f261bd421e800700223cbc148828d1b6e0e7479f41b5a72622246e78678829b364473281b5029a055c6cb41b59cca360c6c241ad9dce31920d2c5c913c5059e2b08b8e82cb075c42581d482c34be41d6410ba726391a06dc095236d02f6055915503e653fa034c4c9098e3f8a01ac03500d102260f885b480d3022402580db00d21aac83a8193199e02f42468271066e0584a9240bda0ea0244667922f1d3215944c5406981b60224025810b02ca024405e8069199e0064a7d952506aa14341b8865725ea029418c805504824f4a0b2c0db1f65058628686d121920dc2085cfb30122333c0b2840b1fc1036e044804b0b2a1aa436180db09e21cb4281810b04e21a8439d9585194a111c97d410b8d52064c2bb804b0f46059c012833b282a46d408593fd02c20a7c58292df20c2025c70241618dee447206dc0db0112012c0b092df0b2a15dc354829b00aa024c2e187a1066e565c0d241618f46165206dc04b011216542c780db2a8a1aa40c9857711220dc480b8377110e49a49ab92d321920a9c3af832481b7012c04485950aee163c06d86a90a1a0dc480b8377074a49a486485a081b706b402580890b2a15dc0da86a903261b0c2c78161083200a43839397013e0ddc9fe81fd244a4bd41ea80a90a3a036a0dad515089e49a405480a707aa170a0d6c5950d5202242bb85ba806b1abc2ca8c0f006901a6048859500d231ac2268fe08113022436181ac82cb48bc74c8165105906b62ca80911aad05963958a0b086e2c02034c0910b2a08f47a984fb1a3e01a4175854a8113086c1488285017a3ecc044804b035a5514142851511220594205811a835b02f47d9858f00960e4c11e8515035a143420590411716271a0d6ccf902c1059628a89f11d2e30641a68ccc82c3145406dc1611831022614280bd050209f40258fb301b6551403c858f03ae075420c816503de0a9c3e6808881b70a1405e8fb30b1e1064025823d04fa036c0b2c0bd0d5213dc290809f0051058611e93ed213505660eb81d503de502206dd3ed1c3e3d5a05ec5951a4d02de05b84e509ce2af205bc9db155502c62688678813f0cec85440899e4253f2025c04b01121b3421186cb070a1b1c5e580131a06099c2b740898d9a022400983850d8e027a044c3850096011400c86cd0d8e165404886cb0d8e0e140448ccf1a0617c419c404580961b1c1c280450162099c2118125016e1b2c05e40b1808a012c36383850162049436680b504ce1c6c05ec2850d8e333c681948d0be21f92058c6c7070a))) (q (ReplayFast.packedGroup 6 0x367c1b58dc8825f2d7c1ac8b568253099c2f89491070a003c02281290ffe012c365825f067604dc13987f682535244007804b04be0e1436587bd0be201143fb8dfb026e1d7c3db408980521c1c7af4045a1f602240cd819f291a0cdca0886c70d9601141c2892524aa0ad41e0812913ee0fec719812f0272415465f413986ae48843ff829b01620882097c6c701125234667412981120cdca08800f0452012a044c6cb008a0e14492800f24aa0ad415b948b078204a41fd8089025e04e4910826c8273004c1c283fb2a46003c05886b310121dac7f88139068a2bb209ccfeb0946393a097c3c1070a04a41fd948b0112548c3638138811301141c28337282224943659255056a522c097864d0112174c25980c52b0504be05888892b0504a61c2812f1ab2522c3638129064e0cdca088045070a495415a940b09fe560c09e4129825e0c9c0228385066e504449286cb24aa0ad4a45801302b2502c92784ff10521364ac1887b051a0a6c7c38b8b1bd63ff47f281291c9d056600983851ff104be1c287fd0b5201141c289250d96522c3638ccf027a0224097413d90f604e668d8a83159e01ac62940898d3e1a642cf8b3a808b495415b90fb008a067c3af4045a1f60cdca0886cd072a0e14492800f24aa0ad4a4583c10d8e04e41fd91ed01123e64148879b008a08cc15184951c3238cc0f640898d9a495415a90fb1ca6167424a808904660a8a09cc385066e504487d83c1051a37341b889d91ca612544144117860a167a06dc2010c4103662f786a71995033e1048df681271e3c82140818a861524781404f809e01d61cf8312809f013c29185250a421a8c34f869b0d8a4e4c11e85390d8622a40ea819b0482025403a80810932129432940818d361b14291869f083e12dc6528287017501d633b910f13a1013e362943126f1001e06786c90806013c24e8499014e135c9f78697049649f4167829b01261b2c37c8a3712260a64a8e818727da001a027c4030d92033c03380810d2e135c93c86c30936198c410804f04920a44014800f04ce1e6c06c842708fa153c2c880750279036606780810d2e013c20184d70936198c148828f0f362e2c03ec4230091013e06780810d861a5c0278423016a100c93c84d70936198c03e88210d961b24133862b0b52108c0418b7717622e8c5488a35177618dc28f8e5f041a13945e4404f819e020434b8a230d96135c20192790936198c03e84270d921b0c410804f00ce036406d81170a9e04e429485a100a60df209cc06712d1045e06786c901021b2c34b840324f21b0c51184d70936198c410804f084e019c06c80db04ce25a403a8b8905b228d206dc3a1025a2ec42cc8ff51f06184c14f85992755036636183890d5a1c3a06bcfbd1fae3eb47268f5303723c72027c07d019e020434b840309ae1b0c93c86c9009e03640078067104206ec06b40d9819e1b24040869709ae100c93c86c30936198c03e804f01b21e6c31584232b36165402a885281b3019c201870707021f24410842701ae1a6c06c40d78b42566c8b0813d03a6099c03f404f80ce033c04086971446100c383807d24f2135c24d86630d861b242a780db01ae109cab38173009e1a6c35885a103fe0a741b840d780ce1f2203ec6c30d92035c03e80db8122108c096407d81ae153c20180cf01021a5c93c807d09ae126c331859d01b61b241ca88210cce1b0c0338381027202d40bb9209022e559a06bc403019e020434b927900fa135c24d8a230b3a036c364839510421b0c06b8423016a04e415340d79042109c00786970cce1b0c36580d7022e04f40bb8158827b2b6c13b8af90695045e14e945b022e048206bc6970cce198c36195670b220af40be945b1ade035c9ec813c857b16440bb8139a3ce4b7203ec0cf01021a5c20184d70936198c06d879b0d920e54361807d018604e4211947d2a06164213bc7710ee61f1c40986b504ed04e636180b504ce020a06dc0cf01021a5c20184d70936198c3618a230b3a1ab414a408188061b2409c839501020a3406d866328063c2c94290a1108d036e24d84d70765020619481390d920e54201806716ea0c7c16481390806019c17080db057a020491e42bda48e479c20186c9019e02049fa849b1a0e1b0c48982bc8103479c923927d0d92003c361869126ca0a6c14c8e35047e361c8208d0701010b8609c86c9072a100c03382e085d73a3c69642c982721b241ca840300ce0b24170d0a112d10b2612f840324fa04e43488e350936029c04b90010d961b0c2ce86c9072a033c03386ed00524f6c38e945b01d2108c68382bd85360a640c390411716271213bc52f191504e63488138848b293c558806b187904e62018067027213542d081bb8a5225a209cc49b0be2193c37c927c819f1b2406740db834e25a2067c24509961cbc13b8067019e144c03e80db0272097c3af945b07d61a6c2f888450a260b244a686b1280a0af400781ba859304ec38641bb8d521a6c2d08513084611d423b81a701d2253441e8371258e1b2c672838b029a04b404080130a3104e603384030be22114289842308ea1b0c17586a510e214a42ce82490496098441a8e350d621a4c09c81f1024204b40e781bb1c2e004c3238a1881b7019c26582450be21cbc20180db05d60b242f882e085d70e2438742e185c21bf412642e184be) (q (ReplayFast.packedGroup 6 0x323a29bcd0701ba15342988ab1059e319a298c0dd0a2e0b0c8888531128614dc5d88c4d0d963314252c40d0346129437e83b08a6f14c42ff86af068614dc35945318a62145c0a98537242a1acc0a987ca8a6f003c404876b20aa18e41a28b208a63444428b8cd702a649d466e451f8a42103437e93168a2f003c46a914711aa2c345818afb1bf24852032c06500ce026c04e94a0852f037c14b84b8818741bc02a80c303ad0a5e20194ee803b007c00e82968a1b009c2fd850c8a270194195450d855e0caa25cc0290dfa51ba1eec53f0de10dce14e866a8657193cabc8652852f00a4806811c84172c344c689590416287a08ccd9b02320a5a186cfb91fa60f747a7422384463132172c09522590a5e6d4815b1d8903ee4ad80fb145a03f450e41c199f21bc20d7c44d089e009c0d74167934e059c5bb41578c6201220a4c00f186a153c01f8cc906e62c7209ec00f1641002e1868149001604f40ab8a6d0c66326a0abc00f02e60c342b19146827b004c8b2830d0292003c09e8d348293055c31c81490cd1055e0ab81c10256326a0abc62f0c6607040a4c12b14d9002e07a830d001e05cc00980f90ace147c699830d001e05cc07e832b01f21b4c07a820502ae05240aa850d0ace004c28f800b1dbe48bc14b82e480171b4c10280130a3e003c005830c85cb003c09e8cb680170814229846d08ea11e46d08da3208212e405f813d03821ad440386e90eea077c1ae861305ca002a286c6d3040a33f4289850d052e145c28fd3f703a1145e67e86d308da11e46d0860f0c2636ac9e58d98852f150499f82968a1b33f436982050a2e147c14bcda51dbe0a5c286451f8da611e43698cfd1296074470f81a108da10540148da104fa21da28bc20527fa0742289ca7714dd14366d28ecf08de184c778432b92c2521463c430d865628244ff863919f90b166e38f751d8d03de07b8e6f058a3ce479d85491d71072618681c91161141e0f18a328a0b48cc29743a1801e0e82281c0130d6513fe1c6800f023e00d227ec48f06d6487a27dd0f70c0d13de26e836a89e31b145d1430d83de0c32166c0450b2d01ee03d82cc89cf17dc4ee443983b210e226cc0230f69135e336925e898f051c40244a580ca129211cc2390a8112d62b5852e89470fac9ed449da5621b4213ac5f904e90cce2f9833284c3097c1c686a90be2524413387b90fca073420186d8815f0984057449b8b0648ba057c5f1292253bc3af80af29250f7e095878307bd12661c687b8892702a424c448d91763aba244c5e7021506f67568fcf1c1a398480981bd1ee5120e9ae84618ee21f1c8814457873e356a1e4c38d006906f60de871e86bf18d4024430d8392177215ac635176d09ee5a88c9683c7078c2c0857f142d078e13d81e30b02285213dc27b0846160415a8a050c5e054c50642b58846160406e8a0484f7108c2c0946d1409089635a88090ed60d144c641e383c6108c33e85790afe160450289a703721b3a0f1c581142106e6022854c825b148491340f79c7638dc2a48e1a818f031c233845d200d031e5cf8df4818b3f6c78f8f571f5e3f040dc8e4e80f7089436482ff00f610642908425083e078c37e830d001e3f3407b940b0b5501ee11286c9061a01ec247845704f644d44db407b88c20ad400782250d920c3422f82ff0f9e1b2c36184890966560c88680c5018e025404b8697275a10d41e48483004e0cf413f8821193e01ec1c5835506be47c40968e010fe1120e11282b50d920c34244958305fe117c04b886f0905122615a86c905fe089422f87cf0a0a13f421580270a4e120e1b586d088c31b2417f822508be1f3c10e42b5801e03da13dc6c905fe123c13d8c5b09660ad44d8445f8046304a03dc0f7044a1b24186807b2b0503de364845f01ed01ee11286c9061a1b2c855943f00f6566c61c445f85fe123c243848b20f653cc37e83ac88af1b2417f848f04f62ecc62d82b70dce20f2192cfc91f2e3bd47b390070fa237f2164c16b064909eea5495372a1a09ea112c4570d920bfc11282c908c201e422f88bb06d5118618f846088cb2ff466f820d1505118616484dd09fa1a5a22fc5a50d4651bc437445788ae122c033886088af0b242458487004616bc41542c9a562115c85092b10b3e149c430422598b612cc11282c91361115e241800f01ed0af615482bc887b459c99f8a64881723a43df43f7a686406a1f8c4770e310f2688688ec81f703ec07c8ad0878f16748254215842a44fc2eb43c3a55e31ea1dec02704d905ce588817287734fdca0e933f0b410e762e39011261d0e4e6a590ff18210e067be8fda86d722f42dc435988c201221abc45700910d3622f804886570caca438a02865718bc346432988ba0122193c46500910c9607081ba863305ac40a431186224c4cacc86a10d3220e2167c1a305620b3a189c86f275e00a2188c1a10a524f7a186c43918990b8612d83ea848f091c5fc426984d20f0a16cc18504790b3e5b8881c85930aa416b42bd8a0e2aa2153d1ff05621a846d942878a0e4e8a13dc1ab0c8909de21180b484a703e41058df0848312ac0439183282a4b6a114cffb1a6e3b92110d1a711d1080610b82fb208a36ca0d6c1ad170107b64e78a1509d227f20ddc53f024105de13d8253193d05ce2448b1282b3003c56b413d8d5e004c2a683a08273) (ReplayFast.packedGroup 6 0x4ac468842514ba32fc21e863b1e05021665a8ccd09da07042298084838316cc66786c503810aa612f8832838332d42ac8c8e830b1ebc667415b82b61b0c667934d191d056e0ad8ccf24ea33320adc18502b606760078b08830b333436284131969056e3618ccd02b603f44f8839f0b1641d46158cc482b714b43628cb502b60d1c3b887c7097d056e2a88c8e825f243409740fb81f63a6208ecff90c263f8a063c2b10be6102c1ae8aa280fb417c882405f858a05440ad8daa80b70d440928423053a182ca2784250a7e016c08e80e323865404635939500be145414780c700fa1bc430e907d231a19341d98cc8818f108c2128515015f0704024405f8846182c212829d05320a3c0f286cb074208f43de88570e2602bc00380130b4a333a02dc0c700b60d4409284230d920474071944f2a0207948488c6b0c161b341d0801310ae33f402483ad0569016e02f805a818f0d44092944f2a02079484880c680b70d44092944f2a020794848805b018f130ca93405b86a2047409284230c164e54212829d0d92513ca8081e5238631ac67c86cd0742215c1b1829900b602bc06388b10f2e2bc2063c5e110a502be08c8519064a0124063845d117e364a02dc0f5015e00fc0a4805a815f33f40248cff0c6a283c08c9527070a22c48ae81c080bf0d44acf405b9f7e2c7202cc0b51455010e02d80591012140c021805f00b6016440486b30c7224d202fc05b00b2202402f8941212e24d4021c043116625241ed80af033a1e54434405f92a2252402188b32a0e3c2c0ce86c901ce1d3c49388590e6a47e202ccdad0339015e0c285e90479010e02d82a90086230c02d8057037222ca02bc93500ae0abc007887504ce1e54431405780b6230c15485030a9a015c485805b05521acc31f80490846015c47b82a900b61ad4461855b0aaa1b34639405780b6230c15782a900ae1b3449092151205015e02d82a900ae1fb44a0405780b6230c168854d0552015c47e92150d9a246a02bc8c31166003c366825f04ce015c02c841d104a20ac0d583c50605016602d825f00ae21bc13386af05c230142c6805908361f3c850882b08be5194a79405980be016491a932101063972170c25f00ae21bc20b87ff105606ac1e28e2e85a3016c00982a90d650abe36588c28553003c7d0887c84cb1b34298425386ee0be41ba405b922a067402d89570646230c1298265124d094e02c91f904a61cd442190a5068e294c07a849b11e10996362895680b7016c42c419d801e21f202dc95706461b1402d891480bb03f4639405b9166016c62684391186249c434805f00b201743618951240e1d743d983ba80e71e6c1c9405b922a01cc02b805b00b201740ce81a3059e297c0e98e25055a0aa41328ca9055e4e4c44242af8fc6124483f42658346074c914848709161f8c00b82d122c248a45758120833b099403982e1033a252402b805f00b2017424783110966391417b84d1055e02acacd83ea85c3297c247894884cb1b0c039892704ca074c4a888e114be016c02c88ab09d212546368e2c84cb0e54132959b03420b842cf849700ae2182170c07300ae017c02c805d0b3a3914157886e84cb015c03986c3034206741998265005244a41579599280a08846d9426583420ccc0ce802704ca1d0a168c1d30c5607d418140738d8624540398079124e0b844a8807905a213a447042d180b6017c02e8f251e2e0b446168f191e521a0479342e1895a0974a0340738d860b8448a819d03420e5403983330c9a194c157880307d50eee25388e086f30ccca7742e185c20de21cac1a311550b861ca82e112290de645581a312290d76ad2835b85622322191c6c712ad054e1918064805700f4024863d111617fc01e854d1a0e054c0159183282a0d6c5d141538a6200f40a987af15490d6e3af82b10486076c1bc865085c7149429085230a1a00a20a9cb91009200f62a68153007a0f9429882e3269a2a4a171cd0701ba15349a68b65059e2f3201ec3e502a6341c01580dd0a9a14c4171855b0ac62a6401e89ae85c715340a986b5100e1dd41f2802b1a0e037429882e315322cb401e89af02560d6c1da8ba30a162f6a171c0dd02a6341c2a6853109d6129454b80dd0a9a341c252880702a600ac01e8b2b135a0374357854d2862341c015803d074210f4158877507ca054c29884e302563b541ad835d076a0b8c6c582430ea60e543be8ee10b5a0eea275c1530a9a2daa1f2c54d02a6341c06e8531152a2f4c1678b6682a70f942a680dd1a0e14dc0a984a516950f962a680dd1a0e14dc0a984a500561abc1f284eb007a0e8421e937f13e113ae2a680dd1a0e14dc0a984a50a622aea271c3af07620ed419e90b10a0d1296a1884a487cb0f942988ab687cb03742a681530a76341a0a9cb8f02a614dc0158d0701ba14c45d192150ab6204440987db0f1a152c4418881150e00f44c78213242e52ac3c584e309d6206c1f285ad15b9152e06e85370056341c2a6853115221abc01e83a1134e10f49bf415381ba14dc0158d070a9a14c435781530c5e2de45928a8d007a0e8421e854a82a700ac5bc802b0a622a3406e8d07005614dc0a9854d0d5e00f41d0843d164a152e467899e82a714dc01580dd0c722df40a98b7e8a6f14dc2a5934d1711152e5c785379a0e03742a685310a6e4d3455b853b859e))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc007844508da11bc1fa861d0c2e1d4415f86fd049a2cca1fac86f28f20fd430d86fd111d0fd6a3c829f2b0a49f41f0d0a103560f16415823528161b3442a42bf8d4a093c38b86fd068209342c241f587ea20aa0e5cfe501023fe2039c07303961b1415f86c50d8617c4a48825f10de0ce408b84970ebe48d42468433134d01ce0e594910be2097c43782670d861b143ff8417091a09840398dfb170a501425240738d8e17c4362825f292221bc3ff8417091a1b0c13083d104ce073421081cb00e61a9c83a83c5178a0a549ca846d0e7638bc018931b051a07d40418e1512d9072ea4885f104be21bc13386c70d861b140a381cb08421ffc20b848d04c20ee424f81cd0d4e236414a939507c1127e36385f10d8a097ca48886f03961ffc20b848d0d86045c24f8bb0891b1b1c41590a124d20aba0e5c147292217c412f886f04ce1b0c02482bf0556045c06685150ebe2e2c02a80952b3642846fd40738d8e1b1403981cb17ea0afea48825f10de1b0c35390750eaa012427e80ff23e2145415f41cb8396051c039826704be1b1c36285f1292210843ff8bf50d4e12641e288d9272a0ee407783e1a0824c6c11e41cb80e652442f8825f10de1b1c36186c507c2108c2108bd1091a045c5f98be51786072c655448d978a26ea1f0c073292217c412f886f04ce1b1c25386a707c2167c2d285f52326068c24643e184be1b1c03984a720ea123c1f089ba894f52442f8886f0d860aac08b89b3086648d2039d4910be2097c43786c70d8618341558117093e01cc91a89bb0867125ca4883e1086501ce36386c30be2524412f886f0c1a045c306849f092a125ca48825f10de099c36180732242419433c882b05f6129614f8053134d127e24a84970be21b0ca48825f10de183415582670d8a051c24f879b00e622240da912120ca19e4601807f1056029417d82610286352c2cc8a911c9604ca039c60d0be201cc3278b8524d2223a24fc60d0d8617c402480cd0a2a2e2c02a8291111201ca249c2b10756327c1ff82fd0e79047e1c6811f201a00d219ec57300910cae20e8425093e25a2165c3b510f1039e2f8832b01ce49ec24981cc833b067415bc0dd17e10a862fd8023056e0cf422f94e71fdd01b6184806c833b067406e860d0542003c58a91470d92212466942a18d5e0d0c8678830833b037468384a5094e29c4150819d19e218fc0078049162a328c6de841f18f50676a2c848f03390a861aa80dd1a0e129c2f9894b05422eaca77866f197e125c37e42a181ba29c46238d07094e2b141508759214a0d1441842a180d601b4165830905423c2c67844bf9a360a6468c44a781ba339a252d0cf001e037458a4211818208442eb449d8c1e32aa24dc28301551246068823e8097003c02542b5856a2c32245c149101511fe1ae8b1c88bf0cf45b9445da28e2c34590909909d22b52192c56b0649115e94b8aac803f007ca48826c80e701cc91043e787ce363221cc39b12d2014c160443390be48ba16ccd1705b2346a205c54317410ece1d9885a87d707cc5ea43e587a2001c9f243e18b06162c91a4031a56200c21e2c5ef0d4e21c21dfd0a109390eee2cf8084876f22dc48982a3047e05841e683ac87671c5430a436386ba0d8a1cac47f15c10d8e00785ef06c610743708b0886c7003c28188090f822d1c2978afa864b15c463941df83be12f405f83bf0efe0c921aec013219d010e02186dc86a3010c610433380861c12192c0430e150c8e02187408623010c86d43038bde1aac4a5828526ae1e64221896885f341040c38a16837b01840de40879112085c05884d1010e569a170c23d298d00266ed8008856b2b8c5724093861246246188092855f0ffca794215873a2cda0f4c6c51619070611187f2810b323c10a8cb5010a30640f481c102b62d2c0078b09122e0abc66682b515760b844f888d114ba096c51942e1833a333c0428c19055e33340f48423197e0e7c03a8cc505a318b46ad42b5833a333c3638be1042a32d40f4800f16120c241a284330ede1dac1da8b9b0eb61e148218e8b264a0a8410689f1075629743519350855f06743618cce842b067428d41e9833a333c3628c67001e2c2465a8c8f0aa214120e0c00f1612067466780851832162c2bf8c8f13e20c1c633415b833a333c0ad86c717c1056e0ce8ccf010a30640e0815b197d0706021800f161206746678355010a30644889509084627c43628c67196a03f42b48213279e1c843c287d502ba4c941f082150bae17440f482dd097644ba0adc15b023e319a0cec19d010a30640e08cbf0846319c1db914683830abc55d853120aa18e40e042af830a004c1338cbf0c7200ac0e0c6c91999061682a8267197d02160428185199e115c0c28ccf010a003c58481c10d86333431a8cc500ea141463341858382003ca194085801e2c240428ccf13e2070435a88090ed606149518a5c830b0214667800f03820abc5848185197e09dc666863f1c8506160428184855f0214667800f13e22c249578c66810b27c4647808518ce003c1838b08810b1b1c04286c3199902160078b09010a0abc1c6857b191e114c48b84ff083a1264662844d0c6a3352157c57b196a13b45f089f1042619f46478453169604ac4688a5d087a1afc76e810b1d79021633e800f1612323c4f881c10d8a32d47d98b4b010a) (ReplayFast.packedGroup 6 0x4bc404240e783460ac416783af13c21ea439440e58a7a10aa06bcb21142a32c41838c88819b421421440738b9e542cabf84c905be01ca062c3a105c100f6667803d197d01f697081e680af07c40e74007808e001c14e8056800f001c366807d0d5e0e8402380578062341a003c07d181e015c0038515001e01248a38b21056a18fc6b340b5a316133495e407d808e109403e80c5016a00fc0038515001e01241cd8deb1fe20ad42319146816b0314003807d0a2a011c02480b504ce0e6c0e6907d171502d6a48841d0dfa524420e860b0092097c1cd81e517161a9405a80cc818b001c03e86d4816b112430e84d3244101f60238d0729220aa202cc25f083a5244412811106564c6c0d080e680af109402340079a0e011c03e8047000e039404240078d96011c06b86af009248d4a2c922104ce46140428007053a0a649fa80b50106524402c86f100ae316c472405980921b2406b83250d6a20443ed88090f5a138406b86af008e1b2405a8049064a003c062914700b21e44586405981ae011c35786c900920c94007914700b1035e0238267008e1b2c683842507ca011c68386af292201f42f8825f083a079437e939a80fb097c13394590cc61a1c201875f20fa04d403e40c597922a7c5208bed09ca12a2023c8b9008e003c062804916b2067458a80d701ee157c65140f7a54e03d45d584ef0109035e49b819d1a0e2eac28f8084818b012455386b510121f0425a8c7a81570f0c502407b94e2130450240478a9a1b3466980490ae2451c02340738b9e52ac10881e10621011e023854d162900c6042807b000f03dc211841701ca01cc2f89491018a193c326824b10de1b6c0558007105649f408986cf0062035c04a92c705e601fc07d8599053e11dc23780530726045c251814a822f166c2f181d3038a049408b40318b6e069c0184117944a3a62089c5f1018a193c07b8417049602ac415927d01ca193424a80730d9a0fec8b085f10c9a193c20b824b1056524436d886f006203a414a81131afd035e2f882710c9d02ae2f880c50c9e0bd413880f7082e17c4062864f0496193424a949105ea035c03983bf0dfa502c055811707820fbc5c28658822f092c1df82f5281602acace86cf0bbe01441be40d7a92221bc36586c90cae0efc37e8234818b17c4a4880c504be21bc06b86cb0d921994a7983bf06a5035e8908116818b03dc20b80e5018a001c3339193049620ac13382b8818b03dc20b80e500e617c4a48888904be099c3ff886f105607346d8807f1bf60294a0282fb018a1ab414a85a11c5e178c9ca931b062d031603980f7053e014c6a5846f0b32524412f886f08460dc409485b527fa16842f180c501ae07144d48613061903ee2f894910712098c39c87170e1e203460d8d7e81ef097c072812d01ee17c43af8207022e03ec364836a81ef039409685f101ee167c2d0829500e61ab40728023025a03dc2cf85f1077e168414a811301d20dc40948396822717c45c2836d04ce001c3f240f78be2033402480e501ee0a445c585df07ed03dea4880e5212a03ec011812d022603dc92788890cf20a7c02a80a51066170207bc0fb004a008c07286c929e6001c41580f68227099c07d80e5212a0094011812d0be2033402480732922193c32681270226001c1d3909e824f27ac2ed8127245e1c9ca2683930d5a33f465580130abe3fd2089c5f10c9e524484a80cd00921454367812902ce044c5c54167804a008c42f86ad0b8245845cb832e81f7125419840f7804a008ca489221232616941898c030b62069cace883c81cb17c4a48841b091e1eeca7382f7049621bc01493df243e13640d584dd10060dbc0d8954680f7021407282670be201ec07d841d0dc2097ca488969026a17d483e8167034e03dc9b683d881ef01ec07d812d292210744b481670342020c07481a70be21b8412f81350bea512414a86ed20fa1254343804900e6065c36685e5024e17a45c5829b148649ec4d38bbb171e28d454892b701ee18fc1048b68832f1b3c400882907f6060c119849b053d059e2f8807b01f61074370825f292225a409a85f520fa1254343812d00e600c40b38799272a0a342a085db22c63954367416780620fd4024819702ce1b3c2e0916103fe0fec85c829b07b9059e01880490bb6049c2f1922f0de2015444a8827012a49ec0b380d6832f0e5c3668c92826b524437e90a1035651941e2407ba922106c24785f504be20ac437807a81f7012403985f1292204b491a8427230a51643db92212326167c2d285f5081a40640fd8a8f0f6223a430f959d07ea4974378800f009a3c442b68d2901f5039604285f12922105c181825f04ce1ffc15f80e50c4e476ca3c91eb050649ec24a83e081cb17c4a4880730846108420b830304be099c3ff82bf10de198c33680e50d4a498c09a81f50d9e065c94694ae832f003c32c829f0442014c0cb81a70772049485c41f58cc61b340fa8659044216dc33041f5805a52ba09ac00f084201cc2a784790b320b5409a85e90b0e509c1dc94e3044904d62a7949100e6003c3ff841708421b3c2c883ef10520fe40fa81a7026a080c2d4845d1775039633686630be252440398423082e0c0c12f82670ffe0afc00786fd01de0934072895d086600c2112c225142d10ce21083f508fa176c8b18d870b210fd62ef891e857f)) (q (ReplayFast.packedGroup 6 0x404280b9018e2fbc0038061017200040558ce8818f001c0308001010a02e40028ac2817313d402340ab808e01840d88001126202aa030c06100db140c404876b001e00041a28b1480c3007c0028083000600040ce82b7145e2d5c5448b39061201ac25f4007803e000c023800100c2001c211819d164d018600781b8800b0004161806104ce031c00280b9020201b40b480e713450406063801f0006099c0ce8001164d01b603680470af2031c007850310121dac080922f01ea0d2c56d41018026061205cc2670002031c036825b008e057c5c9400580da011c12d80b9000a057c04240b98006007c133819d00260732002c06d0d92007c001823d0002099c4b1831f0cfa114c0ce82c31eae3d24147829d1e6e371416d861901720012063c06d0006011c030801f04ce067412d80011a0e0ac4063812902020c7c3e1959b070e0cfc850815b092504a67d588928203031c00186d4818f341c036801f04b6011c364857900ca06041c388cd0202038c912407b801e11fa036c2670406011c0038fab066e012400f826704b60004036854f0292279443688cd07a6253a036c06d008e052c003406d84ce011c0038013066e000403691ff19d90186023841f0362004c13380610832031c094812d045a21842ed807b21420212096c267008e107c0d8801300c2031c2f28129808e107c0d8801304ce0184024800113ca3fd41338047083e012400f81b1000201844f2825b00260d54007828f05320a7409487f1238244240de88cc8253011c0d8801304ce107c024801f000201844f2829d1c1a000c458918723aa1bba063c0490002279400f80030d5e16544b1823d1ee5018603d8061008e06c404284191f52218203dc0470362099c28188090ed60d14000815880c3011c03d857d03620e2c133850310121dac00f8003001e0004031806110a221cc1a59379036d01ee02381b104ce096c00089231f56229a036c3b5003e000c0008bf680b32bac042401f80da031c34d8699003e016419c807a803f031c364869900b2011c00f80070d561a6c1558084818f011c06e8059008e128400f80070026000c357824f018e0b0c03c8129286212dc2ca8147071623ac46e41298d92019425b853f0bd2494a063c24f0436011c212805880e7125c042405980da011c007807304ce0162039c20300da000c00a807300f7007c023815b000d01ce023801f000e0cdc290851f22e239f40d1951309de1a2c1e5860308be044496d406d808e003c00f847f000d00fe19b86a4803f341c023803f003e1b2420f8071294a0194646401f803e00fe683803f010a000c00a851f008d00fe0058202803f002c10180471a0e002c096800f003d00f621180068007000c0368047001e00f40038fab070a099c02283c124aa0b341f9837104be04dc412403d8006002e211804680071b2c036800f02520c6c01e86cd00163eac1e091bd0005002e0238129007a1b34161800107b6001c0d8893302d21ad440788110dca1f6c502800b1262334c623807319e1002e0008047025200f43668007126605a435a88090ed601b400786af129600fc15889e1018e05cc0058348807b1b340948001026a00f40b4807b106100f6023825b000e1abc0af803c826b04d4036412980da04a409ac013008a3402094c00102521b340b1854f026a32fa0b1c001228e20c209ac06d008e087400783bd05fe1bf41d5917f000e0e1c124922f113a0e6c02983e7053d04a6366804700da31340ec82ff0a3d01b60368001176a04a45d5406d808e001c2118202808f01b4133804681cf140c40887db101e1b94009800117462dec45281a7174d01b628b813502c6451c023806d0ad6012436484170aaa52440ef81630822315c65880e717b2422c18491890596295a0efc06d02c6451c2aa8b8e826b342c0b1406d9712058c02386c9191201b48678421125502ae1aa80130a06203c40986e50f1a48048238e8b22260ba40ef406d82c60d7461e816315621b2464488f30e9e433c3ac803f010a11043668a4f00da2f42023c00118f6003c02381e70406115c0b180011a0e02ac11588db026a32fa023c0470002435c669404782c603f40fa81f103ce03d4023823103f6000410181ff040a087c88d85a9197e48743518b5a840700045d541ff81ea03da0fdc00119a507d60008a0483e3004c0b180fd00021a2450241e783e2079c90d41f1801e00043b141e782c600042aa81e720f2058a0f3ca51020631620ecc001197d07360008b58838b1a94ad294ef081e53bc158915083730d7456d41b1883e001a0d3c4e9242e01ca073c2370b0e10e206ec521010901c629085230d3e144c171402ba4ca20ba000c7c501ba0004683802b0d92019407390550f8a00ac364807081cf039c042419f883214420cdc48f010902f6029838b026e061c0c6858719ca244c45b80bd22a5065e2438084802f066c0cf8079258644a415e4001802e00042a685ff0026340200bc00103722a441328001802e000445741678c56021200bc6c90a622a44000c0010f8a00aa000c0dd002a122c00085ff010a068c8b8840d167a117c1e586b7002e09b2000c0dd002a122c0008084825b02140d1812d081a117c2bc87268297004c34441358346103422f8028825b076429a4127a45e021208bc3b510f22eaa089c553009103ee16c8d2281ef) (q (ReplayFast.packedGroup 6 0x11dc01b80c4821b002c26684d10c4e00cc4a5853f021a031413f8386819f133c067925d02cd033e00584cd09a2189c05380970066252c01b8189031a031413f839b146608fa062c94b0a2a09fc4914037899e132c29c83ba80671b2406280332686406c0059435054a045c00086cb006e033a08bc5ff282a460c3af83ba818b002c25580c481cf056411e83a1298e14fc0ad40b983464c6a01bc94b0066002c01b828304fe02e420180c5a8b2265a05cc1b1085200a43938509096226c49d48594806f50d40058711132d00ce005894b08ea11ac0198a3304fe0c52019c00b08d60a94280841508ea143c23b894b29ee0284a6686cb0e661c4413f8029030203840628158802300dc019400b8022002c05c80bb068502e6365800f0022000c07381b10086000427d80f50171039e008800f0016000c06791230001033e002814b0192108c212826712ca018446b80aa81730374a7b40a186d60eea008c6c30142002c05d80111e45022e85583ff0a39004600580b9014211dc20f847506aa09744568011028633746588a150aba022a008c6c7073e004433a84910e3102ee2118d3c8173028405c86c316c102e6005894b06023ecc2bf86c30a2a109427f40a1814202e405d862d1f662d7205dc0b9014202ec2118fb316b102ee05c80a10cfa002c1af8515084a3ecc5aa40b9814219f4005894b0afe160c1af81f10a2a109427f8b54814319f400580a10a2a10940f8835f19cd02861aa867d001616f420f84750846105412e88ad0d8e0f5c050862d189633dc5d88bf50cfa02ec1538a7908962b1a050c6c7106202845f8405f80be0b14782814f1c1d0286673841f0cfa22b4058835504ba1b1c1eb8cd3129602845d580b907260e7c99e8a050426033c5388727022e088a067c0cf0d02352205cc177051502861aa82190765002e00584230a1e1b141a1400b8d8a002a02dc1ff02563bc41a68da48017252c0a4804306be1b2420e805b0bb2097c01481670356002a02dc043014200cc20e894b04be1c9c02d88cc8143252c15440438292055c00040378d8a252c2be85e70a7e41840ac904101720524a1a8037014200040f88539008614242149415080e05046848369287d010e830815920824ff40219415284204fa050c6c9084a028451040b98afa179c29f90610d8a056482093fd286a0d7c3648129001e07440fd812d1d29010e2588e13039e039a01bc02309ce0502019d061006600dc6f3834d286a3f8201bd0610066080c10794351bc100ce01990611bd600dc7fa8329286a3f9201bd0611bd600dc1cc40339fe200cc7f284551fea280405c8042818f08447f840b98a7e3a74362906f25be075c8128004806733e48c3918f012e04c40198055008737ac2f48f57140200de362853f02b2055474e403399f2461c8c781311ff2136c7fe80a920fa10047f885c50b1215f401b8deb006605b40b8817d045608dc7718e9d03d6109c25086c923d6010c05c80c71f82040c833800304d610aa0b6c5c51fe233e48c384db1ffa463c7fc81310afa00dc6f58033015241f42008ff91eae07847f885c5084e1b2425084b300861b3437f8fc0806f41bc0ba8291230a3ed401b84a10536010c7e041319ff2025c30684db1fe23fd42f682071bd60154148816d028e08dc6a59585236a3b8c1ff854502623f6a10fc19b03cd02de22980b6809311a4024421188b20122107c45b0091082e2768048840f118c024420388ce01220ffc561009107ee21b804883eb156402441f18c760122042c5a10109079e2d1808483bf169404241d98b4e02120e6c495010906a60d48084835706ac04241a3834602120dec527010906e62948084802f018c00b40c18d860982021c0c1008505de128817681cb101407241b787da0faa0d8c6c304ed069e86290f0808712f402141a1824a0baa0bbc27d02ed06760248515026e18ec6b34081834202040ce8ef68103183c04041a188163bdc2a29028833b0b4c2a28611204d06162728048826b003c36483b5132e1b2c09a800300f61db4167814a82e70cfc4834169834202120b1c79d010900060008cf282bf000413d415b80020be20acc001142d04be000812e829700042324149800233f2087c001021d04de000820e826b0004667412d80023d0a094c001195d04060008b8c81cf000453f40c7800229ea05cc001190502de000864281570004567407b80022ff2036c0011a0901860008c52808f00045dd403d800232ca010c00119bd007e0008b6280270004645400b80022eda003c00116bd00160008a8280072c8c000c0010d920012000c01f00060004003819d00162d343848162801701b4003c03d0a0620243b58345008e108c01e80130d120124001800f161a15c401e8013003e1abc2ca823d04163dca002c04700c210940038061008e108c002400780c20d7401e400580060014030803d0a06203c3728013001e0e54590400580c200f40038005003e011c005807b292217c412f81e5007e02ac0418021106610744b78969016e02e4042868b2142458c29f81ab181a0d9470940b9800a007c50d40b7807a004c00f80470d5e150402d8ff480430184002800b00f6001c023803d0be202aca4883630092004c3578515016e02142e5849712d23ea4010946680f7018403d803d807a011a055c425008d018603080070006) (ReplayFast.packedGroup 6 0x1efc03680dd003e569415880730dfa23fc133861706420004acb819d0ce2078ca444007808a1b2c06486cb008a005400980070846020c28a80610156251c00240078002001c022c0430026265c26b8044800f0054365806101560314002806b0026020c96480071a41010e0218996803f00f4010800511a2007a021c6cb001e010c00984230686000c7b8800080871b2c021404581ba066c1b580e88087004c02d80df089a003c3669299008a05642ca8091009610945148043098e04bc0af820b01c1011602d801301be11340a4839b084a010c08680451fca07ec080410d8026016c212839b0d9a010c00980dd015a066c00f80e924ba0dac18280bd09ba17ec328828b0f6251da070c043021a566c83580e0821b004c074c19b018d016e36686cb0292016c36580df089a04dc28a80e1821e408a06fc5f900e6193406f86cb2a8d037e00984dd018d03260628060818f03741dd40bd814a431a05ac997008a011a058c19b096502b60cd821f03be1a7c1824013811a004a015c02b008d01260fd835f0091021e0418d1880ef07dc0f7818e805f0e3c36286a9028e1b1c18086c3005e37ac0588fe500ee145425084b10956393c05a80ad017a182c043864d053e099c46e828123fa4ada05ec4ab0962003c21591a1080e0ef414f8337010e3d02056c5150942563406a80a9015902d61c7802f01623f9403b86c50d86145494c8301016a20fc21a90bc816b1b0c362851525321262058d0c5060247c467c809d016100be1c78301129600bc03b80bd016a378205ec94b071e0c041938fdf016b100422680b1893244ca017c6c30d8a0e3c01780391aa502b619682c3058d00e605a8514805f1b14361851509420e3cac7901b129643141a68de9096212ac6bb8de3007202b4655854907d2367c3d5831902e21c046c4802f1b6d02b630786131bda352c17d80b0807314542558de31bd210c435480390be60c3c74f40398c1a0ff4262803908621454250958f0c52188c137828909a21c0c36b851d1bae36dc056848103c21e9c3d2833322160b7421f81391bbd01de03b834d06ae379203bc0c71bd501be350869d0c4a136c39d402b932e00ac09a88c4805703244cb80e1066e489401580e301bd00ae4cb802b2b2e0a644cb802b2b2e0ac4070928305360cdc032806f02b603443a4828d202d01be4cb80e1066e489406480e901bd00ae064899701c2047c0868337244a0ac4941806504ce037c07880e9005636cc34c901700de01dc148815b03920edc29580bd234101be338806f02b5037e19b922505624a0c7ff806501be0de46d983c70055047e19b922505624a0c03280e307a600a406f82a11b661aac0e2410d932e038419b922500ca06ac15880c9021a0a843fc8028821b0cdc23d836101be0712070c0c90136265a009c00f000600148458012816f019415883ab016e090a04dc2b100ca026c3508653016f01cc37e409b8562227c8ff8a49012a2f5417e87c32b2e12bc328408f83460212046c015008d019e0d183ac80b3019c0ef401583460164033808f0132026c04e8015016e1b342df405980b21b344cb845f021a02340dc8028811b0234086845f019202140ef85db0bc6066c0e981d11c5201fc3f980292156038446d8857298e0562046c69f0d42070c0ef40598192313402c81cd016e077c26e808c81b743a41d883af0d424d7a02cc0c9189a043422f87f30dfa00a41d880592b36036a08bc8d3010904360de807303bd03bea1881a301ba077c22f80730f99039e156930311de0ea484287f2819f421443040c9834603243668015019e016404281bd0971033e06486cd16e2265a064c99703460ac40ed83af00ce073409a835b0d9d031603684e9004102de0d181e681471a8c0ef405f8d360eea02dc35f00d9015e02b8f631eda0d346df405780ae08441ab8dc480af36ec1938f66806f001c36280370d8602ea01bc0070d8a004401b935100ae1b1c1c1811e80af50d40038011006e4d44005894b00b61a842fb8435109e53dca0a84b100ae050c0b487ee80af10d40cc80570145016e0038011006e002c35386c5129618a412a86c70d864d4402f805b0d49017e20a84190a29016e014872701de4e542bf8489282a12c40e740378016001c353894b03ca50d499640118016004423582a50022002c0039571002211d4003800b29ee11ac35386c3083e10544a5805b0be600da02dc70f289900de3629075115a06fc14786268023004426780070d8a1b0cac785c08023059c00386c50022563c5b7824120360eea019c96303e2091a008c6c3000f0024211800b0bde10744a580070d562552003c009083a001c4a5825f129e001c21186cd000e0e8400840098002003c3f092310005001e00380330012147428a84ab001650d4152959b07750026235800b054a00cc05d84750002150407a800f0fc21dcc1a48002800f002c26684d10c4e0a1426680a7006602ec000803702b24184062853f22b600240f8800700b604a2004c415014e00dc062915b0a7e41840ac800b099a134431380970c1a252c13f8727019208ec073805f298e0f6c14980090d022424a6d80b70fa61da2062c03720c2056400584cd09a2189c053894b018a033c0a1814d210e09fc51940cf8066002c28a827f0471031601b84750b2900de00584cd09a2189c019810d019e)))) (q (q (ReplayFast.packedGroup 6 0x6cac7940b03de041a04bc15900b601060188216803705f40ac810d0d3a08b4a08869904ce097c039805b0036025c10480410259025e62684850fe5006e0ce810d0d3a08b40be83ad24ba097c0ac95550d32099c02d81c10152025c06d801b160a19340c580e30ebd07060ce810d0d3a08b40be83ad24ba097c0ac955504ce01cc02d85c1020e073ca1b851c820f33e40398d55015e0a6c083845506ae34a410a410780e60c3409b8107205234a48138f930c222d72083c1f506b251dc083417d845a043434e819d038207f492e817c838304340ac807300b6067404580af0312015413381d72302086434e822d04be1a6c0429411001e496c71a81cd189a07040c580e3104a35ba017c8ad005e0fc2116c031176903c607890ac8227044c0fa8c7281032ec45c780811f4d08ae12f94b6810f021c02440a382824cb203ac0750145011e02395b28057011c015408b808e022a019c047006500be0239340800300bc0004227808e228a112c047076d088e02382688443011c304421f808e261a10cc047055d0846023942a82cb011c0b2401d808e0072104c047066903060608000840f13c40004203808e089a027c001008e013a0bbc04702ed07fe023933c8217011c08540d981b200020dac047036906ce02381b282c3011c0b0401b808e006a0fbc04706f507ae24c800083d3011c67a41e5808e22420f1c04709bd076e02391ce83af011c1ff41cf808e0e420e6c047193d07260238532838b011c17841c3808e258a0e0c047116d06fe02390668077011c01d41bd808e44720d8c047048d069e023900c833b3ecc000419b808e4fb20ccc047198d06560239408831f3a0c000418d808e4bd20c4c0472155061602393928303011c969417d808e490a0b6ce0b0001057e02391be82b7011c8644159a0ea00020aac58b0001054e2c48000829f1aec000414b8d7200020a4c6a9000105063538000827f15fc0004139808e2f9209bc04717b104d60238bd08263011c1ea412f808e0f42096c047047d04a60238be2823f011c1964117808e0f5a08ac0470479043e02389ba821b1b040004107808e2cb2080c04717d103fe0238b3481f7011c5fd40f9808e2fc2077c04717e903a60238bec81c31afc00040df8b06000206dc0470f0100260048a4a81930e7c00040c58012257a05cc047116902d643c81c08043011c01040ab808e474204dc1a3022d01d600080750b06026a051c0010d86011c000858b178a014c85a95670f3610040548097014e1c640d3832d04ce4e8c216409b80a6225cab38097014e069a048c08503be1354a794003ab36068c00188c0811b000483a86c108fa1a6c1be879b0775021e105939881071bf415683aa800f463c003404980021b0c00780490106011c5d180ef19b1020e024808318e62c3483c810701ea021c5d182670171021e4fe8929174633640d181d101b602b426b87e281072c3466e8cd303e23dc2024cb0d14d2012484580088093011c5348bed0106011c11e80488107000464c8075073e335c0fd8cf91aa50126023800100924fb4043808d01f2020c64c8cdd12524a8c3b8876b0e4a1e140ae8e8b02562b045a982670791020e0438083041606146588c5111a22d84048842519e1024600085ff12a60f22046ca1513fa082c2eb87df0f1a3a2c4be8267140a07c46a34087810e27b40fa89fc810f07fc19e8c988107175c0ca87d4809300040238b0300f601244c680830afe1b14586823d0aba511a041c001008e012404186c50479020e000805b1642020c1bf8049131a01ec10486c50a2a350a041c05b1642020c0f884251629020e024898d00f608246a3407b808e2b82024c00100ea011c02d8ae116062c8458d807b162a108c0398b0d041a07d410585d70fae1e7c024407b8002011c58d8ae100f608340f4407b8002016c590862d10fe160c06e854100f62c7456d886b24d101ee0238b2115c22b6c3008b1d0fd2026c3c68cb88083032c0574009808e318c0398c7300822f44106800918f6000403d86c3191101ee0fa820b03e2175c96787d8801300040238bd10d863224004830904ce2ac2020c00100820e7c03d8c7b04ce108404182451a3501ee000858b001e2bec1cf907519021b0c6158c88808301045a0807318e6318c4ef88d1111901ce362800080830004362804700021b0c6318bd118e608340399509171207d4644820b0012010418483b5156211ec6424073808e00041c6800f024a08f47478e7a8013082c004406d871a0002022c04713060112035c00f0341000e00181a301460eb2030d1311651017626583ba80b71b0c000405980ba2c32025c1a303bd011e3638000808b003c11e8247024a39ea021c0010d4e03fa01ecee51ff615147fb402d9fee17247fd402bab1e0cd408a4021838e08f200ac55d0aae31ca009c21704ea5362002c1f51fc10006000802b000900260fa8e50800b000403d801500120084364801308460234041806101560014036806b118e0c240048001132e348404385f10059008600a808d010600040218061015600f4010814b000a07d403580fa8087004c2118008803f018c02c4015801210940094007a0fa031a000c6cd0002011a001c0bd1081000600980430d96001c000841f2532265c2f988228003003c0038003016a1b2c0098997002a054c02185f329de) (q (ReplayFast.packedGroup 6 0xa60048005001e01cc02d801302aa04fc014802d88ea3552014c0d703da13a45768c3d060e3102004c07300b6002400dc515010e3552004c14100b601cc00292990012006c06f802d00f2462c05180292746067c29f807d02ca4b0a014c01b001201cc016800501be00a2016c00501be016c0168055005e036c08f815f05da3e02016c00501be016c04a853f0186080c017401b8012006c270802d001e44cc051826c805f003c476402da74652dc41f875e8037002402d807302824a640078d552b1e0b94045802d003600e480d802f063a20ec02e402f80f2050400792c3225200bc92980e702120d04067402f82821b5c8ed91a0805b016c6aa80730072028c10d401181aa047a004c01300b601cc007802d002200bc0048a8101f62c840828cb0805f01cc02d80131aaa082401780f91a7e0834538402f83e2356a008cd550412001406f802f007a070c008403d83e2066c7ab402f800a037c10481b1002300447ab402d800a082c01680df022a06c47ab8357064e3d3c6db92df231500b61058009000a153c0078a811b022c82014c05b000a003c085954524a5006e0858654802701cc0248073000a04fc0aa8c73001e004c02c89fc8027003c58680050a9e4a6a005c213026900160058005021a1a6c0ce807300263554014815900b611dc00d901b0286531c039802d095a0eea016c46b00e628341dd84cb095602ac94682d7005d006e0098d55021a1a6c02d8073014e0974255836b00be0432005c00b0a5a00140ce807300263554014805b001e014c33a819100ee0b0412e84b103a6048a005c0131aaa006c0ac805b007a3fd4005802d0081002e0058c62807b0014086869b033a01cc0098d550052056402d803d18c6107ca7b800b04ba247c8d184771eae3fe476b8675034900f6086869d00e6004c6aa80290036056402d802d18e60144640803d1ff2133c11a8b8880a317247ab8041990200f6644862d18f500b6002810d0d36067403980131aaa006c02d841f29ee097448f8967234600dc0e54005833a00b40ac80ef005a04dc0fd807300263554016813702b2389c0028048805b00b40c480131aaa075c0c7402d802635540ac8e27005200b4186939d041e4d22016c0131aaa035402d810d00e61a6c020401f99ae082c67d4013833a1384014801b00b601fc0398075003e004c01689fd007a0144094862d02010146014819d00fe138403a801f00b6006c0398013005a27f401e8051169a3244668868507bd014602d862d19b900f61178132805b016c0ce84e1003e004c01e802902b20e747ad81d7230201446a58611005a3d62028c12f02ee54f201ec19d09c201fc03a941d00b6056403980810432007c0148fd71e9a3f547ed8ed91fba054433f89f88027007c03f805b00e6067427080750052056467d803d002608640408fdb0cfe3f7201ec43d22ea088c7a6401380b6056403f819d19f632ac00f8051007a004c0d681d7230101460ce84e100ea01cc014815900b6014433f813280a3138450489f50cfe0e7200fc3b500fe043434e869b033a1384039815900b6023423780a90776007c041805101560eac5dc40aba08a30b41c94083876a081c055827907550146086869b010a0eec270808d00a20ed434e802900360e7427486850c5a311c5d58197075606a432e8e08803f0674270807f00ea043434d808d08de02a404293f70776100c028801f076a1a7402d8073005205646558cd717620e7467d83ab00ce06ac34282230ebe39bc1598083023d02a602d807302b202040548fe11fea3fdc307867f19f502a60ce84e100fe01d4a0e805b02b201cc040810d0d3a00a405480ab0b9a3d3c7ac8ebd0a8e1272055c3b5040e335c1d59045072502a67ab81330b9a27f204bccfb041604e2040c0bd248101fe0ac8cf900fe0d6422a8fe480ff056467c8fe106ae3fd202ec3bb0d464682023cb0d04162c5a022c189015500a60ac810d00e61a6c014818522c2061410883bb010a07bc40f81952ace02ba014c10d0d360674039815900b600a4022807501a6011c27c916109560eea023c8ad04ba247c41d83ba808b02bc06980408053043401480730d3605e40298541008a044c086869b003605640238bab17620aec0ab9026808f41f48ca83ba808b00a45c74041ab1e406c02e851c805301cc0ce810d0d3a00a40208159075a0eac8228e230196068c1124041825e06240eb8673036e058432f82248053043434c819d00e600a4020812f0312075c3398baf008d0106014810d0d3a006c03f821d075500a6020810d0d321a6c0ce801b02b2016c00781f70402085c14f92b5077a45fc0298179008a00a203fc19d00e6006c0ac805b001e01fc0f180db01a207a489e9161012e02041de8450812f003c8bf814480ff003c00d8041021a1a6c1368249053e014c0bc80458a8208aa020c073030a0564108819d00b606fc8b0810d0e32032c151869b0109006e0ac805b033a0434039869d04be099c11694110036108420b86db005e01d40208115030a1fcc0b981890ce5010602d81590082067400d805b02b201cc0868267084200bc03a8d550846097c34e822d2aaa003c04b818903ae076c03f9177284e0e4c02282232ad5025e086869d045a006c12f94110db606ac1d6401b84be05640ce810d0d3a08b4aaa807300b605f41d6925d012e) (ReplayFast.packedGroup 6 0x324000400580da00060398009000a0034008800d0002016c004828529660bbc009837104e646ec19d95850e7601bc0c6813124fa07148d4809908122182009c00900020a14009800d2966006c00c81bd23360d9c2f993fd0ded006e02d8009001e02640fe813b03c607aca4d8861088600d200cc009029202cc1b8401380320022006c001000a004c006817502fe060c004828504e6074496e91bb043e5612006c00d001200140aa813f08e61b7c14290bd03ca405a009c005001e004c0aa813f0341004e0028001001a05d40048285209e09cc96e83a501210036004800f069e07ac01a40018012001400681550002004c0068005001205240ba801b02b60cdc148837680370014006817506e60022009c009000a00340aa80130002003400281750012052402d821706e60a448c09121202e1c8c1d18220802700240a4805b000a00340aa8355002605d41b982910306013480b87231a9600fc110844f0a3a0e4c6aa8cab0452006c03482e7017e0c8c0f081dd1dc1004e0048005001a00460aa8000801b0034002813f001e004416481e5034100460048005001a04fc0078011125e53fc03588870302068c0d94011801200340028479001e0044108801306760cdc0dd90a6802700240a48252802300440048005001a04fc00985ff0292003c0118aad003e100c38383770d4a0dd412a85fd0c9602240b9813080470034002813f00d5007e00f8011001200140068479029204fc00985ff001e2ab401181852082009414385ba804b001400684751aaa016c0f640238b820eea00fc009000a00340a4805b027e004c2ff800f1e220484071842d015a027a008c009000a00340a4805b027e004c2ff800f014a029c33c80110676027c8ac837503f207cc1e680f3024a23bc0e984af04b10046004814903261d7c05380a0801b004c2ff800d0021006e7a78f550a923af2009c0050036163c01680128037004c00d80311421006e009801b001e007c0188b1c803f001409f83070062321200dc013193204dc02d800f13da32c458182130036318c9e787851d16099c55b401b995a00240a4800501820cdc4df40138026328a005c43b0015004e0098005027e003c5028c7b060e2c52009c009001e24dc01a4011800a163c004800f02ce018c01a400d8012003ca0080348013016c0048005002605540a9800d2b1e0c2c80d82e5003e497400d829f01aa20ec0ec400d8012001400981550022003400d811a8023007c002801301be055400481410086004431386290be605bc41f814480230024002801324ba05540088c270045007e0028009002605c40b5815302aa497400d81d1003e309c015811b004741f40f3401f80120014009801f0282037c0aa80eb01da1a942f7883e803f0014004801302a6055400d81af003e0514011828b05ca046a00fc00501be0554052822b0515004e009800880370014004817500274cfca0e93f70109004683e802501da46340ec400d889a113c01280a7028900260068005027e055400781a100120014006860b082e2704210801102964e52008c267002205a485c401181e24c6a006c00900b601cc002800d028217bc02182830522004428a958f017600e420d91ad0b1e05b400d89688023002400685ef02820014008918f20fa47c4223809d12d203c40f3401180120034021829102350036009805b00e60014017814700220a6c148926719f2007c1728d55008e352c02084bb0019007e0178011009a0014004926705220a6c0a3825f002601cc6a5803d1aaa010425d8047001b007c0fd83811db63c6c0068350803f01cc02d801e808f01042d480110522004c039805b001e0ed40eb9181072608a404b804719f61a0c8c4404180220a4402d8073008202041c9801e808300441488d4b00b601cc08e801e807b016c28a958f2036147441d841b20fe06e41dd4011807a046c004826700b601cc1728010807b0024133805b035e113c06d829e805f0014039858f001200b602d802e8027004c09b401180221c6200dd3950dae061a009c00900e600142a7800f007a004c0aa802d1605004e039805b0092004c1058cb08027004c0a080090bde01cc02d801b235a1f3c078939504ce3554172808b096200440ea82091c2a295a01ec05b000a04fc017c4250035004e655805b00e600142a7800f16062d2464c8cb10026055409f802d93da120c63140138012016c039835f0416355412f82e501160a2ca3b4009805a004c004802f19450026039802d002607ec0248009000a016c01e8041041635542388fe4808300bc678403d86be3c8a017c1571ab500b60098005001e0554016898d16062c54569812b1dc618b402d8b20805b00140aa8013005a281402d82d1142900b6002813f005a001409f937f060e2d02009c009000a003c0098155027e32ac6408a0d060e2c6a009c013001201cc0028ce70092283406f8c810826016c67d4013802600240398b5d19560124109800f1636051c002812b11a2163c75e8bb114f202e40b14013826e0024002854f002603bc07c810f02aa037c0ab956f0269004e9bf80fe8013003c0098005001204fc016937f16820c1c569402d800a153c0078c630053120c581401380520024009802d09c2003c0028155131a04fc02d89ed13be370c7478a110be602c423c8079039200ba016c02d0009))) (q (ReplayFast.packedGroup 5 0x1f0c1139180802700041588147138636748ba804502e60494009814c803b00045c440118022003c000800b15f6002c0398b0d0ad22a1403d8309148e4c92008c13d001700040058011000a2d02008c73f001600145a4400b801600442ab856900e63262008c00b0002318c0398014801700040088c6300020d1c3b887c70e4a04ac0ae800b00e631ca008c461068d001e062800180e600045d18013000a002453a8001134e2e3c2ae80611a71000600c8007000210540048013000a003c039801f08fa00440eb821922ee03742a0801d0dfa13cc07181668023000420a800f001201cc0099303016a1be47c88126800f000420a8009002600440028a75083e01cc00f805b04ba22b48308037022e04644d39303016a1be44108b6f04ae15040718386800300640028013001229d4011800f00e6007c02d802700020094014800700ae00ac0a6811911364a2c07280cd0066476c27b81628057003c00980dd134e1fec945804a8053001c012805b00e64a6400980270012008c00f8057265a12dc0cd402580b601cc0124027802601cc02d80af004b563c28a901b0956031a011c07300b6004c0068009021625fc057400188461074000402184260f8c90b40178ad20162008c127082a003400b801108a201cc0c24011802e14f400880cb0076059c0ef84d500e64582000c0d90001007e0a7800080370a640004019853a000200bc17b0001004e070800080230004008841f082a108c0bd874b01a6066401d8166802300040078011210605ec0068167033202ba008c00102f6071c7c8400d8002038400080c9028201cc08a81a7030a0844006805b00221d340098541009e148c03c872700e209fca214013802201cc08a81a7001a04444308013002205040398115022200840068267001e069c0028027083228cc14b889a802705040398115002206140d3874d001a016c98a840102824e544304011801a00140398045002600440008267053a3174217401184ce01cc1088115028201e49d18403002205940ea92c3085607bc00b83cf2a9e0a52008c073034e0042009c073022a069c0028045030a0844006805b021607fc069841f00f20a8c0ea800f1e22004600081410532218496180b52a9e4e52006c073001a00240c29161024e00840b3400d80e6016c0048211037e0034008813513be32245588c63061215746a8401180e600240029165001e003402d8211037e0044009897d13da28542a889d2802715a400980290ad20c1c0958b2126c22a12009cad3060e2d22008c009001e043c03d8307026d003602d807300120814639800f01d22c345608cdd1d161e149e789fc8013) (q (ReplayFast.packedGroup 3 0x25b4001c00f000a004400580130eee1e1c039800101fa051c747813500b2007440d83b50005004e000800b002203f45a08c63028e3a3c8588b89076a01cc001c14700050046008800b00e600041da80f5028e3a3c56d8147003206148b0809a802301cc0a3801b00220d548b2800d00162c3400a8045036a2c8403d8d5d00263bb40958b02802b000400b801515dd006e0058001028e3a3c07a801981ee2b6a008c00515a5002e005800f00222c72001c00100ce1a8c001808e80271a0433f80208023003c0058adb003601cc00880190562019400780050026007c0b9886108060de200fc2b100ca001405b818903ae) (ReplayFast.packedGroup 2 0x5b001201cc0018a150006003c002800b04ce2634000897d061227f44ef86fb134e001c4b6400b8006043a003c1a301250016039800f000626340028007140a27f400089df20f203d44f69359141a003407b89a6800f000c50a40058006003c0028001131a0494003810300e604540cd8d2a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38019 : (runProg 6 (evenMask 217) (s38019,get4 s38019 0) p38019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h82 h84 h98 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s38019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,Z7777,(R u1 Z4 1)⟩,⟨(R u71 Z751 71),Z4891,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5662 u63 63) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R (R (R Z2581 u34 34) u49 49) u54 54) u58 58),Z6870,(R (R (R (R Z2581 u34 34) u49 49) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z297,(R Z4313 u29 29),Z297,Z297⟩,⟨(R u84 Z948 84),(R (R Z5055 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1893 u45 45),(R (R Z5782 u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2885,Z7078,Z2885,Z2885⟩⟩,⟨⟨Z458,(R Z4610 u107 107),Z458,Z458⟩,⟨Z1182,(R Z5388 u107 107),Z1182,Z1182⟩,⟨Z2062,(R (R (R Z5870 u53 53) u63 63) u127 127),Z2062,Z2062⟩,⟨Z3380,Z7287,Z3380,Z3380⟩⟩,⟨⟨Z588,Z4787,Z588,Z588⟩,⟨Z1423,(R Z5540 u29 29),Z1423,Z1423⟩,⟨Z2283,Z6730,Z2283,Z2283⟩,⟨Z3613,(R Z7592 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3971 u63 63) u127 127),Z7824,(R u65 Z30 65)⟩,⟨Z787,Z4945,Z787,Z787⟩,⟨(R u98 Z1750 98),Z5693,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2659,Z6910,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4386 u29 29) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1023,Z5248,Z1023,Z1023⟩,⟨Z1924,(R Z5805 u107 107),Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z7154,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z490 u66 66),Z4663,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1222,(R (R Z5416 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R u61 Z6083 61),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3433,Z7378,Z3433,Z3433⟩⟩,⟨⟨Z632,(R Z4816 u29 29),Z632,Z632⟩,⟨Z1443,(R Z5570 u29 29),Z1443,Z1443⟩,⟨(R (R Z2344 u110 110) u125 125),Z6757,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3658,Z7627,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4046 u63 63) u127 127),(R Z7852 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z809,(R (R Z4990 u63 63) u127 127),Z809,Z809⟩,⟨Z1792,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1792,Z1792⟩,⟨(R Z2689 u20 20),Z6968,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4466 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1075,(R (R Z5297 u63 63) u127 127),Z1075,Z1075⟩,⟨(R u7 Z1992 7),(R (R Z5828 u45 45) u53 53),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7198,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4707 u63 63) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1282,(R (R Z5472 u63 63) u127 127),Z1282,Z1282⟩,⟨(R (R Z2185 u110 110) u122 122),(R u61 Z6323 61),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3498,Z7437,Z3498,Z3498⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4840 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1580,(R (R Z5597 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R Z2452 u107 107) u127 127),Z6789,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3708,(R (R Z7695 u28 28) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4218 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z897 82),Z5037,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1835,(R Z5759 u107 107),Z1835,Z1835⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7032 u116 116),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4551 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),(R (R Z5351 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5853 u53 53),Z2030,Z2030⟩,⟨Z3328,(R Z7254 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z571 u28 28),(R Z4742 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1374,(R (R Z5507 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2251,(R (R u61 Z6647 61) u116 116),Z2251,Z2251⟩,⟨Z3545,(R Z7459 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4868 u45 45) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5631 u45 45) u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z6841 u28 28),Z2489,Z2489⟩,⟨Z3776,(R Z7750 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,Z7781,(R u1 Z13 1)⟩,⟨Z770,Z4895,Z770,Z770⟩,⟨(R u65 Z1698 65),Z5669,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2586 u18 18) u34 34) u54 54) u58 58),(R Z6876 u116 116),(R (R (R (R Z2586 u18 18) u34 34) u54 54) u58 58),(R (R (R (R Z2586 u18 18) u34 34) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z4326,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z961,Z5216,Z961,Z961⟩,⟨Z1900,(R (R Z5787 u63 63) u127 127),Z1900,Z1900⟩,⟨(R (R Z2900 u54 54) u64 64),Z7104,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z467,(R Z4626 u45 45),Z467,Z467⟩,⟨Z1197,(R (R (R Z5396 u45 45) u63 63) u127 127),Z1197,Z1197⟩,⟨Z2070,(R u61 Z5971 61),Z2070,Z2070⟩,⟨Z3386,(R Z7292 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z594,Z4796,Z594,Z594⟩,⟨Z1427,(R (R (R Z5550 u29 29) u63 63) u127 127),Z1427,Z1427⟩,⟨Z2287,(R Z6738 u28 28),Z2287,Z2287⟩,⟨Z3617,(R Z7596 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3990,Z7829,(R (R u65 Z34 65) u66 66)⟩,⟨Z796,Z4950,Z796,Z796⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R Z5697 u63 63) u127 127),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨(R Z2663 u116 116),Z6923,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4402 u29 29),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,Z5261,Z1051,Z1051⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z5809 u107 107),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R u121 Z3048 121),Z7163,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z500,(R (R Z4672 u63 63) u127 127),Z500,Z500⟩,⟨(R u84 Z1226 84),(R (R (R Z5430 u29 29) u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2128 121),(R u61 Z6103 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,Z7391,Z3441,Z3441⟩⟩,⟨⟨Z641,Z4828,Z641,Z641⟩,⟨Z1490,(R Z5575 u29 29),Z1490,Z1490⟩,⟨Z2401,(R Z6762 u116 116),Z2401,Z2401⟩,⟨Z3668,Z7636,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4082,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5016,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1813 u107 107),(R Z5743 u53 53),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2761,(R Z6990 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z364 71),Z4486,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5309 u53 53) u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7217 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z547,(R (R (R Z4719 u53 53) u63 63) u127 127),Z547,Z547⟩,⟨(R (R (R (R Z1312 u18 18) u25 25) u28 28) u58 58),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R (R (R Z1312 u18 18) u25 25) u28 28) u58 58),(R (R (R (R Z1312 u18 18) u25 25) u28 28) u58 58)⟩,⟨Z2207,(R u61 Z6347 61),Z2207,Z2207⟩,⟨Z3505,(R Z7442 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z680,(R Z4850 u107 107),Z680,Z680⟩,⟨Z1585,(R (R Z5607 u63 63) u127 127),Z1585,Z1585⟩,⟨Z2461,(R Z6808 u28 28),Z2461,Z2461⟩,⟨Z3715,(R Z7716 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4251 u63 63) u127 127),Z247,Z247⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R Z5041 u63 63) u127 127),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R Z1839 u34 34),Z5768,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2857,(R Z7043 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),Z4570,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R (R Z5362 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,(R Z5857 u53 53),Z2044,Z2044⟩,⟨Z3339,Z7261,Z3339,Z3339⟩⟩,⟨⟨Z575,Z4748,Z575,Z575⟩,⟨Z1381,(R Z5518 u29 29),Z1381,Z1381⟩,⟨Z2255,(R (R u61 Z6695 61) u116 116),Z2255,Z2255⟩,⟨Z3551,Z7475,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z722 7),(R Z4873 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,Z5635,Z1638,Z1638⟩,⟨(R u128 Z2499 128),(R Z6845 u28 28),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3783,(R Z7755 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,Z7791,(R u1 Z17 1)⟩,⟨Z776,(R (R (R Z4900 u53 53) u63 63) u127 127),Z776,Z776⟩,⟨(R u65 Z1704 65),(R (R Z5676 u53 53) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z6881 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),Z4346,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R (R Z5234 u29 29) u63 63) u127 127),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1908,(R Z5796 u107 107),Z1908,Z1908⟩,⟨(R u128 Z2913 128),Z7124,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z473,(R (R (R Z4645 u45 45) u63 63) u127 127),Z473,Z473⟩,⟨(R Z1207 u20 20),Z5405,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2074,(R (R u61 Z6023 61) u116 116),Z2074,Z2074⟩,⟨Z3413,(R Z7305 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z598,Z4803,Z598,Z598⟩,⟨(R u84 Z1431 84),(R (R Z5559 u29 29) u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2291 u107 107),Z6744,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3627,Z7613,Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z88,Z4010,(R Z7835 u116 116),Z88⟩,⟨Z800,(R Z4973 u29 29),Z800,Z800⟩,⟨Z1765,(R Z5702 u53 53),Z1765,Z1765⟩,⟨Z2669,Z6935,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4418 u29 29) u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1058,(R (R Z5276 u63 63) u127 127),Z1058,Z1058⟩,⟨(R u98 Z1963 98),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z7172 u116 116),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4689 u63 63) u127 127),Z518,Z518⟩,⟨(R u121 Z1268 121),Z5440,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R u61 Z6155 61),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3447,Z7416,Z3447,Z3447⟩⟩,⟨⟨Z649,Z4832,Z649,Z649⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5580 u29 29) u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2426 u63 63),Z6780,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3675,Z7667,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4100,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z849 65),(R Z5023 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R (R Z5751 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7016,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4502,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1105,Z5317,Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z5840,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z7224,Z3317,Z3317⟩⟩,⟨⟨Z553,(R (R Z4727 u63 63) u127 127),Z553,Z553⟩,⟨(R u82 Z1328 82),Z5492,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2243,(R u61 Z6519 61),Z2243,Z2243⟩,⟨Z3521,(R Z7448 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4859 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1601 u127 127),(R (R Z5616 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6814,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3756,Z7729,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z270,(R Z4278 u107 107),Z270,Z270⟩,⟨Z928,(R (R Z5046 u63 63) u127 127),Z928,Z928⟩,⟨Z1849,Z5772,Z1849,Z1849⟩,⟨(R Z2872 u127 127),(R Z7051 u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4587 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),Z5375,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,(R (R Z5861 u63 63) u127 127),Z2053,Z2053⟩,⟨Z3355,Z7274,Z3355,Z3355⟩⟩,⟨⟨Z579,Z4774,Z579,Z579⟩,⟨Z1388,(R Z5525 u29 29),Z1388,Z1388⟩,⟨Z2259,Z6716,Z2259,Z2259⟩,⟨Z3569,Z7483,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4882 u45 45) u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u128 Z1642 128),(R (R Z5642 u63 63) u127 127),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u121 Z2538 121),Z6852,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3800,(R (R Z7761 u28 28) u116 116),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,Z7819,(R u65 Z26 65)⟩,⟨Z780,Z4935,Z780,Z780⟩,⟨(R u98 Z1743 98),(R (R (R Z5686 u45 45) u63 63) u127 127),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2652,(R Z6899 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z4362,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z5240,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1919,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1919,Z1919⟩,⟨(R u121 Z2955 121),(R Z7133 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z482,Z4650,Z482,Z482⟩,⟨(R u84 Z1215 84),Z5410,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2079,(R u61 Z6059 61),Z2079,Z2079⟩,⟨Z3425,Z7348,Z3425,Z3425⟩⟩,⟨⟨Z626,Z4810,Z626,Z626⟩,⟨(R u84 Z1435 84),(R (R Z5564 u29 29) u45 45),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2334,Z6751,Z2334,Z2334⟩,⟨Z3647,Z7618,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4026,Z7845,(R u7 (R u1 Z101 1) 7)⟩,⟨Z805,Z4986,Z805,Z805⟩,⟨Z1782,(R (R Z5706 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2677,Z6942,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z340 7),Z4430,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1070,(R (R Z5288 u45 45) u53 53),Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R (R Z5824 u45 45) u53 53),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 Z3103 128),Z7190,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z525,Z4698,Z525,Z525⟩,⟨(R u121 Z1276 121),Z5458,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u98 Z2164 98),(R u61 Z6219 61),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3470,Z7427,Z3470,Z3470⟩⟩,⟨⟨Z654,Z4836,Z654,Z654⟩,⟨(R Z1574 u29 29),(R (R (R Z5585 u29 29) u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6784,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3692,(R Z7690 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4119 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z856 65),(R Z5030 u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z5755 u107 107),Z1825,Z1825⟩,⟨Z2832,(R Z7020 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z387,(R (R Z4511 u63 63) u127 127),Z387,Z387⟩,⟨(R u7 Z1132 7),(R Z5337 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R (R (R Z5849 u53 53) u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,(R Z7248 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z561,Z4735,Z561,Z561⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5498 u63 63) u127 127),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2247,(R u61 (R Z6559 u28 28) 61),Z2247,Z2247⟩,⟨Z3530,(R Z7452 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z705,Z4863,Z705,Z705⟩,⟨(R Z1605 u127 127),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2485,Z6834,Z2485,Z2485⟩,⟨Z3761,(R Z7738 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4309 u63 63) u127 127),Z293,Z293⟩,⟨Z943,(R (R Z5050 u63 63) u127 127),Z943,Z943⟩,⟨(R u98 Z1859 98),Z5777,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2876 u127 127),Z7069,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z452,(R Z4594 u107 107),Z452,Z452⟩,⟨(R u71 Z1172 71),Z5380,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,Z5866,Z2057,Z2057⟩,⟨Z3373,(R Z7281 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z583,Z4781,Z583,Z583⟩,⟨Z1392,(R (R Z5533 u29 29) u107 107),Z1392,Z1392⟩,⟨Z2279,Z6725,Z2279,Z2279⟩,⟨Z3579,(R Z7488 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z745 71),Z4886,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u128 Z1652 128),Z5650,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u121 Z2550 121),Z6865,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3824,(R (R Z7766 u28 28) u116 116),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,Z7778,(R u1 Z5 1)⟩,⟨Z754,Z4892,Z754,Z754⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5663 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R (R (R Z2582 u18 18) u49 49) u54 54) u58 58),(R Z6872 u116 116),(R (R (R (R Z2582 u18 18) u49 49) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R Z298 u66 66),(R Z4315 u29 29),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u84 Z950 84),(R (R Z5056 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z5784 u53 53),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z2888,Z7079,Z2888,Z2888⟩⟩,⟨⟨Z459,(R Z4611 u107 107),Z459,Z459⟩,⟨Z1184,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1184,Z1184⟩,⟨Z2067,(R (R (R Z5871 u53 53) u63 63) u127 127),Z2067,Z2067⟩,⟨Z3382,(R Z7288 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z590,Z4792,Z590,Z590⟩,⟨Z1424,(R (R Z5542 u29 29) u107 107),Z1424,Z1424⟩,⟨Z2284,Z6731,Z2284,Z2284⟩,⟨Z3614,(R Z7593 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3974,(R Z7825 u116 116),(R u65 Z31 65)⟩,⟨Z788,Z4946,Z788,Z788⟩,⟨(R u98 Z1752 98),(R Z5694 u53 53),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2660 u116 116),(R Z6915 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4392 u29 29) u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1044 u29 29),(R Z5249 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1928,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2963 121),Z7155,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u66 66),Z4666,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1223,(R (R Z5417 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u121 Z2117 121),(R u61 Z6087 61),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3434,(R Z7381 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z635,(R Z4820 u29 29),Z635,Z635⟩,⟨Z1484,(R (R (R Z5571 u29 29) u63 63) u127 127),Z1484,Z1484⟩,⟨(R (R Z2345 u110 110) u125 125),Z6759,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3661,(R Z7628 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4047 u63 63) u127 127),Z141,Z141⟩,⟨Z810,Z4999,Z810,Z810⟩,⟨Z1794,Z5736,Z1794,Z1794⟩,⟨(R Z2691 u20 20),(R Z6969 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4467 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1076,(R Z5299 u53 53),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5829 u45 45),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7199,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4708 u63 63) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1288,(R Z5474 u107 107),Z1288,Z1288⟩,⟨Z2194,(R u61 Z6331 61),Z2194,Z2194⟩,⟨Z3500,Z7439,Z3500,Z3500⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4842,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1581,Z5603,Z1581,Z1581⟩,⟨(R (R Z2453 u107 107) u127 127),Z6790,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3710,Z7698,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4243,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z899 82),(R Z5038 u53 53),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1836,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1836,Z1836⟩,⟨Z2852,(R Z7034 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z418 65),(R Z4554 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),Z5352,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,Z5854,Z2032,Z2032⟩,⟨Z3333,(R (R Z7255 u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z572 u28 28),Z4745,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1376,(R (R Z5508 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2252,(R u61 Z6659 61),Z2252,Z2252⟩,⟨Z3546,Z7469,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R Z4869 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5632,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u128 Z2490 128),(R Z6842 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3778,(R Z7751 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,Z7787,(R u1 Z14 1)⟩,⟨Z771,Z4896,Z771,Z771⟩,⟨(R u65 Z1700 65),Z5670,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u98 (R u82 Z2596 82) 98),Z6878,(R u98 (R u82 Z2596 82) 98),(R u98 (R u82 Z2596 82) 98)⟩⟩,⟨⟨(R u7 Z316 7),Z4330,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z969,(R (R Z5221 u63 63) u127 127),Z969,Z969⟩,⟨Z1902,(R (R Z5788 u63 63) u127 127),Z1902,Z1902⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7105 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z469,(R Z4627 u45 45),Z469,Z469⟩,⟨Z1198,Z5400,Z1198,Z1198⟩,⟨Z2071,(R u61 Z6003 61),Z2071,Z2071⟩,⟨Z3388,(R Z7297 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z595,Z4797,Z595,Z595⟩,⟨(R u84 Z1428 84),(R (R Z5556 u29 29) u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2288,Z6741,Z2288,Z2288⟩,⟨Z3618,Z7598,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3994 u29 29),(R Z7830 u116 116),(R u1 Z36 1)⟩,⟨Z797,(R (R Z4951 u63 63) u127 127),Z797,Z797⟩,⟨(R u98 (R Z1762 u66 66) 98),Z5699,(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R Z2664 u116 116),Z6926,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4407 u29 29) u53 53),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1053,Z5265,Z1053,Z1053⟩,⟨(R u98 Z1951 98),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z3059 121),(R Z7165 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z503,Z4674,Z503,Z503⟩,⟨(R u84 Z1227 84),(R Z5435 u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2131 u107 107),(R u61 Z6111 61),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3443,(R Z7393 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z644,(R Z4829 u107 107),Z644,Z644⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5576 u29 29) u63 63) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2406,Z6763,Z2406,Z2406⟩,⟨Z3670,(R Z7645 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4086 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5018,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1814,(R (R Z5746 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2764,(R Z6994 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z365 71),Z4490,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5310,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5835 u45 45),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u128 (R u126 Z3305 126) 128),Z7220,(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨Z548,(R (R (R Z4720 u53 53) u63 63) u127 127),Z548,Z548⟩,⟨(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R (R (R Z5487 u45 45) u63 63) u127 127),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2212 u41 41) u59 59),(R u61 (R Z6411 u28 28) 61),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3506,Z7443,Z3506,Z3506⟩⟩,⟨⟨Z683,Z4853,Z683,Z683⟩,⟨Z1590,(R Z5608 u107 107),Z1590,Z1590⟩,⟨Z2463,Z6811,Z2463,Z2463⟩,⟨Z3716,Z7723,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z267,Z4254,Z267,Z267⟩,⟨(R u82 Z908 82),Z5042,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u98 Z1845 98),Z5769,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2858,Z7046,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z427 65),Z4578,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z5370,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2045,(R Z5858 u53 53),Z2045,Z2045⟩,⟨Z3351,Z7262,Z3351,Z3351⟩⟩,⟨⟨Z576,Z4749,Z576,Z576⟩,⟨Z1384,(R (R (R Z5520 u29 29) u63 63) u127 127),Z1384,Z1384⟩,⟨Z2256,(R u61 Z6699 61),Z2256,Z2256⟩,⟨Z3564,(R Z7477 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),(R Z4874 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u128 Z1639 128),Z5636,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u128 Z2500 128),(R (R Z6846 u28 28) u116 116),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3793,(R (R Z7757 u28 28) u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7792 u116 116),(R u1 Z18 1)⟩,⟨Z777,Z4901,Z777,Z777⟩,⟨(R u98 Z1739 98),(R Z5677 u107 107),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2623,(R Z6891 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z320 71),Z4348,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1001 84),Z5237,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1909,(R (R Z5798 u53 53) u107 107),Z1909,Z1909⟩,⟨Z2914,(R Z7126 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z476,(R (R (R Z4646 u45 45) u63 63) u127 127),Z476,Z476⟩,⟨(R u84 Z1209 84),Z5406,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2075,(R u61 Z6031 61),Z2075,Z2075⟩,⟨Z3415,Z7325,Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z4804 u107 107),Z599,Z599⟩,⟨Z1432,(R (R Z5560 u29 29) u45 45),Z1432,Z1432⟩,⟨(R Z2292 u107 107),Z6745,(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3642,Z7614,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4014 u107 107),(R Z7838 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z801,(R Z4977 u29 29),Z801,Z801⟩,⟨Z1767,(R Z5703 u53 53),Z1767,Z1767⟩,⟨Z2671,(R Z6936 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4419 u29 29) u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1060,(R Z5278 u107 107),Z1060,Z1060⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z7175,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4690 u63 63) u127 127),Z519,Z519⟩,⟨(R u121 Z1270 121),Z5441,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2160 u34 34) u41 41) u58 58),(R u61 Z6175 61),(R (R (R Z2160 u34 34) u41 41) u58 58),(R (R (R Z2160 u34 34) u41 41) u58 58)⟩,⟨Z3452,Z7419,Z3452,Z3452⟩⟩,⟨⟨Z651,Z4833,Z651,Z651⟩,⟨(R Z1499 u125 125),(R (R Z5582 u29 29) u53 53),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6781,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3677,Z7668,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4102,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z851 65),(R (R Z5025 u53 53) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R Z5752 u63 63) u127 127),Z1818,Z1818⟩,⟨(R (R Z2770 u118 118) u125 125),Z7017,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4506,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u82 Z1108 82),(R (R Z5326 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2016 71),(R (R Z5842 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7225 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z555,(R (R Z4728 u63 63) u127 127),Z555,Z555⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5493 u63 63) u127 127),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2244,(R u61 (R Z6543 u28 28) 61),Z2244,Z2244⟩,⟨Z3522,(R Z7449 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4860 u45 45),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1602 u127 127),(R (R Z5617 u45 45) u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6815,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3757,(R Z7734 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z287,Z4292,Z287,Z287⟩,⟨(R Z938 u20 20),(R Z5047 u53 53),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1853,(R (R Z5773 u63 63) u127 127),Z1853,Z1853⟩,⟨(R Z2873 u127 127),(R Z7058 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z436,(R (R Z4588 u63 63) u127 127),Z436,Z436⟩,⟨(R u71 Z1167 71),Z5376,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,(R (R Z5862 u63 63) u127 127),Z2054,Z2054⟩,⟨Z3357,Z7275,Z3357,Z3357⟩⟩,⟨⟨Z580,(R Z4775 u107 107),Z580,Z580⟩,⟨Z1389,(R Z5529 u29 29),Z1389,Z1389⟩,⟨Z2260,Z6718,Z2260,Z2260⟩,⟨Z3570,(R Z7484 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z739 71),Z4883,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,Z5644,Z1649,Z1649⟩,⟨(R u121 Z2544 121),Z6853,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3820,(R Z7763 u28 28),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,Z7820,(R u65 Z27 65)⟩,⟨Z782,(R (R Z4936 u63 63) u127 127),Z782,Z782⟩,⟨(R u98 Z1744 98),(R Z5689 u53 53),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2655,Z6902,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4366 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z5243 u53 53),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1920,(R Z5802 u107 107),Z1920,Z1920⟩,⟨(R u121 Z2956 121),(R Z7134 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z485,Z4651,Z485,Z485⟩,⟨(R u84 Z1219 84),(R (R Z5411 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2080,(R u61 (R Z6063 u28 28) 61),Z2080,Z2080⟩,⟨Z3427,(R Z7351 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z628,Z4811,Z628,Z628⟩,⟨(R u84 Z1437 84),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2336,Z6752,Z2336,Z2336⟩,⟨Z3649,(R Z7621 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4030,(R Z7846 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z806,(R Z4987 u53 53),Z806,Z806⟩,⟨Z1787,(R (R Z5707 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2678,Z6943,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z341 7),(R Z4434 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1072,(R (R (R Z5291 u45 45) u63 63) u127 127),Z1072,Z1072⟩,⟨(R u7 Z1986 7),(R Z5825 u45 45),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u128 Z3104 128),Z7191,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z531,Z4702,Z531,Z531⟩,⟨(R u121 Z1277 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,(R (R u61 Z6227 61) u116 116),Z2166,Z2166⟩,⟨Z3471,Z7431,Z3471,Z3471⟩⟩,⟨⟨Z657,(R (R Z4837 u63 63) u127 127),Z657,Z657⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R (R Z5586 u29 29) u63 63) u127 127),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R Z2449 u107 107),Z6786,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3694,(R Z7692 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4190,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 (R u82 Z891 82) 84),(R Z5033 u45 45),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1826,(R Z5756 u107 107),Z1826,Z1826⟩,⟨(R Z2848 u53 53),Z7021,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4512 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5339 u29 29) u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5850,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,(R Z7250 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z564,Z4736,Z564,Z564⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5500,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2248,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z2248,Z2248⟩,⟨Z3531,Z7456,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z707 7),Z4865,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z5625 u45 45),Z1606,Z1606⟩,⟨(R u128 Z2486 128),Z6835,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3762,(R (R Z7739 u28 28) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4310 u63 63) u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u84 Z944 84),(R Z5052 u53 53),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1862,(R (R Z5778 u63 63) u127 127),Z1862,Z1862⟩,⟨(R Z2877 u127 127),(R Z7072 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z453,(R Z4598 u107 107),Z453,Z453⟩,⟨(R u71 Z1174 71),(R (R Z5381 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R (R Z5867 u63 63) u127 127),Z2058,Z2058⟩,⟨Z3375,Z7283,Z3375,Z3375⟩⟩,⟨⟨Z584,Z4782,Z584,Z584⟩,⟨Z1393,(R Z5536 u29 29),Z1393,Z1393⟩,⟨Z2280,Z6726,Z2280,Z2280⟩,⟨Z3606,(R Z7586 u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z746 71),Z4887,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1653 u94 94),(R (R Z5651 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2551 121),Z6866,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3825,(R Z7767 u28 28),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,Z7779,(R u1 Z6 1)⟩,⟨Z758,(R (R Z4893 u63 63) u127 127),Z758,Z758⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5665,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R (R (R Z2584 u18 18) u34 34) u49 49) u58 58),Z6874,(R (R (R (R Z2584 u18 18) u34 34) u49 49) u58 58),(R (R (R (R Z2584 u18 18) u34 34) u49 49) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z4318,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z952 84),(R (R Z5207 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1898,(R (R (R Z5785 u53 53) u63 63) u127 127),Z1898,Z1898⟩,⟨Z2897,(R Z7080 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z461,(R Z4614 u107 107),Z461,Z461⟩,⟨Z1191,(R (R Z5393 u45 45) u53 53),Z1191,Z1191⟩,⟨Z2068,(R (R Z5872 u63 63) u127 127),Z2068,Z2068⟩,⟨Z3384,Z7289,Z3384,Z3384⟩⟩,⟨⟨Z591,Z4793,Z591,Z591⟩,⟨(R u84 Z1425 84),(R Z5545 u29 29),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2285,Z6733,Z2285,Z2285⟩,⟨Z3615,(R Z7594 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3982,Z7827,(R u65 Z32 65)⟩,⟨Z790,Z4947,Z790,Z790⟩,⟨(R u98 Z1755 98),Z5695,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2661 u116 116),Z6920,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4397 u29 29),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1046 u53 53),Z5251,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z5807 u53 53) u107 107),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7156 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z492 u66 66),(R (R Z4670 u63 63) u127 127),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1224,(R Z5420 u29 29),Z1224,Z1224⟩,⟨(R u121 Z2119 121),(R (R u61 Z6095 61) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3437,Z7383,Z3437,Z3437⟩⟩,⟨⟨Z637,(R Z4823 u29 29),Z637,Z637⟩,⟨Z1485,(R (R Z5573 u29 29) u53 53),Z1485,Z1485⟩,⟨(R (R Z2346 u110 110) u125 125),Z6760,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3663,(R Z7630 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4058,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z811,(R (R Z5001 u63 63) u127 127),Z811,Z811⟩,⟨Z1797,(R (R Z5737 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2757,Z6976,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z362 71),Z4474,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1079,(R (R Z5302 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R (R (R Z5831 u45 45) u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7200 u116 116),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4716 u53 53),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R (R Z1310 u18 18) u25 25) u28 28) u30 30) u58 58),(R Z5475 u107 107),(R (R (R (R (R Z1310 u18 18) u25 25) u28 28) u30 30) u58 58),(R (R (R (R (R Z1310 u18 18) u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2196,(R u61 Z6335 61),Z2196,Z2196⟩,⟨Z3501,Z7440,Z3501,Z3501⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4847,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1582,(R Z5604 u53 53),Z1582,Z1582⟩,⟨Z2454,(R Z6791 u116 116),Z2454,Z2454⟩,⟨Z3712,Z7713,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4246,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 (R u82 Z901 82) 84),Z5039,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1837,(R (R Z5764 u45 45) u53 53),Z1837,Z1837⟩,⟨Z2854,Z7038,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z421 65),Z4562,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5360,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z5855,Z2041,Z2041⟩,⟨Z3335,(R Z7256 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z573,Z4746,Z573,Z573⟩,⟨Z1377,(R Z5511 u29 29),Z1377,Z1377⟩,⟨Z2253,(R u61 Z6675 61),Z2253,Z2253⟩,⟨Z3547,Z7470,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R Z4870 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5633,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u128 Z2497 128),(R Z6843 u28 28),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3780,(R (R Z7752 u28 28) u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,Z7788,(R u1 Z15 1)⟩,⟨Z774,(R (R Z4897 u63 63) u127 127),Z774,Z774⟩,⟨(R u65 Z1701 65),(R (R Z5671 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z6879 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),(R Z4334 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z5224 u29 29),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1903,(R (R Z5793 u45 45) u107 107),Z1903,Z1903⟩,⟨(R (R Z2904 u54 54) u64 64),Z7114,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z470,(R Z4630 u45 45),Z470,Z470⟩,⟨(R Z1203 u20 20),(R (R Z5402 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2072,(R u61 Z6015 61),Z2072,Z2072⟩,⟨Z3390,Z7298,Z3390,Z3390⟩⟩,⟨⟨Z596,(R (R Z4798 u63 63) u127 127),Z596,Z596⟩,⟨(R u84 Z1429 84),(R (R Z5557 u29 29) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2289 u107 107),Z6742,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3619,(R Z7603 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3996 u29 29),Z7831,(R u1 Z37 1)⟩,⟨Z798,Z4956,Z798,Z798⟩,⟨(R u98 (R Z1763 u66 66) 98),Z5700,(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2667,Z6927,Z2667,Z2667⟩⟩,⟨⟨Z334,(R Z4414 u29 29),Z334,Z334⟩,⟨Z1054,(R Z5268 u107 107),Z1054,Z1054⟩,⟨Z1954,(R (R (R (R Z5813 u53 53) u63 63) u107 107) u127 127),Z1954,Z1954⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7168 u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z514,Z4682,Z514,Z514⟩,⟨Z1232,Z5436,Z1232,Z1232⟩,⟨Z2136,(R u61 (R Z6131 u28 28) 61),Z2136,Z2136⟩,⟨Z3445,(R Z7395 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z646,(R Z4830 u45 45),Z646,Z646⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5577 u29 29) u53 53),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2408,Z6764,Z2408,Z2408⟩,⟨Z3672,(R Z7648 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4094,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5019,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1815 u107 107),(R (R (R Z5749 u53 53) u63 63) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6997 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4494,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R Z5311 u63 63) u127 127),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R (R (R Z5836 u45 45) u63 63) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7222,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨Z550,Z4722,Z550,Z550⟩,⟨(R u82 Z1316 82),Z5488,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z2213 u41 41) u59 59),(R u61 Z6507 61),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3517,(R Z7444 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z689,Z4857,Z689,Z689⟩,⟨Z1591,(R Z5609 u45 45),Z1591,Z1591⟩,⟨Z2472,Z6812,Z2472,Z2472⟩,⟨Z3750,(R Z7725 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z268,Z4266,Z268,Z268⟩,⟨(R u82 (R Z915 u66 66) 82),Z5044,(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,⟨(R u98 Z1846 98),(R Z5770 u53 53),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2863,Z7049,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R (R Z5372 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,(R (R (R Z5859 u53 53) u63 63) u127 127),Z2047,Z2047⟩,⟨Z3352,(R Z7263 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z577,(R (R Z4750 u63 63) u127 127),Z577,Z577⟩,⟨Z1385,(R Z5522 u29 29),Z1385,Z1385⟩,⟨Z2257,Z6714,Z2257,Z2257⟩,⟨Z3566,(R Z7481 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R (R Z5637 u63 63) u127 127),Z1640,Z1640⟩,⟨(R Z2502 u110 110),(R Z6847 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3795,(R Z7759 u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7796 u116 116),(R u65 Z24 65)⟩,⟨Z778,(R (R Z4902 u63 63) u127 127),Z778,Z778⟩,⟨(R u98 Z1740 98),(R Z5678 u107 107),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2632,Z6892,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z4350,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1002 84),(R Z5238 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1911,(R Z5799 u107 107),Z1911,Z1911⟩,⟨(R u128 Z2924 128),(R Z7130 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z478,(R (R (R Z4647 u45 45) u63 63) u127 127),Z478,Z478⟩,⟨Z1212,(R (R Z5407 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2077,(R u61 Z6039 61),Z2077,Z2077⟩,⟨Z3422,Z7329,Z3422,Z3422⟩⟩,⟨⟨(R Z621 u45 45),Z4807,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1433,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1433,Z1433⟩,⟨(R Z2293 u107 107),(R Z6746 u116 116),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3644,Z7615,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4018 u45 45),Z7843,(R u7 (R u1 Z99 1) 7)⟩,⟨Z802,(R (R (R Z4978 u29 29) u63 63) u127 127),Z802,Z802⟩,⟨Z1770,(R (R (R Z5704 u53 53) u63 63) u127 127),Z1770,Z1770⟩,⟨Z2672,Z6937,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4420 u29 29) u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1064,(R Z5283 u107 107),Z1064,Z1064⟩,⟨Z1977,(R (R (R Z5822 u45 45) u63 63) u127 127),Z1977,Z1977⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7181,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z520,(R (R Z4691 u63 63) u127 127),Z520,Z520⟩,⟨(R u121 Z1271 121),(R (R Z5442 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2161 u34 34) u41 41) u46 46) u58 58),(R u61 (R Z6195 u28 28) 61),(R (R (R (R Z2161 u34 34) u41 41) u46 46) u58 58),(R (R (R (R Z2161 u34 34) u41 41) u46 46) u58 58)⟩,⟨Z3454,Z7420,Z3454,Z3454⟩⟩,⟨⟨Z652,(R Z4834 u53 53),Z652,Z652⟩,⟨Z1553,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),Z1553,Z1553⟩,⟨Z2429,Z6782,Z2429,Z2429⟩,⟨Z3689,(R Z7680 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4114,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u65 Z853 65),(R Z5027 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R (R Z5753 u45 45) u107 107),Z1823,Z1823⟩,⟨(R Z2771 u125 125),Z7018,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4509 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u82 Z1114 82),(R Z5329 u29 29),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2018 71),(R Z5843 u53 53),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z7228 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z557,(R (R Z4730 u63 63) u127 127),Z557,Z557⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨Z2245,(R u61 (R Z6551 u28 28) 61),Z2245,Z2245⟩,⟨Z3524,(R Z7450 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4861,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1603 u127 127),(R (R Z5621 u53 53) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2479 u64 64),(R Z6816 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3759,(R Z7736 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z288,Z4303,Z288,Z288⟩,⟨(R Z940 u20 20),Z5048,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u98 Z1855 98),Z5774,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2874,Z7059,Z2874,Z2874⟩⟩,⟨⟨Z440,(R (R Z4590 u45 45) u107 107),Z440,Z440⟩,⟨(R u71 Z1169 71),Z5377,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2055,(R Z5863 u53 53),Z2055,Z2055⟩,⟨Z3359,(R Z7276 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z581,Z4777,Z581,Z581⟩,⟨Z1390,(R Z5530 u29 29),Z1390,Z1390⟩,⟨Z2261,Z6720,Z2261,Z2261⟩,⟨Z3572,Z7485,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z740 71),Z4884,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u128 Z1650 128),(R (R Z5646 u63 63) u127 127),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u121 Z2547 121),(R Z6854 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3821,(R (R Z7764 u28 28) u116 116),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3895,(R Z7821 u116 116),(R u65 Z28 65)⟩,⟨Z783,Z4937,Z783,Z783⟩,⟨(R u98 Z1746 98),Z5691,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2656,Z6904,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),(R Z4374 u29 29),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5245,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1922,(R (R Z5803 u53 53) u107 107),Z1922,Z1922⟩,⟨(R u121 Z2957 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z487 u66 66),Z4654,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u84 Z1220 84),(R (R (R Z5414 u53 53) u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2081,(R u61 Z6067 61),Z2081,Z2081⟩,⟨Z3428,(R Z7358 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z629,(R (R Z4812 u63 63) u127 127),Z629,Z629⟩,⟨(R u84 Z1438 84),(R Z5566 u29 29),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2339,Z6753,Z2339,Z2339⟩,⟨Z3651,Z7624,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4038,(R Z7849 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z807,Z4988,Z807,Z807⟩,⟨Z1788,(R (R Z5716 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2680,(R Z6944 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z342 7),Z4450,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1073,Z5295,Z1073,Z1073⟩,⟨(R u7 Z1987 7),(R Z5826 u45 45),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3107,(R Z7192 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z540,(R (R Z4705 u63 63) u127 127),Z540,Z540⟩,⟨(R u121 Z1279 121),(R Z5464 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u98 Z2171 98),(R u61 Z6299 61),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3472,(R Z7432 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z663,Z4838,Z663,Z663⟩,⟨(R Z1578 u63 63),Z5588,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6787,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3696,(R Z7693 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4206,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 (R u82 Z892 82) 84),(R (R (R Z5035 u45 45) u63 63) u127 127),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1827,(R (R Z5757 u53 53) u107 107),Z1827,Z1827⟩,⟨(R (R Z2849 u53 53) u63 63),Z7023,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4518 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z5346,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R (R Z5851 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R Z7252 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z569 u28 28),Z4739,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5502 u63 63) u127 127),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2249,(R u61 Z6599 61),Z2249,Z2249⟩,⟨Z3533,Z7457,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z710 7),Z4866,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R (R Z5628 u45 45) u53 53),Z1614,Z1614⟩,⟨Z2487,(R Z6837 u116 116),Z2487,Z2487⟩,⟨Z3763,(R Z7740 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4311 u63 63) u127 127),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u84 Z945 84),(R (R (R Z5053 u53 53) u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1869 u116 116),Z5780,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2878,Z7073,Z2878,Z2878⟩⟩,⟨⟨Z456,(R Z4599 u107 107),Z456,Z456⟩,⟨(R u71 Z1175 71),(R Z5383 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,(R (R Z5868 u63 63) u127 127),Z2059,Z2059⟩,⟨Z3376,Z7284,Z3376,Z3376⟩⟩,⟨⟨Z585,(R (R Z4783 u63 63) u127 127),Z585,Z585⟩,⟨Z1421,(R Z5537 u29 29),Z1421,Z1421⟩,⟨Z2281,Z6727,Z2281,Z2281⟩,⟨Z3610,(R Z7588 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4888 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R (R Z5652 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R Z6867 u116 116),Z2556,Z2556⟩,⟨Z3827,(R (R Z7768 u28 28) u116 116),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R Z7780 u116 116),(R u1 Z7 1)⟩,⟨Z764,(R Z4894 u53 53),Z764,Z764⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5668 u53 53),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R (R (R (R Z2585 u18 18) u34 34) u49 49) u54 54) u58 58),Z6875,(R (R (R (R (R Z2585 u18 18) u34 34) u49 49) u54 54) u58 58),(R (R (R (R (R Z2585 u18 18) u34 34) u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z4322,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z958,(R Z5208 u29 29),Z958,Z958⟩,⟨Z1899,Z5786,Z1899,Z1899⟩,⟨(R (R Z2899 u54 54) u64 64),Z7100,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z462,(R (R (R Z4618 u63 63) u107 107) u127 127),Z462,Z462⟩,⟨Z1196,(R Z5394 u45 45),Z1196,Z1196⟩,⟨Z2069,(R u61 Z5963 61),Z2069,Z2069⟩,⟨Z3385,(R Z7290 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z593,Z4794,Z593,Z593⟩,⟨Z1426,(R Z5548 u29 29),Z1426,Z1426⟩,⟨Z2286,Z6735,Z2286,Z2286⟩,⟨Z3616,(R (R Z7595 u28 28) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3986,(R Z7828 u116 116),(R u65 Z33 65)⟩,⟨Z795,Z4949,Z795,Z795⟩,⟨(R u98 (R Z1760 u66 66) 98),Z5696,(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨(R Z2662 u116 116),(R Z6922 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4400 u29 29),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5257 u63 63) u127 127),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5808 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),(R Z7161 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R (R Z4671 u63 63) u127 127),Z493,Z493⟩,⟨(R u84 Z1225 84),(R Z5425 u29 29),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),(R u61 Z6099 61),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3439,(R Z7390 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z638,(R (R (R Z4825 u29 29) u63 63) u127 127),Z638,Z638⟩,⟨Z1487,(R Z5574 u29 29),Z1487,Z1487⟩,⟨(R Z2347 u125 125),Z6761,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3665,Z7631,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z163,Z4062,Z163,Z163⟩,⟨(R u1 Z823 1),Z5015,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,(R (R Z5742 u63 63) u127 127),Z1803,Z1803⟩,⟨Z2758,Z6985,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z363 71),(R Z4478 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z5306 u63 63) u127 127),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R (R Z5832 u45 45) u53 53),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 (R u126 Z3303 126) 128),Z7201,(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨Z546,(R (R (R Z4717 u53 53) u63 63) u127 127),Z546,Z546⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5479 u107 107),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2198,(R (R u61 Z6343 61) u116 116),Z2198,Z2198⟩,⟨Z3503,Z7441,Z3503,Z3503⟩⟩,⟨⟨Z679,(R (R Z4848 u63 63) u127 127),Z679,Z679⟩,⟨Z1584,Z5606,Z1584,Z1584⟩,⟨Z2459,Z6792,Z2459,Z2459⟩,⟨Z3713,Z7714,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4250 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 (R u82 Z903 82) 84),Z5040,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1838,(R (R (R Z5767 u45 45) u63 63) u127 127),Z1838,Z1838⟩,⟨Z2855,Z7040,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z422 65),Z4566,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5361,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,(R (R Z5856 u63 63) u127 127),Z2042,Z2042⟩,⟨Z3337,Z7258,Z3337,Z3337⟩⟩,⟨⟨Z574,(R Z4747 u53 53),Z574,Z574⟩,⟨Z1379,(R (R Z5512 u29 29) u107 107),Z1379,Z1379⟩,⟨Z2254,(R (R u61 Z6683 61) u116 116),Z2254,Z2254⟩,⟨Z3550,(R Z7472 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z4871 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R Z5634 u53 53),Z1637,Z1637⟩,⟨Z2498,(R Z6844 u28 28),Z2498,Z2498⟩,⟨Z3782,(R Z7753 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R Z7789 u116 116),(R u1 Z16 1)⟩,⟨Z775,(R Z4899 u53 53),Z775,Z775⟩,⟨(R u65 Z1703 65),(R Z5673 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6880,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z318 71),Z4342,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z5233 u29 29),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1905,(R (R (R (R Z5795 u45 45) u63 63) u107 107) u127 127),Z1905,Z1905⟩,⟨(R u128 Z2912 128),(R Z7118 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z472,(R Z4642 u45 45),Z472,Z472⟩,⟨(R Z1205 u20 20),Z5403,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2073,(R u61 Z6019 61),Z2073,Z2073⟩,⟨Z3412,Z7303,Z3412,Z3412⟩⟩,⟨⟨Z597,(R Z4799 u29 29),Z597,Z597⟩,⟨Z1430,(R (R (R (R Z5558 u29 29) u63 63) u107 107) u127 127),Z1430,Z1430⟩,⟨(R Z2290 u107 107),Z6743,(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3620,Z7604,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4002,Z7834,(R u1 Z40 1)⟩,⟨Z799,Z4960,Z799,Z799⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R Z5701 u63 63) u127 127),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2668,Z6928,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4417 u29 29) u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1056,Z5275,Z1056,Z1056⟩,⟨(R u98 Z1957 98),(R Z5814 u107 107),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3071,(R Z7170 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z515,Z4686,Z515,Z515⟩,⟨(R u121 Z1265 121),Z5437,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R Z2157 u34 34) u41 41) u46 46) u58 58),(R u61 Z6143 61),(R (R (R (R Z2157 u34 34) u41 41) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u41 41) u46 46) u58 58)⟩,⟨Z3446,(R Z7413 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z647,Z4831,Z647,Z647⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5579 u29 29),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2425 u45 45) u63 63),Z6774,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3674,(R (R Z7650 u28 28) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z185,Z4098,Z185,Z185⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z5020 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1816 u107 107),Z5750,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6999 u28 28) u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4498 u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u82 Z1103 82),(R (R Z5312 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2012 71),(R (R (R Z5837 u45 45) u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 (R Z3315 u127 127) 128),Z7223,(R u128 (R Z3315 u127 127) 128),(R u128 (R Z3315 u127 127) 128)⟩⟩,⟨⟨Z551,(R (R Z4726 u63 63) u127 127),Z551,Z551⟩,⟨(R u82 Z1322 82),Z5489,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2242,(R u61 Z6511 61),Z2242,Z2242⟩,⟨Z3519,(R Z7446 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4858 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1600,Z5615,Z1600,Z1600⟩,⟨(R (R Z2475 u46 46) u64 64),Z6813,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3754,(R Z7728 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z269,Z4274,Z269,Z269⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨(R u98 Z1848 98),Z5771,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2864,Z7050,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4586 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R Z5373 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z5860,Z2052,Z2052⟩,⟨Z3353,Z7273,Z3353,Z3353⟩⟩,⟨⟨Z578,Z4772,Z578,Z578⟩,⟨Z1386,(R (R Z5523 u29 29) u107 107),Z1386,Z1386⟩,⟨Z2258,Z6715,Z2258,Z2258⟩,⟨Z3568,Z7482,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z733 71),(R Z4880 u45 45),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u128 Z1641 128),(R Z5639 u53 53),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u121 Z2535 121),Z6849,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3799,(R Z7760 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,Z7818,(R u65 Z25 65)⟩,⟨Z779,(R (R Z4903 u63 63) u127 127),Z779,Z779⟩,⟨(R u98 Z1741 98),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2651,Z6897,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z4358,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1004 84),(R Z5239 u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1914,(R Z5800 u107 107),Z1914,Z1914⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7132 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z479,(R (R (R Z4648 u45 45) u63 63) u127 127),Z479,Z479⟩,⟨(R u84 Z1213 84),Z5409,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2078,(R u61 Z6043 61),Z2078,Z2078⟩,⟨Z3424,Z7338,Z3424,Z3424⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4808,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1434 84),(R (R Z5563 u29 29) u45 45),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2294,Z6749,Z2294,Z2294⟩,⟨Z3645,(R Z7616 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4022,(R Z7844 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z803,Z4985,Z803,Z803⟩,⟨Z1773,Z5705,Z1773,Z1773⟩,⟨Z2674,Z6939,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z339 7),Z4422,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1067,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1067,Z1067⟩,⟨(R u7 Z1981 7),(R Z5823 u45 45),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7189,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z522,(R (R Z4692 u63 63) u127 127),Z522,Z522⟩,⟨(R u121 Z1274 121),Z5447,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R u61 Z6207 61),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨Z3455,(R Z7421 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z653,Z4835,Z653,Z653⟩,⟨Z1559,(R Z5584 u29 29),Z1559,Z1559⟩,⟨Z2431,(R Z6783 u28 28),Z2431,Z2431⟩,⟨Z3691,(R Z7683 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4118 u63 63) u127 127),Z194,Z194⟩,⟨(R u65 Z854 65),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,(R Z5754 u107 107),Z1824,Z1824⟩,⟨Z2825,Z7019,Z2825,Z2825⟩⟩,⟨⟨Z386,(R (R Z4510 u63 63) u127 127),Z386,Z386⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5334 u29 29),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z5846 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3320,Z7244,Z3320,Z3320⟩⟩,⟨⟨Z559,(R (R Z4731 u63 63) u127 127),Z559,Z559⟩,⟨Z1358,Z5496,Z1358,Z1358⟩,⟨Z2246,(R u61 (R Z6555 u28 28) 61),Z2246,Z2246⟩,⟨Z3528,(R (R Z7451 u28 28) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4862,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1604 u127 127),(R Z5623 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6829 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3760,(R Z7737 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z289,Z4306,Z289,Z289⟩,⟨(R Z942 u20 20),Z5049,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u98 Z1857 98),Z5776,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2875 u127 127),Z7064,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z446,(R (R Z4591 u45 45) u107 107),Z446,Z446⟩,⟨(R u71 Z1171 71),Z5379,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2056,(R (R (R Z5865 u53 53) u63 63) u127 127),Z2056,Z2056⟩,⟨Z3372,Z7277,Z3372,Z3372⟩⟩,⟨⟨Z582,Z4778,Z582,Z582⟩,⟨Z1391,(R (R (R Z5531 u29 29) u63 63) u127 127),Z1391,Z1391⟩,⟨Z2262,(R Z6721 u28 28),Z2262,Z2262⟩,⟨Z3575,(R Z7486 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z742 71),(R Z4885 u53 53),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u128 Z1651 128),(R (R (R Z5649 u53 53) u63 63) u127 127),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u121 Z2548 121),Z6864,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3823,(R Z7765 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3939 u107 107),Z7823,(R u65 Z29 65)⟩,⟨Z785,Z4939,Z785,Z785⟩,⟨(R u98 Z1749 98),(R (R Z5692 u63 63) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2657,(R Z6907 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),(R Z4382 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5246 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1923,(R Z5804 u107 107),Z1923,Z1923⟩,⟨(R u121 Z2961 121),Z7153,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u66 66),Z4662,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u84 Z1221 84),Z5415,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2082,(R u61 Z6075 61),Z2082,Z2082⟩,⟨Z3430,(R (R Z7360 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z631,(R Z4815 u29 29),Z631,Z631⟩,⟨(R u84 Z1440 84),(R Z5569 u29 29),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6754 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3654,(R Z7625 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R Z7851 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z808,Z4989,Z808,Z808⟩,⟨Z1791,(R Z5723 u107 107),Z1791,Z1791⟩,⟨Z2683,Z6964,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z343 7),Z4462,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1074,Z5296,Z1074,Z1074⟩,⟨(R u7 Z1990 7),(R (R (R Z5827 u45 45) u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u128 Z3116 128),Z7195,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4706 u63 63) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1280 121),Z5471,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u98 Z2177 98),(R u61 (R Z6311 u28 28) 61),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3475,(R Z7434 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4839,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5589 u107 107),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R Z2451 u127 127),Z6788,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3707,(R Z7694 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4214,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 (R u82 Z894 82) 84),Z5036,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1828,(R Z5758 u107 107),Z1828,Z1828⟩,⟨(R Z2850 u63 63),(R Z7029 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4546,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z5349,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2024,(R (R Z5852 u63 63) u127 127),Z2024,Z2024⟩,⟨Z3327,(R Z7253 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z570 u28 28),Z4741,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1373,Z5506,Z1373,Z1373⟩,⟨Z2250,(R u61 Z6639 61),Z2250,Z2250⟩,⟨Z3534,Z7458,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4867 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5629 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u128 Z2488 128),(R Z6839 u28 28),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3764,(R Z7749 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4312 u63 63) u127 127),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u84 Z947 84),Z5054,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨Z2884,Z7075,Z2884,Z2884⟩⟩,⟨⟨Z457,(R Z4602 u107 107),Z457,Z457⟩,⟨Z1177,(R Z5387 u107 107),Z1177,Z1177⟩,⟨Z2061,(R Z5869 u53 53),Z2061,Z2061⟩,⟨Z3378,(R Z7285 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z587,Z4784,Z587,Z587⟩,⟨(R u84 Z1422 84),(R Z5539 u29 29),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2282,(R Z6729 u116 116),Z2282,Z2282⟩,⟨Z3611,(R Z7590 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),Z4889,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1680 u34 34) u41 41) u49 49),Z5661,(R (R (R Z1680 u34 34) u41 41) u49 49),(R (R (R Z1680 u34 34) u41 41) u49 49)⟩,⟨Z2560,Z6869,Z2560,Z2560⟩,⟨Z3828,Z7776,Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38019 ok38019)
