import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s33887 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424565) (lf 111063023288394) (lf 155653)) (node (lf 4228112411) (lf 8412724187497681911832) (lf 4228112411) (lf 4228112411)) (node (lf 103916399648939) (lf 981894682815037504) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769417) (lf 6272586616372495335436) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (node (lf 55528894341157) (lf 1053954473460334620) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 1026943874973335648) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 720657311219318804) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 12013707411) (lf 109963646132296) (lf 12013707411) (lf 12013707411)) (node (lf 26941055131685) (lf 1053965469650518060) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 12349390886) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207851638955) (lf 7674737329858134196246) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 101715094446217) (lf 1053928084912439320) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607889) (lf 9150620987438333214772) (lf 132504104607889) (lf 132504104607889)) (node (lf 6375989319) (lf 720650714149552136) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 7674737335355692335136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3195205) (lf 936856481612562500) (lf 1597575)) (node (lf 1318945) (lf 7084324429206577840156) (lf 1318945) (lf 1318945)) (node (lf 12953559213) (lf 8855446067257749012544) (lf 12953559213) (lf 12953559213)) (node (lf 15101272217) (lf 738667311682322444) (lf 15101272217) (lf 15101272217))) (node (node (lf 918828891648401540) (lf 1008889885857349643) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125906229502117) (lf 9150611967044938924060) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571876035) (lf 8855464099248444571744) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 882786897804951572) (lf 15369789635) (lf 15369789635))) (node (node (lf 99516339658901) (lf 1116998269764829248) (lf 99516339658901) (lf 99516339658901)) (node (lf 846773498580123812) (lf 8855256909476329340980) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12175202411205714526218) (lf 6493884492663606050824) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175194319) (lf 7453223280784909303834) (lf 16175194319) (lf 16175194319))) (node (node (lf 102815008792731) (lf 7379508360984463310872) (lf 102815008792731) (lf 102815008792731)) (node (lf 169328347742228) (lf 1117012566570106934) (lf 169328347742228) (lf 169328347742228)) (node (lf 62127843434569) (lf 7674611221371986198536) (lf 62127843434569) (lf 62127843434569)) (node (lf 3244303) (lf 7969885242734605287460) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 999917871512141912) (lf 13221568645)) (node (lf 123705863938201) (lf 8486313007608072929308) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691372703) (lf 1035947774485250120) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853197) (lf 891813890684928012) (lf 14832853197) (lf 14832853197))) (node (node (lf 1433759) (lf 810742494416699403) (lf 1433759) (lf 1433759)) (node (lf 11879637157) (lf 8264961094718503436332) (lf 11879637157) (lf 11879637157)) (node (lf 12027628456416746422278) (lf 9150666050922397696102) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369781412) (lf 8191048005539336503318) (lf 15369781412) (lf 15369781412))) (node (node (lf 10268893331) (lf 1026943869403299936) (lf 10268893331) (lf 10268893331)) (node (lf 11879702695) (lf 1053947878001082420) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 666607518621007880) (lf 1679437) (lf 1679437)) (node (lf 1657386792661942320) (lf 101165405372442) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 15944730714125) (lf 119859250921496) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015777091763) (lf 1026930678686318664) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579145) (lf 7674728314962298044424) (lf 132505178579145) (lf 132505178579145)) (node (lf 3195163) (lf 7305703380186586021930) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 2885984291) (lf 1116994972639232028) (lf 2885984291) (lf 2885984291)) (node (lf 175926222913568) (lf 1026940575498928204) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321375) (lf 1071933684510949388) (lf 15101321375) (lf 15101321375))) (node (node (lf 10805715085) (lf 102266661404683) (lf 10805715085) (lf 10805715085)) (node (lf 10994466657705893576714) (lf 8265042159511796252716) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729259987013) (lf 9396092940) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008761233574) (lf 765694407004733462) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 48930482233365) (lf 128658296324107) (lf 48930482233365) (lf 48930482233365)) (node (lf 11216124826914795126800) (lf 1026940573888315444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724033677) (lf 5903651732698609958920) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039992) (lf 747685506053357600) (lf 2039992) (lf 2039992))) (node (node (lf 121506840682645) (lf 981894680130682904) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115288719513) (lf 136354073100408) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832672917) (lf 1071931485487693832) (lf 14832672917) (lf 14832672917)) (node (lf 3260711) (lf 7969885249331675054128) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 882809987549134910) (lf 286731)) (node (lf 6375858207) (lf 9150593950447406153752) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 1053954475876253760) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987383320) (lf 693631315408535564) (lf 12691900407449987383320) (lf 12691900407449987383320))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773348923200854310916) (lf 1026940572277702684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 1035953273251348580) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 738671709728833556) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 801725406134829203) (lf 125356808634379) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1351106279510458404) (lf 8855464070661142249516) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 110514274869385) (lf 12349472816) (lf 110514274869385) (lf 110514274869385)) (node (lf 129207784521898) (lf 8781541974282720559126) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 119309428072601) (lf 837764098891808792) (lf 119309428072601) (lf 119309428072601)) (node (lf 12148170915) (lf 1026922981836488758) (lf 12148170915) (lf 12148170915)) (node (lf 14027448519) (lf 828752500516749320) (lf 14027448519) (lf 14027448519)) (node (lf 3514795) (lf 7969930276531855818784) (lf 3514795) (lf 3514795)))) (node (node (node (lf 873787397950718084) (lf 3260743) (lf 7969903275824812474438) (lf 873787397950718084)) (node (lf 53328528777241) (lf 8412490002516081475612) (lf 53328528777241) (lf 53328528777241)) (node (lf 12684992669) (lf 8855464081656258527296) (lf 12684992669) (lf 12684992669)) (node (lf 136904298930329) (lf 747674510937079820) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 253969) (lf 1080947482513244184) (lf 253969) (lf 253969)) (node (lf 1368103) (lf 1080992563899269148) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 9150621011627589025888) (lf 13758963909) (lf 13758963909)) (node (lf 15504007331) (lf 891794097059708948) (lf 15504007331) (lf 15504007331))) (node (node (lf 12147957909) (lf 119860189790219) (lf 12147957909) (lf 12147957909)) (node (lf 846773498580074636) (lf 119859251150900) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410282221763) (lf 7453115184498247565320) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994799) (lf 828755800259641370) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073885339) (lf 8412526029114077249560) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 8855464076158700388406) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418129) (lf 792708308187611144) (lf 62127843418129) (lf 62127843418129)) (node (lf 3178773) (lf 972878685722574886) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 106113677861009) (lf 7084369465202851627036) (lf 106113677861009) (lf 106113677861009)) (node (lf 105015911309487) (lf 8412724213885960978504) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101304989) (lf 7305766414088694906892) (lf 15101304989) (lf 15101304989))) (node (node (lf 1187857) (lf 918828887084204043) (lf 1187857) (lf 1187857)) (node (lf 12416508041) (lf 119859251085356) (lf 12416508041) (lf 12416508041)) (node (lf 13490512067) (lf 12349145096) (lf 13490512067) (lf 13490512067)) (node (lf 61029942616135) (lf 7674566193072293806102) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10671546515) (lf 128657893621771) (lf 10671546515) (lf 10671546515)) (node (lf 12819226795) (lf 8265042163909842763828) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 6124994647185017716744) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175186096) (lf 7453376403172240179226) (lf 16175186096) (lf 16175186096))) (node (node (lf 1279038238836817932) (lf 128655343943704) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 101717107859607) (lf 1117002671233892424) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353737) (lf 7453376393276635529224) (lf 132506252353737) (lf 132506252353737)) (node (lf 3440925) (lf 7674737340853250474026) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205143287027277830) (lf 3441009) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12013838499) (lf 8486367050803601473564) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 8412724216084984234060) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070927) (lf 7305586274501646270484) (lf 14967070927) (lf 14967070927))) (node (node (lf 11879456905) (lf 119858847449099) (lf 11879456905) (lf 11879456905)) (node (lf 102815948431523) (lf 8486421102795223040044) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453641) (lf 114359276273686) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 891813891356016662) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10330573015638421438472) (lf 131957099724811) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953460911) (lf 1117012566435889204) (lf 12953460911) (lf 12953460911)) (node (lf 936861435992506508) (lf 7453178234893030866952) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040845503) (lf 765699904562872352) (lf 16040845503) (lf 16040845503))) (node (node (lf 121506572181645) (lf 8855337958876459368472) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526453) (lf 1080987068354396256) (lf 12953526453) (lf 12953526453)) (node (lf 14765555860) (lf 7674512144379207122956) (lf 14765555860) (lf 14765555860)) (node (lf 3244331) (lf 909831590682116158) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 909831585313407038) (lf 548899)) (node (lf 14966595743) (lf 9150611964845915668504) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844155546) (lf 1026940574693621824) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1777817) (lf 6493974566855176880140) (lf 1777817) (lf 1777817))) (node (node (lf 112710479126669) (lf 774702707851493400) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905692565667) (lf 8412724189696705167388) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 128658297274470) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 765693307493105684) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 83417800140907063963435012) (lf 136351925198968) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318390292645) (lf 9150620983040286703660) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 1507432) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503521126143398363182) (lf 972859989864153110) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7969822186296669536392) (lf 8264916047727113371672) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282388627) (lf 1053947878135300150) (lf 12282388627) (lf 12282388627)) (node (lf 14966972619) (lf 828753600028393480) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 7305658340891777351716) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 936857581124190278) (lf 4630585349)) (node (lf 87045020344130017658339344) (lf 9150359765465805717532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356211743) (lf 9150620994035402981440) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245001371) (lf 7010528436916257636364) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81605370723245044590002182) (lf 810733698323546123) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10847144912192639614982) (lf 7527082324569524437036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907571875973) (lf 1053968771943546980) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 936830093333495828) (lf 1876069) (lf 1876069))) (node (node (lf 12147925125) (lf 1117004865827602443) (lf 12147925125) (lf 12147925125)) (node (lf 7449485359) (lf 128655344173108) (lf 7449485359) (lf 7449485359)) (node (lf 129206509461699) (lf 6051198663690790535176) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040911023) (lf 7674611231267590848538) (lf 16040911023) (lf 16040911023))) (node (node (lf 837756402579759250) (lf 9150395792063801491480) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828761849185206420) (lf 900825491073204288) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 62128917192721) (lf 909828288926007304) (lf 62128917192721) (lf 62128917192721)) (node (lf 3211543) (lf 7453376409769309945894) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 7084274890716363292816) (lf 864793393506025500) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819325087) (lf 1053967670552854600) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 7674737324360576057356) (lf 1826911) (lf 1826911))) (node (node (lf 5435957261) (lf 1008900880973791243) (lf 5435957261) (lf 5435957261)) (node (lf 12416589961) (lf 1116994973712973868) (lf 12416589961) (lf 12416589961)) (node (lf 15503794375) (lf 81373255860236) (lf 15503794375) (lf 15503794375)) (node (lf 1612349146718330950) (lf 6493992586751244533782) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 1253401) (lf 1035953267681312868) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 981896881033019444) (lf 16040583343) (lf 16040583343)) (node (lf 1495237412451287052) (lf 7231799291609604079624) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 6493992592248802672672) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638235) (lf 981890282084106264) (lf 103914654638235) (lf 103914654638235)) (node (lf 855785096552530086) (lf 128656552181836) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8855446076609906966728) (lf 891787499989942280) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3211553) (lf 909820590197129258) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13490069641) (lf 3539313) (lf 13490069641) (lf 13490069641)) (node (lf 15235080355) (lf 981894680399118364) (lf 15235080355) (lf 15235080355)) (node (lf 106115288670369) (lf 8855464088253328293964) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 6272586620770541846548) (lf 1843297) (lf 1843297))) (node (node (lf 14027202705) (lf 1035926877187244039) (lf 14027202705) (lf 14027202705)) (node (lf 129205167055019) (lf 1008926174841929772) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933703852101) (lf 90170691190816) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755017) (lf 101165136936982) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 119307280507029) (lf 6346382606463792283672) (lf 119307280507029) (lf 119307280507029)) (node (lf 11879686289) (lf 8855446060660679245876) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 6272613635771236352008) (lf 1695823) (lf 1695823)) (node (lf 15973728446) (lf 909828290536620064) (lf 15973728446) (lf 15973728446))) (node (node (lf 8117414157133615939724) (lf 1053954473191899160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526425) (lf 1080989267377651812) (lf 12953526425) (lf 12953526425)) (node (lf 14564253847) (lf 6493929530858903093260) (lf 14564253847) (lf 14564253847)) (node (lf 3457325) (lf 936856486981271620) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 7969885260326791331908) (lf 1335429)) (node (lf 12819095703) (lf 1080992563630833688) (lf 12819095703) (lf 12819095703)) (node (lf 12685107381) (lf 1117012567241195584) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 7674566187574735667212) (lf 16711885001) (lf 16711885001))) (node (node (lf 112711552835717) (lf 918817895927611416) (lf 112711552835717) (lf 112711552835717)) (node (lf 15369347237) (lf 9150593952646429409308) (lf 15369347237) (lf 15369347237)) (node (lf 55530505150469) (lf 136355147104376) (lf 55530505150469) (lf 55530505150469)) (node (lf 1013431976446263456) (lf 936849887495585812) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 99516339626131) (lf 1026926274868150283) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915460059277) (lf 981884786404933684) (lf 103915460059277) (lf 103915460059277)) (node (lf 972888033719779464) (lf 5682227753418909384712) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192090831) (lf 828750302701420570) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10404098780955983101962) (lf 8855211858086892765208) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1482805) (lf 1008926175513018422) (lf 1482805) (lf 1482805)) (node (lf 16040845519) (lf 747672311913824264) (lf 16040845519) (lf 16040845519)) (node (lf 3244301) (lf 882806693040783396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 1071965570348154950) (lf 4630683653)) (node (lf 106113677910169) (lf 7527082315773431414812) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691405487) (lf 981896882375196744) (lf 106115691405487) (lf 106115691405487)) (node (lf 120960977551514) (lf 765688909446594572) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 1695889) (lf 1026906483658555403) (lf 1695889) (lf 1695889)) (node (lf 12282355879) (lf 8486313016404165951532) (lf 12282355879) (lf 12282355879)) (node (lf 15369543813) (lf 1117021365750136932) (lf 15369543813) (lf 15369543813)) (node (lf 195719848296484) (lf 6272586621870053474326) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 10256524826167014998022) (lf 125358956118027) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228243495) (lf 981890283963154484) (lf 4228243495) (lf 4228243495)) (node (lf 1053955576194228418) (lf 828743704423596040) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129856716849) (lf 7453277323980437848090) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 981886983952621714) (lf 1053942378563813400) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638307581975) (lf 128655746875456) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178595533) (lf 7305766411889671651336) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326231) (lf 8781541983078813581350) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (node (lf 8265006124671624741008) (lf 1008908581582143516) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1581121) (lf 9150620998433449492552) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 7969903243938975268876) (lf 15101321435) (lf 15101321435))) (node (node (lf 3288604689) (lf 128654403534859) (lf 3288604689) (lf 3288604689)) (node (lf 101166211170440) (lf 1053947877464211500) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486430125394151096454) (lf 96766418878476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 7305658333195195957270) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 18143619768329) (lf 1080989262411497479) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446957) (lf 1053954475070947380) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793849541) (lf 7969669054559328321544) (lf 121509793849541) (lf 121509793849541)) (node (lf 25233924200) (lf 7231871362397781671968) (lf 25233924200) (lf 25233924200))) (node (node (lf 121506572230805) (lf 1053947876122034200) (lf 121506572230805) (lf 121506572230805)) (node (lf 855784546461073558) (lf 125358956822628) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8855446076609772716176) (lf 7969930263337716285448) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3309861) (lf 909828291610361904) (lf 3309861) (lf 3309861)))) (node (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 1351717) (lf 981896879422406684) (lf 1351717) (lf 1351717)) (node (lf 869299194036617376) (lf 9150621000632472748108) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457315872) (lf 6272613642368306118676) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1812111379) (lf 1116991672695062580) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 1080983768879988780) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 48933166948361) (lf 114359947362336) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 7305793441184017317910) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 119309428007063) (lf 7526974227183351070744) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030833297) (lf 8855464075059188760628) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449747535) (lf 7305631303900850290696) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 101165808025632) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 1026940572009267224) (lf 2214846487) (lf 2214846487)) (node (lf 9150449853405433594008) (lf 1117019163908309094) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14497136790) (lf 7453160222693544607756) (lf 14497136790) (lf 14497136790)) (node (lf 3211569) (lf 108864000032838) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 114361558171728) (lf 286725)) (node (lf 6375596059) (lf 8486511163792654336024) (lf 6375596059) (lf 6375596059)) (node (lf 103916399583387) (lf 1053952276852965440) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287234073) (lf 828747003226963980) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528357404677) (lf 8855355975473992138780) (lf 55528357404677) (lf 55528357404677)) (node (lf 13356277955) (lf 128657894621280) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 6272631656766815633428) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10403111059) (lf 112162668904459) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131661) (lf 8855446056262632734764) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745161) (lf 11140923430) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857656139978) (lf 7969885235038023893014) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 119307280490633) (lf 8855139800492854706200) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855301943827497320592) (lf 1080992565509881908) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7449731143) (lf 8781370829800298774536) (lf 7449731143) (lf 7449731143)) (node (lf 3326211) (lf 7969885240535582031904) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3162439) (lf 972885278631592004) (lf 1335443)) (node (lf 35736342749213) (lf 7527046286976412385308) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953559197) (lf 9150593972437638709312) (lf 12953559197) (lf 12953559197)) (node (lf 14564270233) (lf 6272640659568023879692) (lf 14564270233) (lf 14564270233))) (node (node (lf 918828892453732493) (lf 1026904286984699928) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 125905692565637) (lf 1053968767111708700) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931139) (lf 9150612004428334268512) (lf 13758931139) (lf 13758931139)) (node (lf 15369789603) (lf 7674737328758622568468) (lf 15369789603) (lf 15369789603))) (node (node (lf 10537345173) (lf 1116998268757737483) (lf 10537345173) (lf 10537345173)) (node (lf 792728653582860428) (lf 864793395116638260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 113813212455107) (lf 828739306377019400) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175194287) (lf 6272640667264605274138) (lf 16175194287) (lf 16175194287))) (node (node (lf 120407194837147) (lf 7527082313574408159256) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740181) (lf 8412724203990356328502) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 765686710423339016) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260687) (lf 891802893152731172) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 1071975465952804952) (lf 10000375941)) (node (lf 106113677893777) (lf 1053941279320604700) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575607) (lf 128657491820616) (lf 12953575607) (lf 12953575607)) (node (lf 14832853149) (lf 909828289194442764) (lf 14832853149) (lf 14832853149))) (node (node (lf 1695903) (lf 102266124468235) (lf 1695903) (lf 1695903)) (node (lf 12416508069) (lf 8412535047308448284716) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 1117024664687673456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909249589412) (lf 6125039690877872898070) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 100615985504407) (lf 1026943867054456843) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 8855301945472603127860) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921925) (lf 5682272789415183171592) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792259289136) (lf 7453340374375221149722) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 18143888187405) (lf 1008908581313708056) (lf 18143888187405) (lf 18143888187405)) (node (lf 101717107957911) (lf 1035937877941076040) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353741) (lf 7969876220142187741192) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244315) (lf 792726999885283370) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9739988966106397196292) (lf 3309935) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2886000675) (lf 7379562406379015110684) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421881) (lf 128657491853388) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070927) (lf 6124994653782087483412) (lf 14967070927) (lf 14967070927))) (node (node (lf 11879456909) (lf 864790088797028363) (lf 11879456909) (lf 11879456909)) (node (lf 1342097980609806346) (lf 981896880496148524) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 40136939708425) (lf 12349243412) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857387475110) (lf 7305703369191469744150) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 48929945329673) (lf 1080990361923141639) (lf 48929945329673) (lf 48929945329673)) (node (lf 11879702701) (lf 1035947773143072820) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301325) (lf 6272586614173472079880) (lf 121510062301325) (lf 121510062301325)) (node (lf 16711876792) (lf 6494019613846566944800) (lf 16711876792) (lf 16711876792))) (node (node (lf 103914654638221) (lf 8265042148516679974936) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416639129) (lf 1026943872825852000) (lf 12416639129) (lf 12416639129)) (node (lf 14765719748) (lf 828743704692031500) (lf 14765719748) (lf 14765719748)) (node (lf 3309863) (lf 891809490222497840) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 7674737351848366751806) (lf 548875)) (node (lf 10805829787) (lf 8486529178191163850776) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 8855355995265201438784) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843417) (lf 6051252709085342334988) (lf 1843417) (lf 1843417))) (node (node (lf 95117487743109) (lf 83571943604235) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611185315) (lf 128657491460124) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 128658163056740) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961617) (lf 747678908983590932) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1220629) (lf 126456320278539) (lf 1220629) (lf 1220629)) (node (lf 1351106279510458380) (lf 9150611975841031946284) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912455614601) (lf 11812012080) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 7674755344256643710998) (lf 1957999) (lf 1957999))) (node (node (lf 6789122479188201341064) (lf 7084324427007554584600) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 128655344189494) (lf 12148170899) (lf 12148170899)) (node (lf 14966989007) (lf 7305649318299359805448) (lf 14966989007) (lf 14966989007)) (node (lf 3178761) (lf 936836690403262496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3293511) (lf 909835983359918150) (lf 872488965)) (node (lf 35736342732817) (lf 8486276978811053899804) (lf 35736342732817) (lf 35736342732817)) (node (lf 7084401006900703232156) (lf 9150611986836148224064) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610379350219) (lf 8781397853597086302220) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 253963) (lf 1116976279532273688) (lf 253963) (lf 253963)) (node (lf 30239724199971) (lf 1117021360918298652) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907840344261) (lf 1080992568462671968) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442819) (lf 7674755343157132083220) (lf 15772442819) (lf 15772442819))) (node (node (lf 99516339626117) (lf 1026932871938015243) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288719403) (lf 1008908583192756276) (lf 3288719403) (lf 3288719403)) (node (lf 129206375243971) (lf 7674476113383164837896) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943823) (lf 7231889373497756303386) (lf 16040943823) (lf 16040943823))) (node (node (lf 102815008776339) (lf 8486313005409049673752) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973625493) (lf 1053968768856539190) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192777) (lf 855785093397463048) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195157) (lf 1071957877524906022) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 123705863905425) (lf 981884784794320924) (lf 123705863905425) (lf 123705863905425)) (node (lf 105015911309471) (lf 1053965471529566280) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810637) (lf 7305793435686459179020) (lf 1810637) (lf 1810637))) (node (node (lf 1140957193) (lf 119858310512647) (lf 1140957193) (lf 1140957193)) (node (lf 12416589989) (lf 1008908582655885356) (lf 12416589989) (lf 12416589989)) (node (lf 127007083520195) (lf 108860778528776) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616103) (lf 720658410730946582) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12282159251) (lf 1080987063388209163) (lf 12282159251) (lf 12282159251)) (node (lf 16040452267) (lf 8412616116499787612212) (lf 16040452267) (lf 16040452267)) (node (lf 1495239061920104516) (lf 6272568599774962565128) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507124760752) (lf 7674737332057157451802) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1279039888305586188) (lf 1080966175351767064) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015642841239) (lf 119860459159628) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085524113) (lf 7674737322161552801800) (lf 123709085524113) (lf 123709085524113)) (node (lf 3473693) (lf 891806191687614506) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10268778629) (lf 3457393) (lf 10268778629) (lf 10268778629)) (node (lf 15235063971) (lf 1053947876390469660) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 9150593979034708475980) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070879) (lf 7674521155976508391444) (lf 14967070879) (lf 14967070879))) (node (node (lf 14026940553) (lf 1008905279020367879) (lf 14026940553) (lf 14026940553)) (node (lf 129204227498147) (lf 1053954474534076460) (lf 129204227498147) (lf 129204227498147)) (node (lf 57730333745223) (lf 93468823470106) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 936849887629803542) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 88520954929301) (lf 136355146301451) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686383) (lf 8412724202890844700724) (lf 16174686383) (lf 16174686383)) (node (lf 990906280989769868) (lf 693629116385280008) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1949918) (lf 792721502327144480) (lf 1949918) (lf 1949918))) (node (node (lf 6936696433977169445004) (lf 981896879153971224) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115288703129) (lf 1117015865373425760) (lf 106115288703129) (lf 106115288703129)) (node (lf 120960776175764) (lf 666609717644263436) (lf 120960776175764) (lf 120960776175764)) (node (lf 3309867) (lf 104465953521726) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 972881980096708670) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 1053968766843273240) (lf 10671579287) (lf 10671579287)) (node (lf 846779546229620890) (lf 1035947773948379200) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101272265) (lf 828750301761896460) (lf 15101272265) (lf 15101272265))) (node (node (lf 112711552868493) (lf 810731499300257799) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229436579) (lf 8486511165991677591580) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530236715075) (lf 1080990369036763238) (lf 55530236715075) (lf 55530236715075)) (node (lf 1013431976714764496) (lf 792714905257377812) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10182728842672787832836) (lf 136351925075979) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103915728511147) (lf 1117021361992040492) (lf 103915728511147) (lf 103915728511147)) (node (lf 972891882211819716) (lf 13288407110) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1648378493358686254) (lf 999881587628425238) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7969822190145161576584) (lf 8412490000317058220056) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824099) (lf 981894682143948854) (lf 12550824099) (lf 12550824099)) (node (lf 16040714443) (lf 7305658325498614562824) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 828755800930730020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 8191327255104513048646) (lf 1409392645)) (node (lf 87046200935750735069642768) (lf 6715425576528734748700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11732417495893667069982) (lf 1080992566315188288) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060556427466) (lf 7305676342096147333132) (lf 122060556427466) (lf 122060556427466))) (node (node (lf 1187975) (lf 102265050595339) (lf 1187975) (lf 1187975)) (node (lf 11745419427) (lf 981883686356418604) (lf 11745419427) (lf 11745419427)) (node (lf 15369609413) (lf 8855473108646722584676) (lf 15369609413) (lf 15369609413)) (node (lf 57731139018789) (lf 972858890352525332) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 6641530511650192507012) (lf 123159932829703) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 1080966177230815284) (lf 3154468903) (lf 3154468903)) (node (lf 129207314800843) (lf 6124985639985762959368) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 7969759136447480545306) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981871590655615122) (lf 7084369463003828371480) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846776247694688404) (lf 119859653853248) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 101553310987325458780586000) (lf 936849886690279432) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227927) (lf 7674737338654227218470) (lf 3227927) (lf 3227927)))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (node (lf 8264866511433774596240) (lf 900822190525055004) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12819292335) (lf 8855464086054305038408) (lf 12819292335) (lf 12819292335)) (node (lf 192420910841886) (lf 7969885229540465754124) (lf 192420910841886) (lf 192420910841886))) (node (node (lf 2214731785) (lf 1026915279751708683) (lf 2214731785) (lf 2214731785)) (node (lf 828759099600830600) (lf 981890283426283564) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893165251) (lf 87970325725196) (lf 13893165251) (lf 13893165251)) (node (lf 1612349146718330918) (lf 828752501456273430) (lf 1612349146718330918) (lf 1612349146718330918))) (node (node (lf 18143619768341) (lf 1035953265466703883) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 8265060178308352278580) (lf 1450033) (lf 1450033)) (node (lf 1495239061920055308) (lf 7305586267904576503816) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1851570) (lf 828752502127362080) (lf 1851570) (lf 1851570))) (node (node (lf 121506840682651) (lf 8265006119719660945432) (lf 121506840682651) (lf 121506840682651)) (node (lf 855785096552530070) (lf 1080976073238118476) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8265082710607389065360) (lf 8781541966586139164680) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3244321) (lf 8191291210914331230250) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13490135177) (lf 3252619) (lf 13490135177) (lf 13490135177)) (node (lf 12013887651) (lf 8265042150715703230492) (lf 12013887651) (lf 12013887651)) (node (lf 869299194305118384) (lf 9150611993433217990732) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332689952801) (lf 828747003763834900) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7674638256168252833928) (lf 1035926879402246196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129205167022243) (lf 1026940573351444524) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729796874309) (lf 96767761055776) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642341) (lf 7305766419586253045782) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 88520954929289) (lf 6641530511643681980440) (lf 88520954929289) (lf 88520954929289)) (node (lf 16174686381) (lf 9150593965840568942644) (lf 16174686381) (lf 16174686381)) (node (lf 5436465227) (lf 6493974564656153624584) (lf 5436465227) (lf 5436465227)) (node (lf 15973728446) (lf 936849888300892192) (lf 15973728446) (lf 15973728446))) (node (node (lf 8117414155484147122316) (lf 8855355973274968883224) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711688377) (lf 1117018064396681316) (lf 16711688377) (lf 16711688377)) (node (lf 14966907031) (lf 828744804203675660) (lf 14966907031) (lf 14966907031)) (node (lf 3506477) (lf 107764488405060) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 891820485338775620) (lf 1597573)) (node (lf 14966579351) (lf 1117021360649863192) (lf 14966579351) (lf 14966579351)) (node (lf 12685107373) (lf 8412724209487914467392) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 7231862344203410636812) (lf 14564270233) (lf 14564270233))) (node (node (lf 112711552966797) (lf 119856968171531) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148056197) (lf 8486529180390187106332) (lf 12148056197) (lf 12148056197)) (node (lf 11953832472922519257092) (lf 1117024663613931632) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013430876934635680) (lf 101165002719252) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 10537312403) (lf 1035933476472012864) (lf 10537312403) (lf 10537312403)) (node (lf 97318390243469) (lf 8264961099116549947444) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211819656) (lf 5903588682303826657288) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507192090799) (lf 7305631313796454940698) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10404098780955983101962) (lf 9150359763266782461976) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 20669964324) (lf 1026940574022533174) (lf 20669964324) (lf 20669964324)) (node (lf 1712209) (lf 6494019600652427411464) (lf 1712209) (lf 1712209)) (node (lf 3326221) (lf 972878685588357156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 972888577166475338) (lf 9463472261)) (node (lf 123705863954585) (lf 981883685282676764) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691405471) (lf 9150503904843137646664) (lf 106115691405471) (lf 106115691405471)) (node (lf 122060489179290) (lf 828759097855049740) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1302663) (lf 1035913683047514123) (lf 1302663) (lf 1302663)) (node (lf 15503581351) (lf 8855247897879028072492) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 9150666049822886068324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727093284) (lf 828747003898052630) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10256632915856673923078) (lf 126458467762187) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 7449468967) (lf 8265006135112823734324) (lf 7449468967) (lf 7449468967)) (node (lf 1053962173398221003) (lf 7305577260705321746440) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129454063665) (lf 891813891624452122) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1286173) (lf 864793393237590040) (lf 1286173) (lf 1286173)) (node (lf 170428463505446) (lf 918844287629230152) (lf 170428463505446) (lf 170428463505446)) (node (lf 123709085573321) (lf 855758702970912776) (lf 123709085573321) (lf 123709085573321)) (node (lf 3424537) (lf 936839988938145830) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122439) (lf 3539301) (lf 1122439) (lf 1122439)) (node (lf 8265006124671490523280) (lf 1026922980091658268) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738356162593) (lf 1117021363871088712) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843423) (lf 909804097522712588) (lf 1843423) (lf 1843423))) (node (node (lf 5436088337) (lf 1080958476085461003) (lf 5436088337) (lf 5436088337)) (node (lf 101166882275464) (lf 8855301941074556616748) (lf 101166882275464) (lf 101166882275464)) (node (lf 1646665) (lf 12349177868) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 6494019608349008805910) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 48930482233367) (lf 1080989262411497483) (lf 48930482233367) (lf 48930482233367)) (node (lf 62125695672337) (lf 8855355988668131672116) (lf 62125695672337) (lf 62125695672337)) (node (lf 112713566560397) (lf 8191029983444245594120) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924184) (lf 7453232291282698944544) (lf 25233924184) (lf 25233924184))) (node (node (lf 103914386186381) (lf 8855301930079440338968) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288719541) (lf 126458468450406) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832836805) (lf 936823496263729160) (lf 14832836805) (lf 14832836805)) (node (lf 3162407) (lf 101166881767472) (lf 3162407) (lf 3162407)))) (node (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 29140078338083) (lf 8265060165114212745244) (lf 29140078338083) (lf 29140078338083)) (node (lf 869298094524989600) (lf 1080992567120494668) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1585320401457250336) (lf 6493974571253223391252) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1812127763) (lf 128655075369014) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 1117012565899018284) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729259970569) (lf 10738270240) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962059) (lf 7453367393773962166294) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 88520954912905) (lf 981870490874511384) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953460881) (lf 9150611980239078457396) (lf 12953460881) (lf 12953460881)) (node (lf 5302214727) (lf 7453205256490795139080) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 855771897110446112) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 128657491427352) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559987) (lf 131957100331120) (lf 105016045559987) (lf 105016045559987)) (node (lf 122060287819926) (lf 7674521151578461880332) (lf 122060287819926) (lf 122060287819926)) (node (lf 3244337) (lf 1071965575314260038) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 118759604682840) (lf 548869)) (node (lf 4228112407) (lf 1053965468308340760) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 981896881838325824) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769369) (lf 7305604284502109274124) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528894275589) (lf 9150503880653881835548) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713411) (lf 1080987070501879904) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 6493992585651732906004) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 12013723795) (lf 14631256071) (lf 12013723795) (lf 12013723795)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 12349423658) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857656139946) (lf 8191246163922941165590) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 119309428007061) (lf 9150287705672744402968) (lf 119309428007061) (lf 119309428007061)) (node (lf 12282405043) (lf 1117021362528911412) (lf 12282405043) (lf 12282405043)) (node (lf 7449862223) (lf 6272631650169745866760) (lf 7449862223) (lf 7449862223)) (node (lf 3449251) (lf 891800694129475616) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3211591) (lf 999906876395864132) (lf 1597587)) (node (lf 53330676293663) (lf 981879287236100124) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685058221) (lf 8486529200181396406336) (lf 12685058221) (lf 12685058221)) (node (lf 136904298930377) (lf 7305658327697637818380) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 918828892453707908) (lf 1026904284635267083) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 125906229436549) (lf 8855473069064303984668) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 1053968771675111520) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 7969885233938512265236) (lf 15772475619) (lf 15772475619))) (node (node (lf 99516071190661) (lf 119860189790215) (lf 99516071190661) (lf 99516071190661)) (node (lf 846773498580123788) (lf 900822192135667764) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410416455883) (lf 7231754255613330292744) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943847) (lf 7305658335394219212826) (lf 16040943847) (lf 16040943847))) (node (node (lf 102814874558611) (lf 981883685014241304) (lf 102814874558611) (lf 102814874558611)) (node (lf 99517816152213) (lf 1053965470321606710) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843418185) (lf 828759097586614280) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293455) (lf 936838889426518052) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3162463) (lf 11074117765) (lf 11074117765)) (node (lf 123705863938193) (lf 8855247889082935050268) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575599) (lf 1080983770759037000) (lf 12953575599) (lf 12953575599)) (node (lf 1843421) (lf 936849886958714892) (lf 1843421) (lf 1843421))) (node (node (lf 1695919) (lf 864785690750451723) (lf 1695919) (lf 1695919)) (node (lf 11208532105) (lf 1053942379905990700) (lf 11208532105) (lf 11208532105)) (node (lf 12027736546106338197510) (lf 81372987424776) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369535652) (lf 6493974572352735019030) (lf 15369535652) (lf 15369535652))) (node (node (lf 10671562903) (lf 1035951068658057312) (lf 10671562903) (lf 10671562903)) (node (lf 16040468655) (lf 7527172400960118521908) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921869) (lf 5903633718300100444168) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 8191210137324945391642) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1279039888305635348) (lf 1026922979823222808) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015777091751) (lf 128656283746376) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 882780300735184904) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277083) (lf 101166479114282) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760533807327459983364) (lf 3342703) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11208532131) (lf 981890282352541724) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 1080983771027472460) (lf 106115691421857) (lf 106115691421857)) (node (lf 1827035) (lf 6493929535256949604372) (lf 1827035) (lf 1827035))) (node (node (lf 14026940557) (lf 900818886352863243) (lf 14026940557) (lf 14026940557)) (node (lf 102816082665643) (lf 8265060173910305767468) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852103) (lf 108861583835156) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071983720075411622) (lf 792716004769005590) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 48930482233353) (lf 1080990361923141643) (lf 48930482233353) (lf 48930482233353)) (node (lf 106114751783085) (lf 128657491656756) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793800333) (lf 828747002958528520) (lf 121509793800333) (lf 121509793800333)) (node (lf 1810621) (lf 7453250305681208459296) (lf 1810621) (lf 1810621))) (node (node (lf 121506840682637) (lf 8412616101106624823320) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622839) (lf 1035951072080609376) (lf 16711622839) (lf 16711622839)) (node (lf 14765719700) (lf 7231790286609372577804) (lf 14765719700) (lf 14765719700)) (node (lf 3162411) (lf 909823888732012592) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 7969885257028256448574) (lf 286739)) (node (lf 10805829783) (lf 1053967667331629080) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221098) (lf 9150503900445091135552) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1777865) (lf 6125039685380314759180) (lf 1777865) (lf 1777865))) (node (node (lf 112709673787525) (lf 123154362793995) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148056227) (lf 1080983767806246940) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 1080989269525135460) (lf 15235375299) (lf 15235375299)) (node (lf 123709890961569) (lf 6494019607249497178132) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 29139004465171) (lf 15704997899) (lf 29139004465171) (lf 29139004465171)) (node (lf 1351104630041640972) (lf 1053968768185450540) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311039013061) (lf 13960151120) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129856897103) (lf 7969930271034297679894) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7969714099905612644488) (lf 7527046284777389129752) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550856883) (lf 981890284097372214) (lf 12550856883) (lf 12550856883)) (node (lf 16040730831) (lf 7969732104954111623176) (lf 16040730831) (lf 16040730831)) (node (lf 3211529) (lf 972865487422292000) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 7969930297422576746566) (lf 1409359877)) (node (lf 53330676293661) (lf 1053936881274028060) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 1053968769527627840) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 6494019602851450667020) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 385035) (lf 1116976278524854283) (lf 385035) (lf 385035)) (node (lf 10846928735012479320070) (lf 9150666010240467468316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369576645) (lf 1117021365481701472) (lf 15369576645) (lf 15369576645)) (node (lf 15772442787) (lf 909808495569223700) (lf 15772442787) (lf 15772442787))) (node (node (lf 10537312389) (lf 1035940071326973963) (lf 10537312389) (lf 10537312389)) (node (lf 3288719399) (lf 1026922981702271028) (lf 3288719399) (lf 3288719399)) (node (lf 129207314784459) (lf 630578721601978376) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943791) (lf 7305676349792728727578) (lf 16040943791) (lf 16040943791))) (node (node (lf 120409073901723) (lf 1053941279052169240) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 1080992565644099638) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53331750363153) (lf 882806691161735176) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227925) (lf 7674728331454972461094) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454617) (lf 8486322014807327686684) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325111) (lf 9150593976835685220424) (lf 12819325111) (lf 12819325111)) (node (lf 1810589) (lf 882782499758440460) (lf 1810589) (lf 1810589))) (node (node (lf 2214731789) (lf 119858310512651) (lf 2214731789) (lf 2214731789)) (node (lf 11879620745) (lf 1026922981165400108) (lf 11879620745) (lf 11879620745)) (node (lf 13893181639) (lf 114358336749576) (lf 13893181639) (lf 13893181639)) (node (lf 57731273252903) (lf 8781370837496880168982) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12282224791) (lf 1117015861950873696) (lf 12282224791) (lf 12282224791)) (node (lf 12819226791) (lf 1053952276047659060) (lf 12819226791) (lf 12819226791)) (node (lf 12248998395249496195084) (lf 6493929528659879837704) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507124760752) (lf 891797395594592282) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 88521223397525) (lf 1116994972370796568) (lf 88521223397525) (lf 88521223397525)) (node (lf 100617327796375) (lf 1008918479200059468) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178546321) (lf 7969885227341442498568) (lf 132505178546321) (lf 132505178546321)) (node (lf 3490077) (lf 8781541985277836836906) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 11476983971) (lf 8855301932278463594524) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171361) (lf 8486529206778466173004) (lf 106115557171361) (lf 106115557171361)) (node (lf 1827023) (lf 675621314945531924) (lf 1827023) (lf 1827023))) (node (node (lf 11879587985) (lf 1008905279020367883) (lf 11879587985) (lf 11879587985)) (node (lf 129205167038635) (lf 8855355984270085161004) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166964745) (lf 108861986488346) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642343) (lf 972878684648833046) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84122774184073) (lf 1117024658043895920) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607919) (lf 8486511179185817124916) (lf 132504104607919) (lf 132504104607919)) (node (lf 990904631520952460) (lf 6051252706886319079432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1949886) (lf 882806692772347936) (lf 1949886) (lf 1949886))) (node (node (lf 8117288054694580748428) (lf 8265060162915189489688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12416622745) (lf 1035953271103864932) (lf 12416622745) (lf 12416622745)) (node (lf 14967054535) (lf 6051207673089068548108) (lf 14967054535) (lf 14967054535)) (node (lf 3391789) (lf 891820490707484740) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 7453376426261984362564) (lf 1106053)) (node (lf 12819095707) (lf 8855473066865280729112) (lf 12819095707) (lf 12819095707)) (node (lf 855786745484361882) (lf 128657491755072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 7305631306099873546252) (lf 16711950553) (lf 16711950553))) (node (node (lf 95118293049477) (lf 102264783036440) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148121765) (lf 1053965468576776220) (lf 12148121765) (lf 12148121765)) (node (lf 55530505150531) (lf 1117019166055792742) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013431976714764448) (lf 882806691967041556) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 99516071190675) (lf 119859652853771) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390292621) (lf 9150666019036560490540) (lf 97318390292621) (lf 97318390292621)) (node (lf 7969930299079227113608) (lf 13959495760) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192090855) (lf 6272613645666841002010) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7969822190145161560200) (lf 8486276976612030644248) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824083) (lf 1053952276181876790) (lf 12550824083) (lf 12550824083)) (node (lf 14966972615) (lf 7674593206973476683784) (lf 14966972615) (lf 14966972615)) (node (lf 3178765) (lf 765702103586127908) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 972886378143219782) (lf 2483134469)) (node (lf 106113677910173) (lf 837768497206820892) (lf 106113677910173) (lf 106113677910173)) (node (lf 1432179319744348190) (lf 1117021363334217792) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122060556427418) (lf 7453250294686092181516) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 1302673) (lf 1008892087498440732) (lf 1302673) (lf 1302673)) (node (lf 12282290339) (lf 8264952087519248678956) (lf 12282290339) (lf 12282290339)) (node (lf 13758931077) (lf 9150621013826612281444) (lf 13758931077) (lf 13758931077)) (node (lf 195720049893444) (lf 999880488116797460) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 1237015) (lf 123159933149280) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 1116994974249844788) (lf 4228243499) (lf 4228243499)) (node (lf 129207314768067) (lf 6272559592575707807752) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974385) (lf 8191120065332397817882) (lf 1974385) (lf 1974385))) (node (node (lf 981886983952629915) (lf 8264961083723387158552) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163456660) (lf 1008911882130292800) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 101553901283135817486237712) (lf 972878683709308936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3277079) (lf 7969885243834116915238) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 8265006124671624773784) (lf 918836589034569756) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819292319) (lf 9150611991234194735176) (lf 12819292319) (lf 12819292319)) (node (lf 15101321435) (lf 891789699013197836) (lf 15101321435) (lf 15101321435))) (node (node (lf 3288473609) (lf 1035922479140667403) (lf 3288473609) (lf 3288473609)) (node (lf 101166882275492) (lf 8265006130714777223212) (lf 101166882275492) (lf 101166882275492)) (node (lf 15503777987) (lf 90169349013516) (lf 15503777987) (lf 15503777987)) (node (lf 1612345848116068390) (lf 7305649325995941199894) (lf 1612345848116068390) (lf 1612345848116068390))) (node (node (lf 13745439023113) (lf 128658162089991) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695688749) (lf 8412634130898297126964) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082885) (lf 7453160220494521352200) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039929) (lf 7674584212968361459744) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 8412580072309605793816) (lf 86322065875085) (lf 86322065875085)) (node (lf 828762948696850582) (lf 1117004870257147980) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8855446076609906966672) (lf 7674755336560062316552) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3277089) (lf 882806693846089776) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7379382255801213173892) (lf 3375481) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15235113123) (lf 8412616103305648078876) (lf 15235113123) (lf 15235113123)) (node (lf 869299194305118368) (lf 1053968770332934220) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332287299617) (lf 6051252713483388846100) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1204243) (lf 1035926877187244043) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 1035947772606201900) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 44535120437257) (lf 12349341728) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227529) (lf 8191210135125922136086) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 101715631349911) (lf 7084252369413516525592) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751766673) (lf 8486529193584326639668) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465223) (lf 828750301493461000) (lf 5436465223) (lf 5436465223)) (node (lf 3162371) (lf 972878685319921696) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615890572) (lf 9150503878454858579992) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 136902151184537) (lf 128658297012326) (lf 136902151184537) (lf 136902151184537)) (node (lf 14899937478) (lf 7231799293808627335180) (lf 14899937478) (lf 14899937478)) (node (lf 3522861) (lf 936857586492899398) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8781541999571487998020) (lf 1204359)) (node (lf 14966841503) (lf 9150666008041444212760) (lf 14966841503) (lf 14966841503)) (node (lf 12685107357) (lf 8486511185782886891584) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 7674584201973245181964) (lf 16711884953) (lf 16711884953))) (node (node (lf 774704907479523460) (lf 1008889885857349639) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15369412773) (lf 1053967667600064540) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 8486529217773582450784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 7453367392674450538516) (lf 15504023779) (lf 15504023779))) (node (node (lf 12147925139) (lf 1035933474257109003) (lf 12147925139) (lf 12147925139)) (node (lf 103915728511117) (lf 8412535051706494795828) (lf 103915728511117) (lf 103915728511117)) (node (lf 972891882211803272) (lf 6051162634893771505672) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175194343) (lf 7453205266386399789082) (lf 16175194343) (lf 16175194343))) (node (node (lf 1270031589404983306) (lf 837768496938385432) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 20669964308) (lf 128657491673142) (lf 20669964308) (lf 20669964308)) (node (lf 62127843434573) (lf 7305676339897124077576) (lf 62127843434573) (lf 62127843434573)) (node (lf 3162383) (lf 101166076461092) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 972891875701358672) (lf 10000343173)) (node (lf 123708011454623) (lf 8264952078723155656732) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 1008926176720977992) (lf 12953575611) (lf 12953575611)) (node (lf 15101305051) (lf 792710507210866700) (lf 15101305051) (lf 15101305051))) (node (node (lf 1433735) (lf 1116978478555529244) (lf 1433735) (lf 1433735)) (node (lf 15503646887) (lf 9150395803058917769260) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 1080992568865325158) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 7010456384819777716246) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10256632915856606773254) (lf 15705260043) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7449600047) (lf 8412580087702768582708) (lf 7449600047) (lf 7449600047)) (node (lf 1053962173263995074) (lf 7453151213295266594824) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1657386792662138960) (lf 909828290133966874) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 18143888236565) (lf 900822190256619544) (lf 18143888236565) (lf 18143888236565)) (node (lf 170428463505430) (lf 119860190724168) (lf 170428463505430) (lf 170428463505430)) (node (lf 132505178595529) (lf 7305793433487435923464) (lf 132505178595529) (lf 132505178595529)) (node (lf 3490073) (lf 972868785957175334) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1237127) (lf 3359079) (lf 1237127) (lf 1237127)) (node (lf 1335331) (lf 128655343976476) (lf 1335331) (lf 1335331)) (node (lf 175926223028272) (lf 9150666034429723279432) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321375) (lf 936825695286984716) (lf 15101321375) (lf 15101321375))) (node (node (lf 5436219409) (lf 1116987274648551468) (lf 5436219409) (lf 5436219409)) (node (lf 101166882259080) (lf 7527172396562072010796) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120453701) (lf 114358605185036) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857387704518) (lf 7305676347593705472022) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 48929945346057) (lf 1117018060974129252) (lf 48929945346057) (lf 48929945346057)) (node (lf 62126769446929) (lf 9150503893848021368884) (lf 62126769446929) (lf 62126769446929)) (node (lf 121509793849485) (lf 675614717875765256) (lf 121509793849485) (lf 121509793849485)) (node (lf 206716307046488) (lf 7674593220167616217120) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 121506572230797) (lf 9150449835259330035736) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416639157) (lf 15705260218) (lf 12416639157) (lf 12416639157)) (node (lf 14832836757) (lf 972852293282758664) (lf 14832836757) (lf 14832836757)) (node (lf 3211559) (lf 7305766433879904206896) (lf 3211559) (lf 3211559)))) (node (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 55528357404707) (lf 8412634117704157593628) (lf 55528357404707) (lf 55528357404707)) (node (lf 4765294659) (lf 1117021364139524172) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738332016672) (lf 828750302298767380) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 10134659219) (lf 1080963973643681803) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 8412724198492798189612) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 57730333810761) (lf 12349374500) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411962027) (lf 7674728322658879438870) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 101715631349909) (lf 8412417942723020161048) (lf 101715631349909) (lf 101715631349909)) (node (lf 16174817457) (lf 1053968768722321460) (lf 16174817457) (lf 16174817457)) (node (lf 6375989323) (lf 7674566185375712411656) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 7305793446681575456800) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 1080983767537811480) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559979) (lf 136355146842232) (lf 105016045559979) (lf 105016045559979)) (node (lf 14899789974) (lf 675616916899020812) (lf 14899789974) (lf 14899789974)) (node (lf 3309873) (lf 936859785516154954) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 130854232637544) (lf 155659)) (node (lf 6375596055) (lf 8855446045267516456984) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 8412634137495366893632) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426767385) (lf 7453178237092054122508) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10773132750418740527108) (lf 1008926173768187932) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 1117015867520909408) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 828752501322055700) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 12013756563) (lf 14631256075) (lf 12013756563) (lf 12013756563)) (node (lf 26941055082509) (lf 8486529189186280128556) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125765) (lf 11409358890) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857655943338) (lf 891795196571336726) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 119307817394313) (lf 6641602569237720039448) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550840499) (lf 9150666023434607001652) (lf 12550840499) (lf 12550840499)) (node (lf 14027448523) (lf 6493992579054663139336) (lf 14027448523) (lf 14027448523)) (node (lf 3482023) (lf 909815092638990368) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3227975) (lf 1071964470836527172) (lf 1597603)) (node (lf 35736342732825) (lf 8264916049926136627228) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685058205) (lf 1053967670015983680) (lf 12685058205) (lf 12685058205)) (node (lf 123709622395033) (lf 7453232280287582666764) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 139275) (lf 1035911486239457304) (lf 139275) (lf 139275)) (node (lf 8412526040113556504708) (lf 9150620974244193681436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543875) (lf 8855473106447699329120) (lf 15369543875) (lf 15369543875)) (node (lf 15504007363) (lf 8191246162823429537812) (lf 15504007363) (lf 15504007363))) (node (node (lf 10268876933) (lf 119860190306376) (lf 10268876933) (lf 10268876933)) (node (lf 846771849111306380) (lf 918836590645182516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129206509478091) (lf 7305541231908302716936) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994831) (lf 6494019610548032061466) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120407060603027) (lf 8264952076524132401176) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447589) (lf 1053967669344895030) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192781) (lf 7305703361494888349704) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326223) (lf 7305676356389798494246) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454621) (lf 9150395794262824747036) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575583) (lf 1117012567778066504) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 101164465848332) (lf 15101305037) (lf 15101305037))) (node (node (lf 927837191354318982) (lf 918828891043889196) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12416589991) (lf 918836590108311596) (lf 12416589991) (lf 12416589991)) (node (lf 113812943986883) (lf 82472499068936) (lf 113812943986883) (lf 113812943986883)) (node (lf 1892455) (lf 828750302432985110) (lf 1892455) (lf 1892455))) (node (node (lf 12282175639) (lf 1035951066443415563) (lf 12282175639) (lf 12282175639)) (node (lf 11745452199) (lf 981894682009731124) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 6051207670890045292552) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175186128) (lf 7305793443383040573466) (lf 16175186128) (lf 16175186128))) (node (node (lf 1279039888305635340) (lf 1035930179077980184) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015777091735) (lf 1080973874214862920) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579089) (lf 8781532959386884407304) (lf 132505178579089) (lf 132505178579089)) (node (lf 3391773) (lf 7453376411968333201450) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205138888510980100) (lf 3408241) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11476967587) (lf 8412580074508629049372) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389089) (lf 1117012568046501964) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070879) (lf 828744804740546580) (lf 14967070879) (lf 14967070879))) (node (node (lf 10805715081) (lf 918833285130780683) (lf 10805715081) (lf 10805715081)) (node (lf 129204361732267) (lf 8412634126500250615852) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729796874311) (lf 12349259798) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243941) (lf 882806692101259286) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10330573015638421454856) (lf 1117019160485757030) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 132503030849709) (lf 1080983769416859700) (lf 132503030849709) (lf 132503030849709)) (node (lf 990906280989769924) (lf 7305604282303086018568) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1802428) (lf 7674611234566125731872) (lf 1802428) (lf 1802428))) (node (node (lf 103914386137229) (lf 1053952274168610840) (lf 103914386137229) (lf 103914386137229)) (node (lf 136901614297241) (lf 128657894359136) (lf 136901614297241) (lf 136901614297241)) (node (lf 14497120404) (lf 7453151215494289850380) (lf 14497120404) (lf 14497120404)) (node (lf 3195179) (lf 936845486496284720) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 891817186803892286) (lf 548883)) (node (lf 12819112095) (lf 8855464059666025971736) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844221082) (lf 1008926176184107072) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2040025) (lf 6272613637970259607564) (lf 2040025) (lf 2040025))) (node (node (lf 95118293082253) (lf 702645113813434392) (lf 95118293082253) (lf 95118293082253)) (node (lf 15369281699) (lf 1117012564825276444) (lf 15369281699) (lf 15369281699)) (node (lf 1017924579749298371) (lf 1117018066544164964) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 123709890896033) (lf 7674611227969055965204) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 29139004497941) (lf 131953878499339) (lf 29139004497941) (lf 29139004497941)) (node (lf 1351106279510409228) (lf 8855473077860397006892) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912455598217) (lf 14497022040) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856897071) (lf 936831192845123606) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7969822190145161576596) (lf 981879286967664664) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12282388643) (lf 8412580088802280210486) (lf 12282388643) (lf 12282388643)) (node (lf 13893198023) (lf 738665112659066888) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 8781623044573571514400) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 8191291226307494019142) (lf 2483101701)) (node (lf 53330676293657) (lf 8855211860285916020764) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356211759) (lf 8855473088855513284672) (lf 35738356211759) (lf 35738356211759)) (node (lf 121510733373595) (lf 828755799320117260) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 647179) (lf 774704900767711243) (lf 647179) (lf 647179)) (node (lf 10847144907794593103878) (lf 837768498280562732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495621) (lf 9150666047623862812768) (lf 13490495621) (lf 13490495621)) (node (lf 8634112179769926238370) (lf 7969930269934786052116) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 12147990677) (lf 128656551280651) (lf 12147990677) (lf 12147990677)) (node (lf 4228259887) (lf 1035930180957028404) (lf 4228259887) (lf 4228259887)) (node (lf 120410416439491) (lf 5903624711100845686792) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911055) (lf 7453250302382673575962) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868947) (lf 8855247886883911794712) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571348) (lf 1117021362663129142) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 62127843385361) (lf 891813890416492552) (lf 62127843385361) (lf 62127843385361)) (node (lf 3162391) (lf 882796793409601574) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123708011454609) (lf 1053942378832248860) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325103) (lf 8486529204579442917448) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 7453376395475658784780) (lf 14832738461) (lf 14832738461))) (node (node (lf 3288473613) (lf 1008900883591462956) (lf 3288473613) (lf 3288473613)) (node (lf 12416491657) (lf 128655344107564) (lf 12416491657) (lf 12416491657)) (node (lf 127007486189767) (lf 9127657480) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 6272631657866327261206) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6715326495144419672198) (lf 1117015860944044043) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 8855337974269622157364) (lf 16040452263) (lf 16040452263)) (node (lf 1495239061920104460) (lf 828744803935240200) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16174940336) (lf 6272631663363885400096) (lf 16174940336) (lf 16174940336))) (node (node (lf 88521223397517) (lf 7527136356769936703512) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015642742935) (lf 1026932877709574220) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353681) (lf 8191246156226359771144) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178785) (lf 7674755355251759988778) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10268844169) (lf 3506545) (lf 10268844169) (lf 10268844169)) (node (lf 12013854883) (lf 9150449837458353291292) (lf 12013854883) (lf 12013854883)) (node (lf 106115557105825) (lf 1053967670821290060) (lf 106115557105825) (lf 106115557105825)) (node (lf 1826975) (lf 8781325800401094754324) (lf 1826975) (lf 1826975))) (node (node (lf 14027071633) (lf 1026919677798285323) (lf 14027071633) (lf 14027071633)) (node (lf 129204361715875) (lf 9150503889449974857772) (lf 129204361715875) (lf 129204361715875)) (node (lf 57729259986953) (lf 111061009776666) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 999900282413105174) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 101715094462613) (lf 1117024657037197323) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953460909) (lf 1053965470187388980) (lf 12953460909) (lf 12953460909)) (node (lf 990906280989720716) (lf 6125039683181291503624) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1818814) (lf 891813892027105312) (lf 1818814) (lf 1818814))) (node (node (lf 8117414157133615939732) (lf 8412634115505134338072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622837) (lf 128658162794596) (lf 16711622837) (lf 16711622837)) (node (lf 14967054487) (lf 6272568601973985820684) (lf 14967054487) (lf 14967054487)) (node (lf 3440941) (lf 909834889216999492) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 7674737355146901635140) (lf 1204357)) (node (lf 14966579355) (lf 9150620972045170425880) (lf 14966579355) (lf 14966579355)) (node (lf 12953559227) (lf 1080983770222166080) (lf 12953559227) (lf 12953559227)) (node (lf 15101272217) (lf 7453205258689818394636) (lf 15101272217) (lf 15101272217))) (node (node (lf 112710479093893) (lf 102264782127115) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611185285) (lf 8855446047466539712540) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 131957100593264) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714698912) (lf 891813891221798932) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10268876947) (lf 1008911876090232843) (lf 10268876947) (lf 10268876947)) (node (lf 95119232770189) (lf 7084369478396991160372) (lf 95119232770189) (lf 95119232770189)) (node (lf 936859236700815496) (lf 5534653800828964536328) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194347) (lf 6493974574551758274586) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269787) (lf 1053936881005592600) (lf 1269787) (lf 1269787)) (node (lf 6863008549520194945170) (lf 1053954475205165110) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040714439) (lf 7969741112153366380552) (lf 16040714439) (lf 16040714439)) (node (lf 3195149) (lf 792723701350400036) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 999907975907491910) (lf 4630618117)) (node (lf 123705863954589) (lf 7084360458003596869660) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691405495) (lf 9150666030031676768320) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253801626) (lf 7674611223571009454092) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1433745) (lf 1008892084880637963) (lf 1433745) (lf 1433745)) (node (lf 15503515811) (lf 8412526040109193527340) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311429) (lf 1080992568731107428) (lf 125907840311429) (lf 125907840311429)) (node (lf 195720049893412) (lf 1071938082557460500) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 84022336846697872777953286) (lf 125358956118023) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468971) (lf 7527136372163099492404) (lf 7449468971) (lf 7449468971)) (node (lf 981897982156300482) (lf 6493920521460625080328) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856913457) (lf 765696606027989018) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 981886983818403986) (lf 8486322012608304431128) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1499191) (lf 1026926280639807552) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 101164197412872) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293463) (lf 891803992664358950) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 8265006124671624773776) (lf 119859250954268) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7084410014100092207262) (lf 8855473093253559795784) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195727) (lf 8781541968785162420236) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 5435957257) (lf 128654403534855) (lf 5435957257) (lf 5435957257)) (node (lf 96768164659336) (lf 8412580083304722071596) (lf 96768164659336) (lf 96768164659336)) (node (lf 15503843527) (lf 93467883945996) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526599) (lf 738672809240461334) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 48929945346069) (lf 128658162089995) (lf 48929945346069) (lf 48929945346069)) (node (lf 62126769446959) (lf 8486421107193269551156) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082829) (lf 7674521149379438624776) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307046488) (lf 738678306798600224) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 103914386186389) (lf 8486367048604578218008) (lf 103914386186389) (lf 103914386186389)) (node (lf 855785096552431766) (lf 123159933567072) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8855446076609906933904) (lf 7969903241739952013320) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195173) (lf 891813893100847152) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 8338730055520019054755) (lf 1053952274437046300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194305052832) (lf 8855473095452583051340) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585320401457315920) (lf 6125039689778361270292) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1543675923) (lf 1080962874132037643) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 128657491591212) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57730333745221) (lf 108862389141536) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 855766399552307222) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 119307817394327) (lf 7379400274593406222360) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607917) (lf 1053967669210677300) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376005711) (lf 7231844327605877866504) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 999900283084193824) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 1008926173499752472) (lf 2214846491) (lf 2214846491)) (node (lf 16711622809) (lf 1080990366889279590) (lf 16711622809) (lf 16711622809)) (node (lf 14899937430) (lf 7305586270103599759372) (lf 14899937430) (lf 14899937430)) (node (lf 3178801) (lf 972886383511928902) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 7969930296323065118788) (lf 1335431)) (node (lf 8191210140627843104918) (lf 6641602571436743295004) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559221) (lf 1053965470992695360) (lf 12953559221) (lf 12953559221)) (node (lf 15101272265) (lf 7969732107153134878732) (lf 15101272265) (lf 15101272265))) (node (node (lf 918820095555379332) (lf 1008889888475185176) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15369281669) (lf 8855464061865049227292) (lf 15369281669) (lf 15369281669)) (node (lf 13490495683) (lf 1053967672163467360) (lf 13490495683) (lf 13490495683)) (node (lf 15772459235) (lf 7674728321559367811092) (lf 15772459235) (lf 15772459235))) (node (node (lf 86321931657349) (lf 128655745875979) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915460010125) (lf 8486322028001467220020) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 6272523563778688778248) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 7305649328194964455450) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 87421711769747) (lf 7084360455804573614104) (lf 87421711769747) (lf 87421711769747)) (node (lf 169328347742228) (lf 1080983769551077430) (lf 169328347742228) (lf 169328347742228)) (node (lf 53331750412361) (lf 7453250292487068925960) (lf 53331750412361) (lf 53331750412361)) (node (lf 3211535) (lf 7674737337554715590692) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 1071971067906293840) (lf 11074084997)) (node (lf 106113677893785) (lf 8412526031313100505116) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691372719) (lf 1026940575230492744) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810651) (lf 882806691430170636) (lf 1810651) (lf 1810651))) (node (node (lf 1695879) (lf 1116978477548142603) (lf 1695879) (lf 1695879)) (node (lf 8486322024707295297670) (lf 981884785868062764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151028807) (lf 1117021365884354662) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369781444) (lf 7305604289999667413014) (lf 15369781444) (lf 15369781444))) (node (node (lf 87421443301523) (lf 136354072559627) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 8486367063997741006900) (lf 11879702699) (lf 11879702699)) (node (lf 1053962173398212802) (lf 7674512142180183867400) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657386792662138928) (lf 936849887898239002) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 18143888236557) (lf 918836588766134296) (lf 18143888236557) (lf 18143888236557)) (node (lf 170427993604118) (lf 1008916280176803912) (lf 170427993604118) (lf 170427993604118)) (node (lf 132506252353743) (lf 7453367386077380771848) (lf 132506252353743) (lf 132506252353743)) (node (lf 3162395) (lf 828759099868315690) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 2617548835) (lf 1080966175620202524) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028256) (lf 1008926176989413452) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321423) (lf 972854492306014220) (lf 15101321423) (lf 15101321423))) (node (node (lf 9731940489) (lf 1116987273641295883) (lf 9731940489) (lf 9731940489)) (node (lf 1400875) (lf 981894681472860204) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 118756651761676) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857387704486) (lf 7453250300183650320406) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 18143619751945) (lf 128658296594534) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681342992) (lf 1008926175378800692) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510062301381) (lf 8781325793804024987656) (lf 121510062301381) (lf 121510062301381)) (node (lf 2040024) (lf 7969741125347505913888) (lf 2040024) (lf 2040024))) (node (node (lf 88521223348365) (lf 7527172385566955733016) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526455) (lf 131956026589296) (lf 12953526455) (lf 12953526455)) (node (lf 14564237461) (lf 999873891047030792) (lf 14564237461) (lf 14564237461)) (node (lf 3227943) (lf 7674737344151785357360) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 55528894275619) (lf 8486421093999130017820) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 9150666036628746534988) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401054597152) (lf 7674566191972782178324) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 10403094675) (lf 105565599039499) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 8486511174787770613804) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 11006705700) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 882787997316579350) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 119307817394325) (lf 8486204919017992585240) (lf 119307817394325) (lf 119307817394325)) (node (lf 16174686353) (lf 8855473082258443518004) (lf 16174686353) (lf 16174686353)) (node (lf 7449731147) (lf 7969714090555602108424) (lf 7449731147) (lf 7449731147)) (node (lf 3293443) (lf 882793494874718240) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 1117012564556840984) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559963) (lf 1117024661466447984) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777753) (lf 6125012663782550487052) (lf 1777753) (lf 1777753)) (node (lf 3391797) (lf 972888582535184458) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p33887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15409d413780aa04da290c07d0a41021e03b808685c701ec171480d90f620323ddc87b0f75213e43d8854906f221c41b47ed910e1fb23e3c8870f8d1de643987788f5b21cc3d6482f910644f240ec883105d206e40e881a900f207440347f5903a1fd2426c84f109920f6427883c8f9b213c3e6485d90da217a41dc86d1075215e4368856908f222442e481190222192421c8111085208642388628fb3211c3ec47d590c21f523bbc8850eed1f5e44288208f0722143eb40138f06004a3bfc77f00251df63be80128ef31de400947778eee004a875c05721d506660fb8198a183106486050a180924282831c0eb20c50afe02f82be89b3018426c414f80ba053a03ac05b00e944ee0b7913aa0ef010483b504980be41228b1c351225105d602e820d02ea053a3f0c20d00ba05ac3f0419980f203e40de8198a2331aac01447f190da1fc2881c0d5223107b6210832083d707b43b281ea8c3318643af47e58fca0b8a3f3d1030fcd458638b8770901f211c40751338eca11ca3dfc8830f7d1f8e00991330fc5457e07b8153026d457607f8028a2b70834063515989a217e2892d12505c5143e020850e855f015c15747a38be60f62058c7a30161210602b8840a2af03c42c480c6a2ab03c48a9c58b018d45461b480c6a29f0dac063482390461e2a438c871103a206c230514d87c60f428a5c6510bf943ae19990ea904b2094418c8851061452619f80c686f30de4063514781da094a8a2c05f0682031a8a1c3b9000520fe01580888fd31e3c3f445b5907e16d28a0c5c7018d1e9e3d380b08f3b02c43ce88830f16019a89fc05302b204e289ec79d016143be87782aea20f014c883406980a601a2883c02f00c543e60ac80d3065a000a006c05321cd000e0299107108e1f8c156800d000643e2883c0530f261edc883484181f607fc03d83b9033221043e1c7b30f8543ee00980b121f61dda3f5c8470fd544ee07e9126905b2044416479f8f3e02c289cc3450e8d44de89a8460908303ec09b42e180f60b823cdc84110221e6a88bc0e30636445a89ac879102944ce423877ea263176433c487990f621e23d2c7a5016144be30b8694a11f054c1ce47e58fca423c1af512d85820f42895c6e920a544060709100a2531634063510d81be4432893c05d04320f1c0a75125816243ec3f3512391061f923efc8730fbd44863e9878f90e61e3a88cc0572231447e077869104b144761cd911ba1aa1d620bdc03d02f5446601680628f2f22143cb50e9a1d20d8288bc045013944563ee9113910a1f9a884c057221144460fb81bf0162021c3ce88830f29443e067830706c1443601d809c8f431e84058482790e6209a885c7e3108e20aa884c263055d441e0318001026d44163cb9103910a1fe23fec7fd01611ece43987b28ffb1ecc43987a08f031e043fe510183be21aa3d7c8830f5d43fe02a802f01a60564873c0630162439c3c547c590c21f1287ac50509751f6e87a87daa1fb0d341ea47c1910a1f02411c883104543ee442879e90671f1443088328f9f1f3c119423181b208c405890e70f9d1dee05887a10ef61ecc09c47e181fa053a3dac7b510c21f8287cc13700c643de3d790f591061e2a879c7d10f5722143d550f18f021f8a877c7e301621e043d250ed86920be2875c263055943a605887f721cf220c3ce486b808602723c3c78710d5427614e909ca1cb1c743b650e38952438632585e2a1bf183c3b1427184de09c43a950dd80de064a86dc2290cf143660a383d4a1af02442b750d590ee1ffe44387fe8f0b21e43c2881508b9434e1a9845ca1a30e141d750cf84d600a2866c22f08bd20264448808a19708b422f50c98c22431e32681230bc9431620c83ed2181430e039851aa1830e1c09483aea17f19043b347bd8b8e1d323c4c7890f7942f6207841107260bda85dd0b50ea542e63e4880190f6200285bc38106da031a85ac023004a1aba859c27506960bda858c4230ecd207e1a482f48eeb0d1c17b449b8936004c40f88830ee942be320852d0acd42b63ab90ab8cee176643c887b109517462e880b90bb142a613482670825429e207841304ce42961a482f6a14710f420750a1874a0404099506f891241ba84fc58f091214fa84ec3e92137107c1d6509982d6425e07e8132a127424c84ad0950dce1bcc63c509598fe1ba463b509398e631c43768c6ca12342446ec84e71b9942468438ddb09d6372a847c8830fed423620d8412a11710843b350898172030c129508789fa13946e8417b80b6039c0bd8074a10b21843da508388320e1c1d65081817e00a2135c26904d61d4a83fc5910a7d41f63a3874f068a1664063507b8c8e15aa83cc0e7041a05cc129507781ce016c0c3851100e921164418844a0eb191c2b7425b816602ec12b425584b602d412a50738182095a237c46f20e303b41c1506f8b1e14da836c68f0ecd1a063408766a0d70a743625067890a419a834c58900c2141424184d8a0c71624831450b80b6162428584d88a1f016c075850f00e9419e2aa90658b0e14da831c50b0bad0a4e152829300514186302875aa0bf193c82ec4290ecd416e21190598c9e1d9a82bc34b05f1415613682f4a0a71d64828c6b710ee214e4438852a09f191c3b3504d8b76172c063504b86b21d0a824c26d068e0afa823c359061141162d285ab18d5) (ReplayFast.packedGroup 6 0x491e2109246a53b1d9423d529b8e2e1d3294cd0510ead4a5e30e8762a52b09cc13a8752a5271d4c13a8412a46348c4214809ea52303c42ea528f8a7214fc946c6410c694a2e03e857d105d4a2610a840903614a1e0769285841e031a941c0ed0422031a940c33f062249fe13382f4a4c73e0c8068fe124fe083c931527f88e2119c7ee527d807e01d262bc6f70de6315a629c6ed0de21ba4629527180ba49c293dc6490ecd49e682482d69bcb15142a18de4a4ef1cfc93ac78710f949ce30a875ea39f473c260527180c217ea937c5970ed53c267838f090d963b62936c5ed09161dac36b84d8a4d717b436e52698db60afa933c65b0bed49960ff80fb0335498e1a18456a4c3457c3cc5199819600ac77a86890ba606ec8cc525f8072044a92ec349018d1f0e0dd87c2a4b7041c0dc477b80aa1dea170c26305c11f0e0ff87c2a4b30134014418781ce061c03a52358d4e1d4a3f3c32b06be1f9c1705105a20a0d823fec58f246904ee0fc87fd0275495e1c28427075d495610a84090692115a929c42d05be1032928c0e30141493e4008814a49b10dc1c6840ca497193c04d81f4a46709343229232a493214c35b524786de11ea922c3f30ec5490e14a83aca48304a41f583aea47f19143b3523d8c8a178a91dc0ff036148e6307922ca46f03942ea523589121362919c69b0d2a11ec8c78474a4630394050522f900e0e6a1fbc3f70ec548b631f85e4a45714b48e0522989221542913c8530d6948961f583b4a44712cc2f45221906e212290fc37d0e91487625685e6a437107c14e83b4a43301cc0ca5217883e1d9a90ac3850761484e25986c2a423051c1e9520f85da4232906c6510c69482e34f8702a413091c23a52078c8214b431951f58c8647d2902c6a10d7d480e0a386110bed48062ec875aa3ff12b435f51fd86fa11ea8fdc22f0cfd47e609685e8a3ef1a8c3508028a3eb06a431a437986ce0de2878c41b0ecd251e3918721018e09142e7869691eb1c8c06348bb91ea22ec4a3865b21e21daa8f6c75b23bf44d422f4245848a08dc0634953825e0eca49dc3590615242e1a8873291eb22ec4a388f51276470445d89470cb2254c3b7876b0dfe242a675c221038d242e03c807b19d6242c4b0c3ff0ecd254e3b585930e6624761a8876e91eb18f449d48d585da1c1245dc961117647b448e890b0ece01dc03d91df083610643e588d511ea1fc418682790502254c8f9c69f0d8147b6485893b23d710f44b2c6650edd24b6176840c917724b48f588ba925b47b448e91e10f9620ec49d807d00ee190449691e90a9e25948f8c59b23df1c5c3a351ed80f201f4485843d0ede24ec316862b19dd47ae321893aa3d301f403b91e4a3cf0dbc23951dba3b61f228f2c5a70a9d478e1a9822108ed478603c807723b9477e03c8077083a22ec8eec22d038d476e43c875aa3b3162c2e780c6a1e31c5c4b0482b825e1792004c0571056209c87887a100120aba8ebc07d0afe20ba8cac0e1018d41d63b285669e8b190431c4ec1808e027a75ec53b0a7e121483a42039d7a07fc1014ebd9d823af41038f449d83081410082091d813bd607791948407080c1008ef49047208c0335153842203bc8a951d5838602128e9c6a50e0510ce4078432a3a319240fa51cf904601928e6c63d0c8e06cc00b809ea39700ec04f46638cc618ca8e4c213020606c28e3c213238b05bc0a751c3840a0ee409b51c18c7a195431951bf81fe082c0e681b0a37b18cc0da51198d5a44628ddc6d70ea546e6357875283c707940f18766a36f19343b351b58cb61a4a892c48b0ea50cd603d8335224a1e9c008882d905a13028d9c4270759449603d833522491ed61dc80f721d61ed409b51b18b1213620b5c1df02d546be390876aa35b018406351ab870a0eb28d4c78b0aee20ba8d3c05d0432031a235c46b0ecd469632d876ea34705bc09951a18436053a8cfc72b0ed5467634f86bea3371c5c383416b82d609428adc05d22b546662a08086a32f03142e951958d12095a8c9c21d08ad46463258766887710ec063518f868608748aa518d8c1a438a38cc719018d458e10c805d22c5462e34f8708a24344841195189876e115a8c3c64b0bc9393e72786cd1cb546161cd87ff102611728c1c675046546062c485d2a2ff03940f48563013d45f601384ba8f9f20bc3e745b5905e16d28bdc023054d45e608c828d00511f0e09c87c30335222644487a88fd31fa4170517784d60a9a8bac59722e7120c26c517188ae0d443b5516f843245b607e814ea2d717243a751698b821d3a8b3c0a10c9e108c0f7516583c60272442c023020a0ebc153478f81f607dc442879480d31e3c034515f8f1e018a8abc483097544fe0728561014144f603191118f161ebc43047e580f60c0413087e4a21703bc12950f7a1ee018a87fc64704ad43e62438752a1df196c3b550878f1622263d78138910f03bc2e948858f7e066a441c7df0559130e88584c28fcb0cac3f2487b80ae43ba439c0cd222121b60fc90fe90cb07e48af486380c2455a430c1f9227d217e0fc90f8907f01dc41f485589fe421a033c05300cd018e029806280cb014c03242ad80ae0ab2044c0770111066e03c819a833b01e40ce44c380b2130a042c0770109130602c84c0898b016426242b180ae0ac209ec055027904e602a81388277)) (q (ReplayFast.packedGroup 6 0x18426d933100ba140c27d84ef097e3e0c2ef81851df2056498b88a29f0702fc0598061205a20fe98f85d6897f02fc05980611f0504ee1d38f1b03c2136c05f80b300c204ec25f850309f620fc7c1cfa1203240b47c185d302fa3ebe992931c9f4301842ef81851efa1774731483f89f64cc4030805d107e177c0c28ef902b23eba41fc0d309f6140c26d9331017e02cc030805d1e06406481681590ba615042b08e530056018c3c68797010e20fc1168fa11f5f22ac37888a69f430bfc0308015003e12cc09482a71f42237437883f1123512fe25f8e5f8bfe4cba25fc06100ba3c1c9989035030a17747318f8502b242b4455413b874e3c6c0f084db266202fc059805f00ba014427184ef09da1c4472f90231f5e408481281850ba6192c7318f7f01a60564672888b0d9e12fc09d90270ed2402272fc4ed09de0e9c78d81e109b602fc05985df207a174c2af8e5f1f1a05f4731d3250ecd397e276933109b60e9c2ef84ef017e02cc0f0903d0ba6158472f80cb0aaa40ec2bd807d00be3ef4820805d09c61c44028815919ca1b3c09d90430ed2404a672d0ad12cd1c4678885df1dfd0e9e78d81e109b602fc059805f19ca138c27784ed1d623a2c75085d70ba615542b0855f0e6a15047568deb00fa15ec240802b019620941d387111d6d0e9e759805d1cda017c74593310e8a3a4c3b3832d074e23ce4798fed1d0123ce0288e6303f2439a1d3c05f00b6259c16b875d04f20e9c43b92bf11e52096240857b0d8e209426248a391561bdc4514ce580c2339299ac0bb01664d327f6c18926493c6e0308f1b1d2e13bc74d471186761b3c3884f1b9c0a018470ace150a0613b47fc4e159fee13bc8024e0580c2332e2ef896d92da13ec2718ff892db3fb42778ff28b3f138c7f841e180c2016c2cf81e11b5e14047fc45ad8b5a3c6c0e08e148b5b070c0de8e0483c325b427a84ff0b3e018402e85ad02a2332c0f093350bbe3be40ac8f7c83c302ec0598253264a07843b34ccb8b5a25b4280859f00c2017466581551e0d332e2cf896d0a0201847544899a44e1d722d6c96d0b3e16b466588990a0213fc030805d1e0e40d47548189005a03dc89e8f849cd3066475f489989ea140427f859f0b464cc403088ab11321d7443b88530d6a39a445152238c96488a734c4b32035373e2968702999725b427a85010b3e018499785df203504ee1dc8339027525b6030859f00b6332a454c25f2625167e99885ab0b3e25b427384e50eba21fc42684dd09d2016c6ee93391b8a177c6a088a900b6139c27484e50c2237722cfc59f0b5a373c02d84e709ca13a46ee861109ba37142ed93390bbe350407b805f1b32166c3a38767264a39a40fc815326860ce43b48dbaa69b062412c5131a2621d72412c8250a414d2e240852092bb0ea4211812307f1237646e88f9050225729a4c877268f1ffc1cd4cc580b633126b0d3471a3607046b05347838606f468c534585021aea454c8a902a619e29a1c77b0c22222a9a0cddf1b5d4cfe030805b1b5e139c6db533d87ca1d8299dc76907b14ce6030805d00b635742738d529cd3018402d8d8109ce35e23ebc41d1cd1127624e87d70f194cde210837708f539f602e805b1cf9377e27484f51fd9373e030805b1bbe40dc2808dce9bbf13a42738ddea66b018402e84e91e0605647c148a9913e16ac4545333a45e1ada998c60f0ebd4cbe030805d0bf14cb66da815b1a9d39f67338e7d1a72017402d932b82a6353a73ec05d1cce016c6ba4e679cfa05640af8e669cfb39f40aa8ec6a653355c0a98d3ea64f05547755325817602cc12c842304a5492e214924a9cd3190c0d481ee9cc7018402f805d02b2057c7318e690d9a39b27bdc3b91ef539ae0ac815f1cd54c8e1ce93219002212a98fc06100be1c74371531d8abe1d9a98dc43d082e11da98cc6430ecd4c5e030805f0d3a1b82002c791105213a4260800500c94c5637f87010db94c4e196887aa6230e34987c41b081d0abe19d82aea61b04cc985c64d0bc54c2601d80df00e94c1e84084d8a60b165c26c53038e4e1a9436e53018ab620d62428536904303e40e0819a8e231484388882110694bfe04e80a120b3107482c52fd81c2073c04e52fb891a1d4a97cc1d524754bde32092f58a4a198a979c4b900921b0a978c22f25df477c3ae52ed8c261a4c938904ca5d7093c2e28696a5d330bc3928c32a5cf164c37d848d0a71499e32d90ef234a182c95492a124ce1a4c3f083cb0bea178c8dd9068a49b105c92652e580ba016c126818ca44f489c43b52e3882e1d9a970c71d0ed54b7e1f28762a5bb192434b52db88861dba96cc6330ffa17f296bc4970dee1ad296ad2d521ab215c35b439fa1aa0e7a96ac803073d4b4e107925ca5a30fcc3b052cf8a5a15b2966c69d0d7d4b2e41e8858a5930e2c08e83b2a58f12842588028a58b188491652c3808e0292960c84f10d148be917885aa57f1ffc1cf52bd852a0ed295dc4d10dc14ae6328867aa56f01cc16e52b59f8a391c1818fda9dfb10b43b64dfb860e38ba6facefd1bf6150c6fa4efd8a8a151c77e52b38c2a1d8a3b8c6510e161dc2739c37d0e9d378e73e8e73037e378a958c39d100e4abe440875aa55b215c40152ab821e0e72954c6450c161792953c61d07ed4a9634e8752a547199431d52a18cb61a5294fc4b3054d) (q (ReplayFast.packedGroup 6 0x364c08580bd00a2005400f81bb24960ee469385610aae36f46e4803908fe0444131807d0efa0e646ce825f05ee362c8ce82a684c701ec1318776877300cc09ec0cd010d044e030805b0152373402e8d5301ee044c99a845900b6018402e8d5308ce36e4102805f1b2611c46d3832d077204f421987b68227018402d80a90c163732054c05b00c201746a981570bfe042c05d801d115602a469381131ace06cc0ee85e48227016c030805d1aa6055c08588ab0152349c2ff80b3002a044c8c3809e8227016c030805d1aa6055c07b87c28153016c030805d1aa603dc0548d6703fe22243e840a98066016c030805d1aa603dc02f8d93017600740d981b90376044c3d487ad0f5e1e648e181391b7202a420480851a7a3672455c5ff24591f4601981c10225118e05d801d03a20ffc0d8401180b6018402e8d5303f203dc02f8d93017a02ec028801104661f4c3e887b30f8221948e183b71b72118c22b83ff0332359a008c06100b6070c69380bb0166018402d801d002a06ec0de88ab01390026366832d01b20024262800b00224c4a6b5c06100b635aa6bfc06100b635dc6be84dd1af13336030805b199a35fc6de4ccd99ca33326bfcdcb09e637426b5c8a31b5d34f618183051b4e0b2c6c54ce589ce3392666cccd1a7713746e2494d89c23572015c02b0ca22532699c1591a5b44840314d2ba02e140480d4ccb82b23bfa662c05d1dfd257602e805b03fa081c6a2494d80c201742fe4945817600740dc8941883a06ca418c8310a412486116867e923713ac27b8dbc905320a480c8503203520a627c882891f3138c27784ed204523ce14083a1255a1aea46ec4ed09de13a481e48bd8666442201ac205228500ae01580350cb649c2455cd67114f106c0d847f980be22f23c1c7830ff1137e6e884df1b8920fe41f8dcc904f446c1ce47118e4a1db225fcdd50a8e34aa09dc1a9071a103a01ac60b005700ac01a9331104e4cbc09d8945097e138c702894d0de2061444f81850bba177c2ff805d0e2205647318f7e897f00d4413813b128a4cc44a686f1265e00ac26d80bf0166017c02d85df1b6e36646e281850d9e13746f08ddb0bba229a09dd32f104e00d401584bf2662253426d80bf0166018402f805b0dc6177c45181850bba04ec6e284dd1bb6229e4ae85d6914736dc2708dac897f018427484bf199520fe6e184e11bb920a627d9034904f209c01a9331129a00ac030932f105220fc28086f112da12fc4a2483f905200ac99785dd006a1844030805d113e3c1c0ac8e631f0920a601a9331129a018402d813b1ba1209e01585df265d1eee43e875687531ffc1ce416982d213fc280903482d340b428190308057018402d802b1a7605a475185011d5105a6015803502d105fe32585e882d3016c0308d3b1d4e3aa42818ea50d0a4cc44a6813b8de21bdc09d402b806a136c05f80b300be017466284e909c613bc2768eb31d623a8474d8e8b1cda3ad4342888d0bae174c2a085550ac2157c7568deb0af6209401580cb128a1b3c75b87450ece3a4c19688f28277251498b8940806b016c33881e102764cc401a81691a7d05f64148827210a1e84003813882d3136c05f80b30ba6150402d864b244617a42aa8d3d00b6017c69980611a76350441286cd12a2259a01ace5f0ce24cc409d81e109b602fc059806100be016c01a81691b9636bc6e685d70bbe06142ee817d02fe0ea437188a7045e246a0bfc05b00c202fc33880b309b6372c2eb8dcd030a17742ef805f00c2016c6c98dd107521b2c6e9417d803a00543b39217084604ca01ac1e12662017402d80350bfe1804301883f11560884091819307e2228a01ac0350276078426d9331017e02cc0b4817f02fa23e449085d71a5a237436787ba9a5b1c2c030805f0d921b8c453822f243e246a490c1e1027600d40bf817d11f2017c02d8d951bb21b3c2ef8ce50f7523e626d80bf0166016c47c85d71bb2177c69648f980b623e42ef85dd12422574696cddb19cb13846e0495da6620ea2490cde109c2371a1d4c06100be017402d801d002a007c3a28767075204cc214895d05ae17f415386bf0ea24cea47cc4db017e02cc02d801d002a007c6ec8d8d1bba174c1d584e10266192c6e1876708524a7a46ec05f00b636623ddc70b26620784030805f0dc633920bec13b00b605f20bfc13b00b605fc0bec17d1b6d05fe09d81e109b64cc405f80b300be016c0c28dd91b2e05fc2e984e10d9a15046e185551bae20944b384b312a105fe09d805b1bb905f602d813b1b6a13842ef8dac82d3016c33e884b10f21eec0b4817f10e500d609d81e12662017c02d8279006a20fc33e884b10f21eec0b482d902fa21ce3ad88aa907f180430188ab025223e4991867a82ff05f46da817f1ae905f60c2817d1afd00d613c813b09b602fc059805f00b620fc2eb80350e8a0b5a0ebc69d0d8100d626d883f017e02cc2e985d704f2017c02d892105b2017c03086e30a8209e4998805b00a2007400a932f0bbe061436285dd0ece0ea4099837303ae079c46e89511b3237846b58d2d0b060cec03c803510e5254637886f712a1248602f8279117b016c16b48a3917a08b4490483f83c2016c66643a78672450a09dc3a71e36078409d932f097f12fc26d80bf0166177c45184e3107e4082451c061017e02cc41f9030897f) (ReplayFast.packedGroup 6 0x3ed4806832d0069078669584f509f640c20e8c0610216136c05f80b303a207840b485d30d1e17920f2c2cb0d81078623893350d1a07da0e8c47105c207941a9822100c202f405d80b300be017400e81f702d21d9c0e8825704a23bd42e1815108de0c4c20d83e30362115c0f082030a063edc7838fcb0f6a403a0e8c429037601840b4847105c207941a98221017a02ec059805f00ba007c1c187670b860744992841d02a20f8c17a845703c2140c7db8f071f963d34420900e83c3018402f805d1e06394c9318fb5019607820fbc1e508e2018405e80bb0166017400f8189266a09443488767083a10a417a82cb063214047808f9f1ca207dc7e4431980c201747838fa31f9639540fbc155060a22420f2c47100c207940fb820485c302ec059864f21fd08160b48561105107de05d80b30312078c12841e58166005404f80a103ca41720f0c205074d000e001806119ed00e678085011e0d000e01c81e100221404001802b01a600b41dc81f683c319c40f041f780c20174783403980720044015805d00c23c0407b815f01a600b489e40b181ee4442001c039002200ac0af80d30166018402f805d002a06ec0e181bd00063ecc7808e511e9607e404e82ff0162445c18a8f9f1f92441c12f83330fd102c600e805d00c23c0402f8fb31fbe07dc88191430f16402c891928905c23f22001c02b0376004428080b10386018472a80030166005404f80bb003a42fc0d941f780c20074196833906663f749448fc0816306f40308f4c800700e4008802b00c202cc02f805d002a1d940018697016207dc0dd81bd07fe13d41b085ad1e4a3d1c04f809d0ab60c6418f8f491e5a3c7c03e85731d7e0ccc43643ff80c2394418e8f4a877307e469941f7802200ac0af800300721d9434b867101a600b4030805d06c2018c3c887d5046607e40fb8ebe86c319544a240b180721d94001869b002200ac0af81c30162107431088948163185c44740038072000c008802b02be034c016806100ba018c3c587bf01623c047a581bd24c902c6008802b02be034c01680630f161efc030805d03c239a4069802d00c207e469981bd19d9000e0088061063a000c72885011ca9000e01581c3063a02c40fc801102be034c01680bb00c2017c00e833703c23ecc00181b108060ffc7e4900b0666450a001c05f00c23ecc0fc815f01a602f405d801f083a10a421182f51f920ccc8a180032312402a19bc1f901a634ca058c02b00c201747748f011bee0784058431d817602cc00e801503b6229c04e40b1817a018402e801f038622d420e842905ea233c76e8303060a3b8c1658ed48073136c05f80bd017602cc030805f00ba007400f803903f207dc0fd81fd1d7e3bcc78280b1128a0ffc31881b10ed2196421485d705ea1c1c98f8f0912bd02c601c81f900ba01840fe8f05002200ac340805d00c2057c069802d09b602fc05985d30a823c1c27d8ef900c615843c68df70f2e04f201cc011005600b426d80bf017602cc030801d0072174c2a080b1063a1d9c32786410abe06cc2d6833709f60d843cc813d1ca90d860af80d3005a457a19bc06100ba392c77c8f470f1e04f218ec0bf0166136c2e985630ecd098e930813c816302c426d80bf016600e42e98541002200ac0af80d3005a018402e80630f161e343d78797027a0c746fb40b1817e02cc26d80390bae174c008802b02be034c0168061017a017400a801f0ac2155c031878b0f1a1ebc058831f25fe0bd41318ef9063b03dc4304263805a018402f805d00a213ec7db8f0720563f2c07b83b88163034c03080bd0166014400a801f0ff20dcc3a292ff05ea02c4131831d23ae405427d902a863b407427d903884c70cec1998fcc8163018402f805d1db23ec47d38f911f7201f419b857f10d900e6008802b02be034c01680b10071044e34587668163457c3e940398ce20044015815f01a602ec030805f00ba007411981bb038600e471285ad1bee06c405883ff080639243da8e32816302ec0dd801d00c200ac00880390b5a06cc054c63d0ecd00e60dd80b3002a027c32385610aae1d9c05981bb002a02740de815f01a600b405d806100be0174028801d06320c7c20d81b11e923c7c7968f471e4a3afc23f910701ee098c3c6401180c2016c01580bd016600546d780a91b9a044c6bc80390162372c3458011019a03646938da70ece11ac18e92310b860e0a008c68b0ce2016c030805d1aa6054c0088766816319c402d806100ba354c0fc80f702a604e43d987d3017602cc06d8233002206ec0e181bd1a4e359c8e687668073016c030805d1aa600ac6d781131af207e407b815302721ecc3e987b70f0242143d884db0072372c06d81e1046606ec0e180b11a4d078633981e08163036c02d806100ba354c0fc80f702a604e43db8781210a017c6c980b300a2005404e82ff086636741b083150b5616846d3888d065a02c2219c05b00c201746a981f901ee054c09c87b12226017c6c9811186660b8201cc05b00c235e405f80b30ba6175c39a8111086600cc01c8d270ac236f2219c5410f2e016c030805d1aa603dc02f8d9300a204f469385611b7a155c1b08dc91b3a0ee623f826286c302cc00a809d05fe017c030805b1b260c546d3832d01b20d8209ec1c3027904462a087ab0f2e016c030805d1aa635e40a980f700be)))) (q (q (ReplayFast.packedGroup 6 0x16c01c805d198d004601c800300ba016c00884e31299004600880091fda017402d8039000600ac26d80bf016600546a28d51003a355c2e980350a82155468b8d550066096a00ec0392671005602e84e909de3c3c277805d09b6080c6628ecb09b6017401a80bf0166174c2a084ef005a034c0af82631bf9002601c8003005602c400484ef0d0a1a4402e8015003a07f4789401d80ba3b2a00ac4ef0d22017476584ef09c6136c02e80151dfe017401a8dfc802b057c069802d0ce2070c696400981621a14348805d00b600e4001802b09b635146ad895d0226005400f80091a2d00562c0805d00b602cc00a803524620c746a885410aae350c23e8d5501f206f429088330335002602e805b007202c408986910d0a356c4ae8d450d1600ac05d801d006603346ae800905fe10a420d91d503621e546a187bf1041002602d803900ba017c6a480030d9a160400880bd016600246a3825f115221ec6a6833b08d60e0c3a28d5e8013016c01c805d00be3524001858100220b2c0048d4c8163017401c805b01624ce46ab40b18072017400184e919d100e6001823309c613a427780b120424cbc00884db040600ac058810b09b602fc059803902fe174a01cc02b0466055400184ef09c600b4058932f01ee136c33886851efe034c1028038846702c4119932f0056004400184db00b60c7c0a983610866166c34883a6886702c466643ff839e027a1d3c43309c235da1b0c10b09b602fc05d80b30bd2193432582530ba635fa18fc0b1046600ac1b0810b017602cc02d801d002a17a4326864b0c7e094c44781b3013e3582058c31f09b608cc9978011000600ac08580bf0166017c02d83a707fe0554219860f08c611bc6b78d7d0d9a259c4a884b3016111be2ed92a91cc5118e26d8021002a118c98b84ba88c705542ed87670216016c2a092a9264a35f42aa88251af510ce02d8ddb040636021ffd32f0c1e08cc1d3831f265e17fc1b0889f10e60ee60fb887e874f0e9c0158153265e17fc119933110e621fc426831f00c201748a58676874f00ac0a98233113e0d86155802a863f000c02d84e909ce333a18cc7dd05590aae08592a884b704f42bd84810f2a207429042338c224cba103c6310365062e0fc818a803f01e403b807b017a02ec02d801d003e081c68c8d1f08060bd421481b0840f01e403e80b300b6005418e92310aae35a201cc1f901ee00e43d987d30466070c726420581a600d487b8039807240920fbc84d0cfd0746322869a831703643bd415788c219fc028c84d10310046015805b002201440c5815502ae36d20c5c0510006017402d8d4f09da3bb2028c02b0216004473e815100b6000c26d805d0316353c27184e91dce0144993418b805600440aa8d6b00b60044015815509b605440858e7d0316014605f80b30d223ebc2e9401180b60044028818ba67e36ca09bc62104a1021e42b87ba80a3000c02d80510022228a028c02b00b601740088d4f01ee017c6c8800309b6014401a8d23031615042aa855f1b6215ec24081371aea20c43d891c3010e36ac0ff8d6508c61d9a043c01100b600ac02e80871a9d04de019807701ee07e409e80cd0f321e543d98779105e0aac09b418b8056042c26d80bf016602c695485d2806b02fc05980150ac2174c918923e8023000c26d80bf0166018427484ef0022032c069896d1c2a400c7238f790ac21a442e94011805600b4031800309de13a426d80bf016601843c5881d12da385480180110d22174c2a08555200215ec9a540118f161ebc3c6802b005a000c276810b00be017402d80510316222c05880351eea3bb47d483a710ca07e407b8fff0af6120400840b1805601743c587af000613a47b98eeb03f2021e07b8138802300443bb403580b600ac085805d0316136c3c68797000613a401684ed017e02cc04385d3113e15042b080b1006a194499890ab10e502c6763813d1be5021e3c887d500560174338868b0d0a1d9c01a8ec71dde07f411981c3037a37cc18e8eba806b00ac3c587af01ee00d47bb8039840e04e201ac0b100550046155882e80070184008803512da00e4008802b00ba018401a8ee902aa000c01684db017e02ec059801d1ff214047fa86910ba615042af85611c82032c031878d0f2e021c0dd81c104b63cec97181b0807300440308e15006b000c008802b00c2074401a80391fc2140c7f14039806a0c64001802b002200e403084db017e02cc00a820502d2174c918906c807300e407b815501aa042c26d80bf017602cc030805f00a205a41b083a703ee140c7db902b065a440c3c5878d0f5e1e5c8e1900f08ce466418f903683ef055406a80bf017602cc030805f00a23ed40fb9029065a440c233878b0f1a1e5c8cc831f20650e9e916906686c339542818e52863f081c945403980c2017478185031e0d00d626d802b0022000c101818903a2018402f803902aa03dc445803508ce4cd4343831f0a023ecc7ef902f2206081c843431f82aa018402f80511f6e40c47f19037065a035c8818207235100d601c806100be0c7c7db90311fc6403c19680d700690c7e030805f0a023ecc7ef900b065a035401a403980c2017401c43198006004403084db1052080c0f043138c9a17a2170c35908c1080e05f80bb0166062434882530ba6193c73141f781aa018402f805d1e06) (ReplayFast.packedGroup 6 0x7bc0f980e104b14106216876e9b4f369c2b6503b86b2117281cc33f05ed40de33291f4a06b10f485e841120670d2c3b6502f881a40b63e88752a057121429c50298b4e168c62250278b46180433b50258c9a048c31185eaa03b090c23b501b8d461a74983501982164ac2779c4371de6493280bc38d089a103a80ac38d089a1032809c3590b561be4290500f8f6a072a806c5a70106153a662c359198933560418cd4a01700a41c9816aa0130e4c35187529fff188c50c4fed810633727efc63f1fbd3f8e1ac828123093f862c9876a9fbf17a42f18fdd821617fc9584fcd839a06ca754c7ed10ed25860a785fc87f70fec4b08ea90a750fee4b0864b0ece46bc1fd4fcb845a19e27e4c10b0bc93f0695589969f7b08a40e24fb9821648e24b0c63f12c218d27dbc6a30d7d3ed61408af49f67020c7c84fb18d521d4a7d7c0cd08193ea625a856e9f4f104c852840e9f47192c9714c53845a314a7d0c75108190fee29f876f07f64bea7cfc38d0ea53e4608787b503913e0e02584ba9eef042c1ce4f4d810647727a5c6a3051e1b024b0c9610edd0e7e3ad8279073d3d2631185e49e8f18fc79dc04d009217a24aec95d05ed3cb63c287589ddf0d4c7774ccd8c9e435a30ecccd0c3a17d24aec6a312b93c9615e878a9e3f020c0e54f1b81c20272774c6471dd1211e42388749e270a048954f0986fe1d3a783c42d21a53c161be8472831744e43a740f781ee062a781c2811e034d243ad4ef3819a3bca77cc07f03953bd62e186969de70f7c3c54eef84421182774c5c30d253b9e2e187469dc70dfc8a74edd89a217d276cc22d044e269a76ac5c10e8d3afe140922f0d713aee02280a49d6f0a041cd4eb58b921d1a756c417071a10dc207488d85ee0cfc4464ea98b0e164c3a34ea7808a027a752c3731be53a8619083250e9e0a5c072809e9d1712343574e7d86a63312734c2790735398e16e8e5f83fe0ca2729c5870b261d32728c1af0c6939362c385389c971ba43ac4e49889a1dba70ac3730e9d38161c692349bfb12242c785389bef144c020851a9be70a641904deb890a23726f0c2190bf9375e846840d042a06ca6ead1dd0f8e204a6e9c5870bad373611682271401254621089509b930e7c3ad4dc78bc617942428db9823600a26d8c6f30dee2d3a6d3c53f0b0e15ba451c8a314cd36764f28c490c0e28024f2c6010c0a27926cbc1170051364e11689809b23178c2f2848522b9363632584b523f1362e1ef83d69aff03fc0994d7ba37e1a526b5c22d1ad316ac33f4d67821622426b2c0c3029d3586011802505fa031429f405180a211826afc0230371356e89b875a8ce3051c3384d5986e60ca26abc6f30eb1355615e86e29aa7123429f4d51889a1dca12dc5c304b535162c9834b1a89353e24684850d7d352613a82670d81351617e80270a7d350e37c87569a7b12ac9664d338d3a1b72696c3d31a57084c08181b29a4f03bc2eb4d19885a47b268bc43d0edd33de379873e99db164c674d2fb0a7d339611681ca914f0dbc4534ccd804a17f497d838d029d331e01483950ea5096e1b9874c82d305a412d4cc5873a493c2304c598b8e1d3a62bc4510edd314e2308c4fa26a1d624b6c4d1074d259e1ba832892bf19fc2ecc5d90eb9257613386c292a30dbc194494d896e0a8c36149458416031a47cc6f11939237614c86c2919f0a6436248b58b561482455c2990d8122a643b8756914f0a6419448a38452275244fd0b9074122561a5874a912308b40e2488f845e25ca446c34b0e91222e039818c911309b41a382fc910b08b461b487b852e0ca2439c6e72665219630292f090ab0a6c8bc484181fa221207dc59301f5001606b80048b5b1d442d642638b36098a419c4ef19c920a647c882890631904967482f8dd2315a412c343250d081e10b8206806b038c01a413d806604f2410c41f248120761a792688ff3040c8e347e984223bd23eec3e924351f5620b90a28c630e1c31843f587ea4a5a3e9c04322fd1f4637e90b28f870d1c82a47bf808a0a9a3ddc539090a17a23dbc4bb0bc51ed685c839c8f67169c33b47b186a611da3d7c28106191eb643c87588f57091c96e47a9a4d61d7a3ccc07b00ee0a043cac30d0f231fbc3c7c80107351e2e1c683d08eeb18342f1468b8c3e48f2342c43d0ed91a06221876c8ce3186c2fd4631883210322d6c40f082a106c85945a1a30e12ea2c0c0e122c9157e3a886e08a431d0c93a875c88df0e1c20c840e88c7039405144338b260d2c37f8732874f19942fa43618cca18d219cc6f30dda2fb218fc6f30dda32c218ec6450bc90abe07880ed0d310ab637a86ef0df232d2131c4e903c105a60b4909084b705a46ed88551bb905a646e816884671b9c37a86f318b1081662a8c53189d080e12f8339055907fe06f91ca8337085c91d416b8ea643e4089c6a9005103ee37f928e819b09b43ba40bf841a03840b540bd8d5614ac38140bb81fa0f0c8e240b384ca0afa058c2ed064100e611f842308e900d618a802b808e027200fc07901f607fc87d40158dd20046913875880131b3c157400380ba000c01c8009002213b42778f108023017402d8d5909d63572004c011001200e4001801509c613a4277801f0ece0174015855f1dfd00ae02e8f0e803f136c27784e900ba02fc05985d31e1d007632781f4802b)) (q (ReplayFast.packedGroup 6 0xdd41b280c68f4f4bb43d38b9d175f18f49f0491d887a11dc1ba903491f724743b547a78b364ff487787a7172a23ec5d693eb24e62eba9f5d0ef0e164fac37c86070e7a21a45c5c8791a8523ee87791a511f6173c47a84511715204601e80748f4f172c2e491a50c26196c8b183510bf6134439947138f4e20443895243884a490a9fec58d21dd4fee398876ca7d74bb44dc93eb0c2e4a829fcd2ad21c94fde35f8f4b258d1eb63d68868a7eb10943b353f387160eba9f8c6610d2d4bb647d865b0ed61dbc107835125da4fa60779128a5db4bb45d793eb0cb6185434952eda7d24bb452753e98cb61dbc3b5835127d22e4421693eb044223ec9f98244a5db196c3b7820f0ed60d449f48b91085a4fc45d693eb044223ec97689b90496031c9f9c58d0d2617fc8f652ed972206ec110815104a2117c07788150d2621e42ff875d0df24bb45ca53e98cb64fa43b7533b8eda0d2c99d8411020e06ca9f8c65b27d6088447d876b0ede46bc1a8842d041e4fc40638b9101de1a4c2ff91ed0c2a2eba9f8c24f27c54fbe310831ca3bf477c3ac53ed821e4ac247ac72111e94fae31e8b9ca7d310f45c553e788e64f961a29282a7c7111c22280c6a7c3196434b5087882e421a933c64524cd4f7e039814727bb186c0c84967811e259a9edc7050f861b9241fc829107d4f660a585f8a7af052c9eac5f9273217da9e9c14b07a94f461e982c307b14f3e25986bea79b12dc88453cb81be02829e4c6a1094e1afa9dfc643277d35360af81531a994f1e25c9108a78b0b1c1ec53c38ea20f4a9e0c7c10f194efe9b286390cc6085c0634177a12219340bb8028a77b1a8c14886c0a777082c0dc53b9a10200a29dbd28105fa02dc062834b0ba61d2a152c029034a427a08cc2a502314ed632a8634a6573e7472383051f89399e7338d75265634e29d9c41d24f54ec6259856ea75f129c2f44fbf8e2a1c127c9c7c30dbd37ee7df8dfb1f25357e6af82f4a75b087420753ab834e18d29d4cd4f0a7d4e9e19f83450e094e9619f82f4a38f02d48e353a384ce0bea9d0c387075d084e1098103029d4e7e24280289ca712147298536a73b0ddc194539b86920bf29aec75126b904662138118a733165426c419f833e07bc1068108a72f0e143a950818c8642029c3c141031942060d390812167457431c50818c864d9431a8539034e42020d1c1a30c6905de9ba811b083a069408481ef02ee42ca149c74f270e1d2208cc293271204629cad3850ea5046608c83aea727120c9c4539189ce14046d7538f8e121c6c17a538d8d821d4435086a307664e2e08c8028a7130e241c58028a70b0e3c9c2513f808e44fa9c3c58d0ba54e161c88028a707162c2e95381845e4dfa9b4d36920854dfe2d1867ea6fb4b241d9838900514dee09783b4a6f3352417e537787221d4a9bac64d0052046c2f25373828e0f5a9b8c12107694dbe0a685fca6db04043a9536b8172030c12c5369842207ba9b3c64f0ad94d963218632a5ab1a7c4554deb820a17e221dc4290d3e0bb43828deb25aa10ea9b1cb5b0b462d3a61cc5ab205230e296ac2ed0852026c14c83269bd706a432186350ed2104221dc2ed0d3e1c2438285931bd614da21cc439087541ee1f992b29d7b0a0496a4523a0f63af4291907ea34317e48d085f4a6c3021c96b535f8dd21bcc5bf535d891e42429adc2db24fa0b529acc6eb19814d5e1f491fca6ab4bfc1d65353892200523c2c7850eb54d4638590eea5c3196c970534f8c2e0904950534d887a46929a5cb1505022e1a9a4c41d08a206842075343889e4cfe391876c8c4b18943af533b889e40cc20653398c9a17926b2d1a91ac94cd63a981138d4e044a15bc6a9056d4c9e25185e8a64b0f7c782531d8b8239ca98bc44d0f154c4e30685e4a5ff0a3414d8028a5e30af435384cb0dc14b761f891fca59f1bcc88352bf8ea21b72956c71d25c21d248c78746a53f19b43b55293a06e3262945c37f0b9a1d2a943c49700293ebe80e80c68f170e347d7878a803b025c00e484f850221ca425c84f109549d630785e4a2370d6488d527190260b82935c4910d7146161ac918490b74a4c7d347f58fea216a438c8710e8549a61ac904b24cb472c22e5263a5821d0a927d24f073949863b6924d8b321dba263c4c7091d490633684cd0bf548c681b8c8aa4431bac35b521ba06e3052900c64d035218e28ebd2210a95475687c84baa39b0fbc3b051cb8f0e205a8e3c0c30ba51ea634e87a8a38b1c2c8e1c6510ed53bf63858efca37f132424751a98b2214ea8ccc22f0cf1462609582a5076521be426886ea2ff44448bcc04703e545961ac873ea2bf4b1c361515d8b2214e28a7c6f92095452e43e885d0da5450e2cd86510ced44f639085bd0e8d44e6268851a856f0adc370513787c6436281cc267207144d634e86c2a247134436e51218ca21dba88dc22f08c1444e3288d16a22307bc0f980e10141442614f86c4a20f0d64796510389561afa87fc64f0036025c25b8da6a1f71f842fb50f7a1221032873c60113412d162d385ab1689435e9008676a1a7181c5a450bd8a763f862c88fe0a17311d41658476a1671074821840f041e07ba856cb830df22d32855cb490df22dc2852c64d214710743b3509f881e42461c983950051359684f853b1aca17f2843c43d08e941562d5904aa087) (q (ReplayFast.packedGroup 6 0x410450389f72926282444e8991281a270a44ec6f3113a2284a4c89a707ba0fa44da89d306b21d6443e88810f0e206c170904b0e7e11740fd80db0af210bc3895493a082281c2508a0129262814a5389f707de269c96889d32082281c2508a010d4a1c94a06828713220b0c163835905023e5aa53d2d1267a28143528725291a0a1c3b682bb232552961a49192a94710a48db49f793ee1d8450454a1a6da00a24fbd4a1134e281439291d30d4a1c142508a012082281c37994a313a61dac90b862b13ed528e16f875910ee1fb44e182ed2106264413c9046a943281439286a50e0a12845009041140e1bcca4c899105da270aa4fc4210886479aa4ec43d08e53d167a2949b833618ca77ecefd08b952661409052a92f1a94a4ac4d124d1524e37986f5141218644f153f985d24232934c7250db945f600c917ca2bf010c0525041926a4fe2258c27920a51286250869d0d7e12dc25289351e96331c4e144a1894212c239dc2bd257512c649a93f9140e278c25886f914121ea43928a0489631a74455899113da24d49fc8a0713c616942e884b11fce1cec504875f0ec24b4416389d30dc249a42f690408e7712c44f6893527f2281c4f185a5265912c64f684b1126a4fe4503873b0d3a524c4e992d1115628244c886f913c6457c4fb89a7292a21dc3ad85ff12d952563ff8837073609e418391350922154a258c69d126a4fe4503949313a652544f192d11412457c4d3875910ee1ffc1cd827923e62812250c69d126a1afc25884a10ea642444e15495926a4fe450389ed09b616942e88d14a9270d644558990a923039c12947a98f521daaa47c64b0966178a9f2c59927c95236392876aa4c7498c35d53ad8cde1dba3c1c2d505ae01cc1fc432b842e4eb2143c7250dbd098606a832b04c200bc180835f0f060a1aa45c6f3153550dea1b84430eda11e412488f4a913051c2fc54878c7e1d9a8c7c76b231e1db29e5c765064900ee01d93caa90b17942f1804b2345520e95486450c1651ee02585e29f7f051c0c8420785da10442068751020e081c3844f198d4a3efa0ded47b1e3206f2a40c3dd235551fe38a91d2a8fb0d2c9f4547b838606f279bc07b00f23cda24ec2b7289a00a223fc03108fe151c24e80cb00cd49369268732a8f30d2c17e5477a7c61dbaa3ac64b0bd551ce24b86b4a8e31a4c07786949c070f7c23c41bd9c2606f47014f1983823c62996c7ad0e85019601780649ddb4cb40b281591dd951be0118132a8db4db4099546b884607c2a34d29505e946f610a84092379519e94a881ea34703f48d1502b8b0e40aa732c08313352a4e00b8a929a9b39946a68d36a8cb013401484a728b9518e03d80791c012a4e01284ba94d3009c012839721f125fe549897f045e29a28c1c0db2305410e821820d03dd425e01e9096a8c3039c12c545f8b0a15e433b545780aa015c1df46d58dd21b52a28d30905a545262968f449b2f105c21c8631229211ca577c63f06c12bb60a3819295cb04a41da4add869e02ca463cae526622bbc56e86f915da231c37893f915d12b96a2b8ab126622bbc5728aed0dda2ba426886f315ce1a7446393f70d8209e43a981050bf22bae2ff8f0095cb4cc45778aeb15d21ba4573860d243a2b94a2884c926622bbc5758ae90dd22b9c7a588c7278e365a572d33115de2bac57486e915ce2634a2b8ab126622bbc30684ad0d8a1a2c2f3827915ca042c3028dc8a8a34cc45778aeb15d21ba4573860d1e96515c4639451095a4f1c2fc85e701fa4c32a28c0730a325144963545d809a0a9aa2bd457239a2bbaa2dc7510d81515ea2b8ae90dd21bc45738add28b312b4835544787da511aa2bd44f15ce1bcc37b8aed15d62b72a2ad389005204541d74aeb95d61c74891545388320eca575c6a515d54bb603992eca8a305042fc544f853a075aa26c6a709aa1b82a25c6f32531512609486230bcd511e14e8f4b20d61b041d8848700960454014515fa13a0a741c5838922bd51160979256a88718d431c848d22b951063b58665287f164429b52c18b4a125c39e92c10d6950f615e943b8d4a1b7aa1cc5d70a4e15b2a1bc239088211e2a16c41f285950d629a8632a867105c208847704164fa2a18d04905a950be1ed90d0a85b0f6c8d5542b88420ddc23b5429809a4e7a91bc557246d509e3329364a84b017484f81030051508e36786cb1ff11e760ea81b28af7014c3ce4347868e031a240c57b09021302a10c2f905ea09d4381541f81ca161c2ab809f003614da732c15f02b23992a0ec69f0e09506e783874ca8331c5c3a454178e2e1c12a0ac63f0c69504e2ff875ea82310b4890540f8ca219e2a06c6a511a9502e20e840e800b160c12f8004a8131bfc29c4f498c9a048c7a454078c0a4fb2a02c6232459500e2719020926b24d4a00c06100ba4faa9ffc60d265d4ff6374911ca7d719942fe53678c464d9a9dac15502a636029d5c71724154e861bb8748925b106c496537191aa0bb47d05367895a08023f1c4ad2599080e12f87e30405229e21088a6a6af026c9b351cf884e4dc28c4c41f26ad421621391889a8b1bfc6a240b1883602c2430c63d2769130e32193aa866b10649d042018c7e178a0bec2010669002602a817c800b1b3c26180088003056400284e9210a21840078001239d4f8601f90cea5db134430d851a86cb) (ReplayFast.packedGroup 6 0x37ba87dd0fb0d2909660768258aac7539c89255618bf203f48d0448785e609da1a6c34d057d0f6e22183da88eb11d43b740bb8bca178c02584bb090e120c2fa85f9043602ec3a954d1886e0e34908412182425342aafc43d08ea345aa4ec2492ab94a5e20b949c8e731c2c39c9296a57319949035297a5721dca0b3c2812491014e02a805302cd0f9e1f392968f5b1eb439e555d86f611ea000c5750001556e71086af216a00640994f458a5a3d142f45559a7c64eb447a55578cbe4e4e397876aa4bf12ac362447588ea11cc9f2876c80c301849c94efb836206dc10b86329b7f37042a28dbe9db737d477d4ecf80fe37b476783071db5460e07080a2a2e315bc320853f0ad144ee38b86809a6f45c43b74d3582de44ec9d6814e9a6334d469b83011a61036606c845b0fc943ce0b0918321e6497aaaac4e30901208e024804503e512064118480aaa7083c12b80b708ad436615a90d8a1bb092486e555187c60ae421f9372aa9f191409485e49baf106c17694df0876375aa4dc421290d4df6a4d863885431094150937caa9b03fc0d9554b81fe082c0d9535981c2027e021809ea0531c5c3b64c39987240a463242ad8e120c9c2c99300840b081415686bb0dee1bc465946bb855a1aec65d45218b4a14828ebc5a323ae4dfa35dc6b1055a4d62043c6bb0dee021aaa4c02705ea0bec1a580bcaa8f14b48cd554587da473aaa1c2ed08360c9aaa0c5a70e79356614b8d58a9630f7c1e953f7a8fe3c648379314a58f0daca585109a7ee3d2c8fb92c7221154fe1bb874e8e331c6c38c553d884a4df2a9dc4b502fd489620f9224a85f107ca168049285d54e62f294890bc6049c08b84d5270a05aaa9bc37105ad54d62688d54aa671a9c26a86dca25b109414a948087b7107c1c2942d07b644b423955318ade15ac242853e928325042064e3d8cde4dba710c025003604ca3c9c7931c7a38841808e389dd72ab40878b869d333bac74c81551b6554be20b8474aa5b085c0dc5209884648225c1c20b04a52df65be86ed170537c67768df0aa5718442f25529895251d2a93c70b2839254e21389528d771bdc35d552585da1c22a29c83109464a1601486ad05e63f0a7e6c1311e8e0ac27e1c52d0e113e5601484a30625357e072809c9087082c6af833501fe3f32417c29903ad0d461a892848f3b03fc3ce47d9884611da3c9c7931f860c147cb4793860e0c0c7ca4233883e50ba102c205105e08cc62e462d808e4e7a158c38728a50a2631681b284bf097c017884305121f643c94067856200bc033552384de0f3415f55218d3e1b0a894c0f12251547e37f94788db31b643a9551da61e033420a551b8dfa1d4aa8cc5930df64a3aa8bc579067a1e82894c3452251130600484c0aa2b1d142eb5513a52a0bf2a88c6a50dfe1b7a3edd12509b1019e3ed8066aa1f016c07480c6a4b343e492c484381ae019a304c8430c1154361a585930dfe14e429d80270c5e0bf487882f6a0571554815550b818e23d48d7858b0e9942361bf874f01d60b72768c44d08321db438b878a9bc7378c9d686db069e165c26c802708aa0afa6f1c4c9275a087410c86db27cd211e1b994d68dab392c42386d4837b06f46f14ec781660b726f8cf751aea0574763455988364232235c55908d537b66f68305060237c26f6cded06063b42755d38507a53a7e0a685f68347190c0d14de98c9e159a6f2cde51d3d379e6f38eab0a8e37a26f3c5490a86379aa84c65f235d04fe09f8108a87706b4237477b8e2a50ea007c77b0012003c260508da11a085420655078a6e5416a738752aa071a3c4434f7b842e18b40da4f619d963dec7b05501820e06c2408c0eb1021014611780510cf134ee2748d3aa9ff0a3c8f954fd8a0a1afaa7dc1d7057e0b5aa7cc2bd05b553de041900ea9eb09e478054f38b4e19faa35c64d28d538ee13c81d69bf737ec67e8301060a38eaa78c4910ee93c5e25687749d0b0c141818e849b0f0dcc3a44d8588864692690c0830aa5078627781e0838339ec70881c11e2d34766c28d871a3a0c046904d8786060c146c354ef859e1b028f3c42123cd53b615e86e129d71d441e84d9b882e10426c2cd1f1b0a0c1c6cd52698d4a49a2a74c5c10eca12ac2b786c5222e45a2a73c027004a0e5aa72c295239d538e08b81410c2206427d4c09308360c9c19482e901e23ea40144faf88523ebaa70c41b29c20ba487b54e1805206bc84f54df8d3e0094176839511aa462c8468593035e14daa6ec2ed083602c4a6dc32729b3038c04f54d7884a0a5419052c18dea4b02a6ac6650ed5534e086839ca9a3186c90c47f5861e1fd435c54cf81ce49f2a66c5270e05532e3748a14a9934d7c5ba86ed16f10ac612f82b0a597154c96586ba9f5f0d947d754c78942280aa62c37322d14cce1409332a94f146428d94a70ac31584760465d8476197434a54c391ea43baa60c66d235d3efe1f18fbea97f0dac3a454bd941652ee3768a0ea97326c41408a10a96f19bc2fb54b580460afaa59c34f0ed952c63918748a7bf0f8c9ef54af8b9a3c22a56caa70dce2ab2a55d3e50e8d52a62e6874ea94f039406f851aa927092c34d53e78bfa17dc3069304a4c31a9438250418e2e1d1c8c7874893ef084468b49b5887a49843b7876d082e4f9c843489d8d4a1c9438244a1940a1c9436384a11402))))) (q (q (q (ReplayFast.packedGroup 6 0x54942c988d491bb1a7c46e4199856a0b4a016c199278200b2aefc5070ff9577635682eb0e093e3e0ae8f8e9ebf05747af55db88360bb419252bd884a4af24a0c941082950262c99408abb306bc08455d7842a101ca8045d7816a030c2eb55078d561ab4abd5471a8e250fc0a386ab25f61c142029506a28742bc8a19206abab10f4ae9c417081952861fd939c80b7016c01e94a0aba3081480247e5819e1f92742ce8519a1573e5888b150dce2c2aae6c219029d4f963b693e50edd018e3528752805b00b4069815f00c5572e07885d6ab9301ec03b8e32ab8f191c2e195c58e9e15ac071802a913f227c0e5525785da50727bdc3dd24ad066e0cd8f7b0bc900ae2b5802b0acd55deabb939d0c4614e471087baab87164c41a54738dd651caae0c6232a5156963568276ab3f188c87147b98f72567c99895a4ab7f1ffc86654ab86e60a648f994ab0e9106de0db81b51a56009406184d90bf954c63b29530a95710a414c88cf0e9e4ef4a5555bd842e06d2927c611249d49be241926f09b1493e2f19237249e480aadcc5a70e8556de039861b15d91ee6933959f08361ee45eb532f89564672927c48327311ee6acf841b08421ee45d94e7daa56184491b957b0906178a3dcd59f083610a452b95b92b6e4ac411695b92b6e39f43b285ff0836109421486050c0256f4997822d2b7256dc3dc924f219556f62f184910bca012c4de81331e2e03f44e2801522b2271a3dcc42d0eca178c2f284292b7256dc21287b90f6a072c03f8117084a106c53490cf2af64a541914f238ede21343288fca8f73049c91b87b909061d44791957aa8234e1401486ad0ea543364248813045e4334a088678ab7710b481455b7883610a4acf87652b6e042ca9595b914ae4fb44e055b988361094acf8b2892bf1be44af55b78eca042cadac5ff0bc956ce085952aab6312aca9055af8b2614daad6c29906e61b143a493bd23e61d3ca55c561295556ae0ff8322ab53052c08447b9a6ee1d4c09987b92709569e9cc85f88f73120c91b46098c121ee2a38d06f0bf13aae9c28eaaa1fb0a2c14b80289d5743f475552a1841e4eb234ad47104a21a528dac76f236a552c95055a588362f82ad1c42d23491eb637687ac9af7182c6bd92a8ab3f108420d84291d713c8e138914c9dd73bac50e4eb98eca19941b0876f091a567a6b1ce81276a3b2a42fcf271e2a3c8c75c885f1ac556461e185f8a9d32dac51f822d167949b62e1874e891b1d9433294d506c21dbcac8845308aa565c31985932392123497386fb036217f4011926d0dae1abca748732ab4308bc1138a58ab2f1994acb559f842a34daaced22d246e17e407e90acab3708b48ef559986c60dc40634a7396de307c54a82271409298e50389db045a260a442ccaf110a2ab24bbc97714c608bc53955978c6a47242fb5595a0920afc1a7941cab27143483485f8ab2319941b0876f0ea60854a80558fa5b256362f791c90c6935ee43086551af548360cb920cab171994a6a8aef273a47242fe92d90e4a37f2ac3c71729a9560e61c8d0ca4df19b493755818ea24a5444494790dbd3bee77d8638aaf7045c0938028aaef18fcabd554b81de55da69ac0fd1a6943761f890dcaa331234a8c4d3b89ce34ea103c41b040d4076211901ca103008c84049678846259a956d2ad21c954563119580a9cb03c4a8a53278c964c9aa44c3ed29c9425e0b69096a8c70f7ca4f42878d4a0a1a9f0c37703d948de3089488868f161c91b405f80be0d1a9dbc60d24394bae32392eaa73b18fc319535983be4d620e6c1cd2a954e3603b94628ac303942b0533b889e4cea9a0c05b27c14c7e213938c928f099c9db461d8c92251a0bec05902f90a9620e82a480ab122430e401f80aa007a919c6212465420600b9080a55b4c7c9565033888a40ca6e3c64d1b8d210600b8840a5af10849ce5035882e40d280dc6a12035315e3358c56a3030e3c7d84ec79d8e0b6a882c0e11d8143d6282918087ff03841ff50cf8092433a856c133009608026c9c047090a156c25d4289842e03fc0ec8288810b033c88280849a334d047fa4b85825a046c0894b7d8956159a5bbc48321e92dbe5b78229045e29aa5b7cd9313b12d36094952a968318142ec90da935b2d345b2958716824cc45c2926716de18144d686651a321dba521c85325ad26b69338b6f2b0e2d0411789ad045a43245214157845a055a5acc73526622e145ac8b7d215a1bcc3f18b7696b32d645a6c9ad0c222d345b28d698cca18fc1d38dfd0c652d369988b8524ce2dbc8c690e1169a1804ac14b59a6622e149338b6f2b0e2d0411786050eba21fc42694f316b246346b48b4c9b7312cc9e486bf0d460c4c6c68db8ab130f7c23a491d882e2472a54c3812951561e5b291eb166147f69d091fd2a7d56163268774ab0712442598b770dee2262ac0c127095e179a696d017071a11346965277a4ee1d62abfc69d242555f625588ce8c530af46c543f78c520fdaabdc201205618caabcc24d225d55de2c683509deb191c77a557589664b32ab9c6590ed537ce210836f1be555c61a69049081954562c69514aadf19ac3b5556daad2031aab5d569018e19aca3b55698cd2467a0d1c6670345559e39291d2aacb04141cb54ab86520c8c20d9478a3fb16342108f0523fa03bc1a84ecfa9561d3a6f6cecf1bda) (ReplayFast.packedGroup 6 0xc243b6842d08ba2064426876b0ca2017439a8051102e1e1c3a18c3920b229c47e585ff0ec6204c62180690d3e30fc0b391d880d30c2402e8c430eda1c141fe9190800b311c0288d1113c231046bd830922c230f43d88c01188624a4492805d00d24eec56f82ed11aa577492b8707202a1d4461f87fd2ae20054002905280d334443ac8881103621f43c3835920960b848838d0b0b6207ec11782d12a2e01a466749e180a20c243d88c0118860174143940d15be0d641638d0a80a3000c621805d00a2311c37686f3188230fc93486a523e646747a58483009a331a028c30913c2014456f49e198860174a06925718821b9c61f40518ebe17fc184876b0ca2458461e87b118020d6402892a713c10c2600187b11802310c02e870b0e4a1cb438b872b188231145e48c47061210b422880c71a061b9c3b08c3f07de4b548f98b4715be09e48c24d039886017468193bb15be0bb41b8832125aa535c13c8c3f10e62d1a681d16506b249925e4cc430e2e31143928c410e161bb46bd43098ede19446218717188a1c946209161187a1ec460083090dce1d7c61f85ff25aa4a9c56f89e106b20142184c76f18861c5c622872d0e16458461e87b1180201745e480b50422085c68182ed06122b7c1c1934906b233cc1168a709a070174208841d277629c411691ca8613310c02e82ed15be0b7c1ac916510ce1fb41848279070e2d1c0b391f3187d2f260018c430e561cb406391610ede1c5c622870b187a1ec4600805d254e278411791cb15be0dc45e440059a26001468151078dda441a8b0cc4300ba500c8b0865f233d500e227872d0ed9472e17091cb22c945868b09273188d47661f78b46a2c3000c621805d22c2311438b90290ed611448ec8746a2c3310c8b086ed1882500632d948ca2c3000c3d88c01188601743ac8881103635ec385876b0eda087421680c708ba0d4c1ac8adf05da576c46a870701264336355943e9af71d6443e87870f623004621805d24ee45941a98adf05da02c4a6b8279223a2d1a5e4c207011e576a3d8c00300ba105c21e8bc91af61964330865f18864334623876d20521c2c392872d188a310406386ed24ee093c3d84d7b800635ec8668c47188630f45e4865100ba10f420b876d20521c2c39285990e5a311462086ed24ee1d641a9887f08ee213411092a10cf2031c302824913c14336001805d07e626d2863c64125c53ee616f95269af719945e4cd1700b92f1638b921e97770fc423c4b258c7e562a02ecbc5177a01745dd863f1779017602e8bb1177a21be21193188073110c01c405d977a0174592886f178a2ef431f8bbba572562a437c4272631152e33f886f2095017602e854a94a756fc1ce49bd8cca17da02ec05d28022f222a5c05d1792152c95389bc8a97152c5df805d1792504c866454b8ffe2ef402e8bc91f720e7202ecbbd0a9626f46bd8bbf0c0a501c95792b10eb6294c40d810b10ee0c4c41b84910cca01722a5cbbd0c7e152c95885ff218e565a2a5cbbd0c7e56ca02ecbbd178a4e74903851f1776152c2cd805d0e2e506c8b04d7b977a18f46bd540180062ef431e86592ae618548da53bb95be106c5de41f5a77607d29c5c4a321c136fe001812b271534966df8d24a7ff193485853dd8c8a485a9a0c6f32931001623e8004a5cb194486b52dd84f24d1a8e2c7b3238a5502187c083061d48ce1c395d4a44b18fc2f4517984f247ca09dc41d0275254e14a89528cfb08bc33e5141853a47ca818c4ad119d3746214809b0651000e9ff8002924f04bc1894003800650044934d3b8de649da66fc6450d252f4e256919c978f1a9439286e497871b9c35a4bc185e6104a530c04b22f124d63a9840b28d124461be820492034f8c23a482187e25272043c0871bb6500c818471f8e061c241a5946884c70d24a894021883e04a41f5802124661884972402182520084af9408784c634ec6e8405d80ba2eec2d38bc680bb168c2d58bd280430fac09492bd02524894026893507d64304410838b22820084043802900060172043c12910420fd41c583eb2182127c9938485094e2f3c8648acd17822fcc52d92c30c02020c66f8bd90bb63bea010c129244a0134248893507d6430420f882107ea09e41c5914100422b4448895f1285200a45e4932721922f5453085a301064b2c3758e0717f251fc5fe40218252489402683eb218220841c59141010e017424f80210bfe48b45de405d80524d0402e93dd120100861f590c10252107c9128821010e013403082790042127ca259299178e1ba496e8f051786092495f871f06a1021e24882790c02021a49ac3eb2182107c094882107ea489413c838b228224d45f595f52be212440268bbf0052129c5f180870bfe57de9168bd6abeb04a4af9c6110bcd57c6a8a9455093e51228a0c389104116e62dc91408f531c943d455ef8c9a17aaaf6d009198d57ae9b690ceabd349bc2fc55e788aa4eb28aad3430eda1d1c3a4876b08a24552aacd55927c61db2af2c44d2051578e3dc8320911322241904e0797fe1bd45e444c1a30e13023cdc7b9065113060eb84ba801f003c00584c08b6701dc03e8e068ae7106c20640898ae615142d9879b0111578630f86450bd5132e26592be9e173b2c77b845b1dc93b6eabd85e69beb37d476d8df90a923c2a0c0c18120053b062b28ec0a783)) (q (ReplayFast.packedGroup 6 0x55eeabd9028ab334b1cac7d58f0e9d344e1a48d12ab1f171c9f1554f8c42553a015c02b209d562602e8659294144663269118aaf7519c689557187e2479aab6d195064551de926876c908751dc421556b90422402a49d493018d1a5662b86590d2946d631f959698ab46d43b5478b98aa2794624406980d21e2aab4c22705c1557e817876ca2c30424a9d8028a0e719948b04ffd816e41ca7f7c7250ee534a605c80c304a104de09b82569a4b06841b245458cda031a234c46927c9150e7fe8d250a8a150c71f4d259fde152472144bf9a4a12fc2a185491a513ff67228ffd0a8e3fc2aacc6610edd4e4e336939283eb07d40f9554b88461eaaaa2c8172a7b42443a95539825e0cd2a93c38712a529a653484baaa1714b4ab34eefa4963bbc6e85507a5ce1dcaa70c2d929c20b52a76c2d905aa0104a70c0e900e9410e1099042a98704bc7bd549d87e626d2a06d4c1281950ee1f889b4908710f41f48843252e421ca1d837b04a545461bd9150a8fb06cc1ca902ea8ef210ca32c6591a2d210e21e846f24660e1c1f49297210e490c1b48842a8ab038c0514003800657aa4a2c003128916e600185b89203000c4805155800645528dac00323693b6e0018edaa8a7000ca835447800657b273ec0031cf950460019410a19f000c86753e580064f9287ec00321f9510e0019598a87f000cabd4eab80063aaa4dac00313692e160018b84a86f000caa55435800655aa23ac00308e950ce001955e9d9f000c7674db9800636e28fec00323f93b8e0018ee2a853000ca9c42a180060a82a0dc0032a79044e0018112a66b000c99a471980061c62a06c0032ab118b6001862ca4b3000c92c53e9800650a2894c00322510d4600183509f2b000c7ca53e38006542a7d7c0031f5d4f6e00194e0a72b000c9ca51f7800647da7d4c0031f51331e0018cc6a2a3000c8a853bf800650da9ddc00328ed4ee60019464893b000c24e53a7800651f287bc00321ed4e7e00194c286cb000c1b2538980064f8a9c2c00327d14dd600194469b2f000c6cb535d8006515247ac00311e944260019108a6ab000ca19535180064ee2152c00305494d3e001935ca63f000c9df52ff80064c7a0bbc00302ed4bce001939e8233000c08c4439800610e2969c00326e94a160019388a507000c9c2526580064bfa848c0032121427e001909ea017000c8054d91800636426e3c0031b8d05ae001816aa4bb000c969525780064a0a91cc00324b92096001882486f3000c1bc519580064652122c00304891876001861ca2a7000c8a948558006215285bc003216d41f6001907c818f000c063504d80064132014c0030051476638b82ed1a261daa8e5c649269d46f611682e0987b191c001865b0c2a30f28c7c38d089a48428c2c81711a91ef600187172a8e55a48c2956f05ce0de43de956ca30b1c5c296954728420d248145161ab1e565a88cc4270ecd441e001955728ed3ba633292da8b030bf4a3c83490ed900ae32385c31dd21a6c29180e10b0200ac00d907ea19b1a949ed462988864b6c1ef94ed0be618a23d5c0030886562232fc65f0f55410613c95449f431ee404d83269af70af41434d13a3364334a0b4d0398b61d1a671c0032081333e1b9941898b7000c8c74c51a4d2311683795669883020c0e44c3fa6a2459261ed1b521dd30063a887690e092f261768fa12a492e4e001841d0352480429a909e94ef12e497985e894e3000ca2984b5106125de05292c3008617a2022c0a525860114a904383a74e038c1c14929925210248a449298a5a1da438349258106338231bc6410a5a3f0c8de8636902b1c5c3b5480d800650d401447b18c7a20323b1c63d0cb218cc37d957280bb1c5cab94005800a1d8c91c80050c7e1d8c2f4892509722054023805d1f9a24a43d89267206e199412a939d14e20fe46718cdb19ea070c4bb4a719f3e1bec6a8492594e2205400287631249205649489e7000a1d8c91685ff0c7e1ec402e8c51172626b49338815021e29dc20e81a926d247d25c9c0050c7e1d8c2f48491245a17fc02e82b104f21ae442b887d0eb648e462d4a718006001431f876300ba29c434f93af21221d4a538c05d000a18fc3b185e913c21214529c6652739278600184bb229206bc9424935902e1d4a494c7630b620012492c05d000618fc2f49223275e12e4804909100521d4c0d79442902b1ec460189e71896294c4d64763902a183c002876300b9205e0019118902b205408580050c7e017457781ad0ec617fc40b8fcd0092010c49289292a86227435282f1126924a64d692b118b5249633292d91c9245b240bc00315de06b431f86651ca24e7481b813308320e1c99a92fb25b200a48b6929520291d8e001863f0cca39449ce85e3074e012c2428762902b000c002863f00ba049c332861115de0e9c9ce8d910ffa0e4c7d8480d800619648da95728ec7402c3fe45b18c2248b22aec11506110ff6392940c8613000c9aa406980064bfc028c6ab0ea500160018005188a0c248aa805c800b1ec460083090ed60014621805d06a60d6456f82ed11aa43c4aed87070d561574a1f400580ba0c243b6844d172610b43b5865100a21cd48b08c3d0f623004621845d102a205c40c880d0f0e21341de8743026a30e405e905914e23f2c2ff800515be5034ad34005800a458461e87b11802) (q (ReplayFast.packedGroup 6 0xaf4a2693772c17075caaccf4b053e00a22dbc5b70d2d530e35086a31ef54fbe05b80c50ba90a867bd82a0a7c750fc9f7539f8c8a030c2cc8cdf026e1a5a6c5c0170972362c370d3c90dc14c9608d8312a3fb01cc1f182dca1d31a7c9bb4441895a188c6f1414387c211040a183d687633d2c1ee8385053a1b041d886a11ef5280e4bf8227045a280a861c22d26fd3d368ae83fa9e0b3a9c1924de3a7921afc3518eda9b171b1436084b923ed129601491f7094a1afa6aac611291d2bae35093d492ab02e40618256847b1154aac406d847a01b447cd5092bce4e7c7718df68f0b25f44f7808313251cc6961803b0a39173637b88f8847b1734036823d0f0a528ca61864d2bce5304398860d0eea3b8c7ba849f22ee4b4c15a82d715d601c447a47859aaa001437b8de300d917362e68d8b0b9a1e140368ce315391e162e6823d0f0a3c14002806d19c61cd439889549e0b01b46aa8de38de2579ca608ee3283232c23c2c5cd047a01b46aa8c250de200143c28c269b1701b46aa8c9d0de200143c28c9e92ab28344aa895701f1316696395e729823b8c62c80c69acf405c5ee45cd80da1bdc00295e729823b8c3a792c70b9a4f8a3e0d0b526ed1e1638b90292c161d1a2dac623245a1e1410040f98c0a1d6c440881b10fe213443b87c7045e436c33f8d5b08be15dc06e8209065e43a42da879f01063d343e081cb01f2067221fc46f066a065c6b343cf893e4b4a1bcc3790e9d093620b8437264908f603683cf047a10fc220837d0e9e487c2c690c2847b0f3c03683df06fa1d243a78479049a163407785c9047a031c1a7935a879f01b4b088d8b06fa0f3c8c494370e9d0f3e0368d8b2c2235541ef91fd06fa110421f874f0b1a031c075908d05b645dc1e7801b0ed24f9a6c5d6132c2201b41ef837d1e0a11e43a7842301de094c108820d1b16378c9b7561387c201b41be93beac23487c036560fa82a16449b25421a8421c1a9b2c63f26f947269b291c90c75583638a8746ac17115422985bcac1318342f356019eea00a22dec5bd0b9a031aaa8c453018d54be02183288893112422580c6879b0f342fe54938f720c9a6c8cf751b213dee0988f7aa8f7192c2f285e3094650fa9ecc64d170a1792861c5cf018d148e93680e30a4516862d085e69eeb51ec2f242af855e37de2e7874e9aab4ab40364aeb8e96143c16b46e1a19e17a2338c27915d501b6933875500da081437086f30dd2329c6aa83df0ce228543028f75154a4fb46fb4f758c9a5114989901926bd37de1ed935e8ce30f7c0a3861b00e6554486e8aed0472031c266867122a6430a6aac6e90de6329c617860d0e622854302822f1aaa2a9412a93ed1eea0f749af4d558c9a4c4c085812f25624d7a398c60d07c601cc91b90c92406538ca8a8aed099a13240148ffd24ae0ad416d40f1893e00a2036c6e10dee001430682bd09a2157ca9a93d91aaa1cc471e9335018e01b46fb851901e2524a8fcd2db0b321a0201cc3e100711ec63269283095e47e2370c7b10dc246942268bf08f6354bc3708755040a184c37687b1191154de32d8c54aa5f1be400286e109a2184c32d85f4a927013416b4f7b823a00a2624c3df06f611e242ac6270cba4134a494841886e54ba3c2c49f287d1b863708785194231243768841193904ee226813a8f0b1b843c29537070a109c7bd948110aa323497d9426ab3b069c08455378f0a2de437095372b3a283c3028755040a193480c9312ab3b432437055378f0a35ec65b54f98e621cbc06347858dc2530c3c2954b0dc1463e08d8028a2533d1c8bb4785aa6e0ce4a9b94f9176e1b8437c918f000a35546bd82bd2a6e44a4216845508a6031c59880711e0209e416b83530f0944a637086f9231e35eca9b8b310df200146aa82bd0e761344a9a87510e6238f41ec80c7029601c408994f505ae44a46fb85ef0edd53e637c80051aaa0af41f1807329f256742ff9373104a2bb2acec3e3057a1be4002807305b209e46bd8f01166154de85286e0a31f1d543c588418c9a210439d50c18c9a4c4a684c0712a6d21065c293128dc358046848ca118921bb464e86e116d61bb464e884107c643042ff84d12b3a17e4a428d2b0eca405a860ca9127da2802684cd092c02463c1ee83db153e30a411690c12c0f095467a518f9a122a7c5bc96092c0234245bc8a9f231e581a370c3dd0dc158261f19607a80e283a034c44d00d1342668486ed153635ec54e4d09ac021bb4b0383dd225a1b841ed8b07184a08b41ac8cf51a1241c67fe9070ac0f5804376960716ea582c1f19608ac17463cb04d4071415581eb0383e31af626b4a038a0cac0f5804420c44d1e491b86841829b225a10641c682bd07aa21041848113224a1b82b02cca10dda3272b00d60117dd3556267872f1aa9580e1c282332c0603f41ea4c4998921be46505603a4ca50b2b00cbf11af60ce29b8c41b26e157fe127955cabfb08a4a7955fb892257e60858312abeb0e1c1f49242abe33ddc95455ed8e2a487a87dc60b24792eee32292a90c1643ea126c24d177557ae2e186470d3520ae326882aa91304a4962530386de51444a8496787d24af2394c3e929124af414a836f02560b744b380748e4f1c9c39480c6866f00bc19b458f8e4e4c0c2c791d2abab0e3410d82172a3a0f62adfcd2b07b1569e116808319a5) (ReplayFast.packedGroup 6 0x1f1c77c83288abb0fb420c855d066937ae2c3944f0b0e3244379962317dd32462c39623296e2fea490cdeb0ea517ee2fd86ed2915161e2c3892108d2284cb09831e8b0f11a4509864500da3ffcb1f4469935a24843768a1308d2161c2568fdf1921161e234831f124111a623487e3142511a6509918d12421bcc64f84691426248437985870c0a4bb4506446992421bcc54e91631c76589c5f783f108d2421a71dc6f314263c04b2c9626997b38ec7804921935a32f450984ad296e24842ff9018a4f307fc93c4fff8b0e4bb45094cbd935a3ffc65e53ef99421ba46534cbda96e4fbc3748cbca7df52dc65b4fffa96e284c49085ff12da325a490d2b1255e325c0858807155248b49558ffe8b0f499c2c345fb954a1ba454f4587935a17ec50985870bfe2484376831f095a080464849218b0e17fca5b8a13124212b480cc201192d24862c385ff0bf6284c8c695768b0f17ec50985870dda0c7c25690191921161e509918d296e166c5098c970b0e32aa2fdca13231a26b450985fb12421bcc3f185ff25cb35a464549218bf617fca5b92e48bf7284c9f789210de652dc8b185fb17dd4fbe25694f522692486a5b859b12422fec2fdc41727dd16ee2dd85fb121559969c491a48b9716ec2e59389220e19849fd904ca5cb35a464b4587a5ca161a9f7d3ef087a345c8a9858b252211dab31c2290cfd186e268863b1dba17f430d8212acb309e463d5019a0324892abbcd692cb1458e379875b10fe327c6138a9d18de213411694f2924352dc3ad887f186632ac554884d1241242e8d2890b21dd17ee2e584d1234a196c877861322c617ea2c3c63f273a161cabb432d895a1b12042c32d0109598610c876eacbf19bc3b547838f0641241904e5f86e6109472f8846acbb07fc16b4e5fa0920a5472f488991120b5a0a4c395029206ac084565b8c1a469cb2a54b794265304a578a130c1a595496391a7818e469ca5b565999161ba464856578bee141c2fe5655a75a23d43b65171a952503288bc5c124be12ac8819169222e1a848b856538346199469b42af8b92196ca6090ef0c26469415783510d3159461be916aac9f11449d65325a64a47da106c3ed041959361ca8419053a3e9c07f82b0abb30e54aec564b80e60fc4b24c37d05ba0b6c059834f0e91591eaeb821524760ebab22c64d219258fab21c4af093e4a12b1fc4d10c1a55849895633a10a0a6c1468dbe92c3068c2618960a80b00948d0412187da048297fc38b2341421621391b3076a04ac9424dbf884e36fc94283aea0d7183426882b71f4e084c2fc420d80e604a431181950322083412b4d8b82525012675c74922661d3ca1b847a9963188c1004ca5832e33aa63dc3f1256d2c362de874a8e63118c3984a13800a31ec50986f90de232f2551d1c72709284e0028c7b14262c345518cb118eb0a745b7d2ff0d821d448424b0d80da1094423829506e6412419482d705aa0fb49844aa394262a8c65893c91e963dec9544aa39b161bc45098c7b19624f2483593c72c664b0c942937518ea09545518ca516de334c0418b0c9b17284c65886e18c9612cc91186c5023a1b82509c005135a1bc437c8c7b197a284c6588db90c9a362c9e490a51e9600a48408bdc942731ec658963f2c864f2437886071e964f8c509564398f632c4b1f93c90de23d2c9f18aa327da284ab20c60727d958fe3788c7b2c7e1804652563f996231ec378839f18ea32942d190d717ea1944a508c90873f12cc911810b073d3c1678283208ac315841944cb18de21bdc63d8cb0ac7b4b1c15f563ba5924cd29c8c0e106490a4e6de8292a47b12e425380289b974d949164c7b800a4e4463d923d1b9558e632c9638a47b1a743059483247a129ca235639abae1dbaa3ec21728f931ee6e5882f255a1be4b1d92ad0df232ac95696391b961a749e786f9272242943ad8aa9186631ec43f822d109a4dfab1dc601195558e69c89637a14a105c21e8d17206a1db410b866528f958d63038601140d58ce83587dd213a129c1c48f7aa7234ab437c8bfa9b974ab437b86f9196d36f6072832490674c2416b41e183c220cc6de84f31b953fd69c88db309de3fd2b18c3f92c5f4c2416e562d81ca3a9ab15c61128f55406a1f952a827f06ac09f46678c7e18cc31c87530cce5402b14c611230d589e9f68a0cac4b1c7490f52eba34a196c9759388ac470fb41c39083066a0a6c08a9334ac431354942561f858a0b3c1ea561d8d7a1d4aa55d15308f1397e72f82d69d4b52ac7524671a83a462c3958536876312345ee406d80da4fa433883b1135919c603686711acf12b430693b7231a3c5c8ce8d690d8a1afc3b2804923ee03fc6b3561185ba0f1416b467180da58449f492670ce212e425984a725061d4c8fb814b27ae586c2ff961f2c421944b0e8c3919055886b08806d27d219c425c84a725061d4c8fb814b2c364f9c6a88bdcac3f01b433884b9094e4a0c3a991f7029658449eb85ff2c36499c9f495e7298249bc771874f0bfa166c328961da1ae320ab0dc6650c7e4b62b0cc38d17b9585e1e382dca67f19945ee467180da1afc36286a12ab2584433893d688a7114c99f5611ac2201b2b0ac6650c65584e256868a873f523c36285ff073d4d463a986a326a142c632490b0a7d31a7c8f9919d21d222ac7a593e924b20e3438f56118d3a)))) (q (q (ReplayFast.packedGroup 6 0x463c4e4455380a61d5c43b88530d6a48c42c341e9819a014c3ab887f109a21dc41b87ff10a6276461981e914d64aac4d68195185a1e0c56c85bb09222f0c613829d25da12b46048c030106154a3c1c9d900a61d5c43b87ff03d229ac95589ad019a30cc3c18981852a0a823c1c0530eae21fc426887710a6309c35a84910b7743ec60f8a7329e619fc60485ab231a300a0f4d21b1771033693388470f06014c3ab8881103621fc4268a7308be10b40668a5d17ce44847e540cd80a61d5c440881b0f0607a44238a7308be10b412a85bb0c6211bc06682131ec1211e029875710ee214c2dd805318ea429476c8bee8f0707a43c185bb00a61d5c43b8847053a1b049e38f4b23ee59345dc484790a6014c61386b5092243ec10647838b7606546168c75124e4d4c61345bb8eaa0fe42dd41e98f0606540f48b6f1b9a29cc42382950f72014c3ab8881103621fc4268e5f252a464400289811ab6117c085842d056251e43b6498193022a549c08a8083d31e0c3dc81e897eb249ca93849117de00545fa47838f72014c3ab88770ffe1d544d6839b04f24ab43c14b6f8f720dcc4ec80530eae21dc3ff8b6f14d64aac4d68295065201fc3e38dcd183e29cc5a08651038e065ca0a8c1496df014c3ab88770eaa2dbc0ca89ad0f72591496e936496df1d545b78c270f72014c3ab887710a630b49fe8ed99db21ad29fec755135a1e0c13c93fc8aa716942a9518fa31e402425c84a702ed2dbe14c882f16de1ee43c14e5f86e645a472f41e9852a0dcc42393f5065207a496382b12a251e0e1fc83730f064d72a28c3a70ffa5852a27c10b1ab550ce3248612a77f586c1098360a6f74bfc26492848a8b19bc2a248119022138c6db536586e658c4194535d86e64bc21a0c341057d3b662488926911f3b64447518f85323ede32686c30bd23edc350812d231d4ceea288328a5e30c84194904928a12e5625986c48f4f2e5c4dc8b95044e4dfc3d38ba4a5db484ca6192229b9b109491f497d94da08bc54b42a1a7924ef436284b90541228e4be8dcd1146306a840c3e1277d15761c3855c827f0e5409f4aeb8d3a2baa225c44b2ba9000606980009793106c5e445b3804a4202156c0790b65098e202826284070ab4382405780ae080a928c0c12675486601895549e8b19047a2411982324212249c4930d6925f6533897d045e2a42447c88f14793f065ad82e115613bf67e08a2c95cb3fcc7fc84dd200506560ca8425052a3bf41f68ae4a397006c04c804b1b4d458e09893349dfb065414a8efd056204c41c384252c754346194832706c60bf2648c3a3192143169b28539018648ecb07506b8cde031a7ffd63910c13bf60ca8fff1dfa249c029926704193bf60ca882f1dfa124400292671216161a77ec195052a44b421292c90e5d05ae25792c92c8605aa397c4d10c1a46820cad44f03291ade3978900832b4ab40ca43d18cda55aa0cac3d1032a588c5fd43d1832a1adc1c283dd057a0f442268bfa996f109c9bd46b7832a41ac35b81951f6248d47bd82b117f51ade77e819524ce0014029890b0eba21dc429827900a61adc65b506b870e2fea77ec19529953b761c283dd057a0f540a5923524c938ee08e83089bd756749324d8b8536012c1da4c2f985e1d62648d327142530be440881b10fa1e1c1ac8efd22c906560ca9623032a2d3431f8bdc832b06541f4841f08ea4e4ca19938906f611ec121964715de2f722a5cf7b24ca0ed2234c02509aa46820cac05324ce0654852820c832b06540029267121611a4933890b00a62b3c5dc8a5d13922f9c11385ab0a9511a609784690625284e1c48f7b2a764a12485c6010c0e12823f1c451089e031a3c4c3870ea505ce1f6928502e516ee0298d10832b0654326812f0bca17a485285ff08d312442c34195832a11a41f482bd25e2580a234c19507d200848b14195832a11a420c92f107ba4344a40811d24c911a60ca8419070e4314835420d84aa29cc67d419588d2553c0948623032a083407792ec88d316ec30f8469185d189e5678ce114ba020c5e845bb80a6095467d8bb92b4227222c3c0530eba21dc42986b517dd11a61c282bd07ba0f44a9a87691db90c7e26895610bcd09063b6866d2711074621e947682432fdc3748bf081e3254c49392c9071212bc078405380a61bcc5098121191607447a48d8b0b0d074602986f302420c7c645863f0f12284a0cac3ed2431048650987e300a61bb4090819508d242945fa4195a8b2284a090d6131425014e71d80531922161c0908053142601b403983ed0c4604a4010820d032a02dc0768ec682e74d7401183088243014c09091cb0b0d04860298a1302e60904090417380a637ac0298a13296e189c48585bb099a490428d817303a1014e0298e3ba96e325c81b8bfa86370c6c92846138c2654da029c053142651642c3405380a638ea617c6452c7d014e9338052908730a43748c2e8f1301b4b1f4053908652dc3c493ef203218140294789a96e284c03694ca80a71d6c43f878910ee1f1c50984db296e08a4029948b1865532eb1f863f192d522e8f080f8a2c71834b1f84d10eca4bfcab083aea033532c5074fff87d2107c14a836f2bea490cac083209087161ca5b884317f53f7e268939306c2199432085fd0c763be60a780250a7138eea5b8aa89ab71d6c6ad887706a6) (ReplayFast.packedGroup 6 0xa340f04d1986fa3462030cd8b00c1346620f83e908f63464124940c9a33107c68c8d611ab608ca6b0c3e92c4a59226adc5dd0ecd34661ed841f07d211cc23d820f1a32422444385f70ed21d3268cc7e127e6053a682c5ed1bfa4e72665cd65004a14f248dc5df107f32441d945218a4227b472e8f8b03863ac2414cf8b09d23e1227bc55b064a1c046b044f39ac6057c0ac8e6c89e313c4279850309ee13f46e044df907e20a448d84de989b13640434a07940e35722bac7fd260a482a0bec57502f930ee6f38de51d3913e66c78da90602368a278c4f3187613e42788dda9877371427f9020985b159c3fe808693d33dfc6658dc492fb533c616474b825e25f2279c74b13d213cc27a8ddc93d3376427d903c93c7317461d85a7189921b69da8d5c90c7471c431433b867621b24efc9e913be169c4f14a079e1e13d477f49f39b1612145b749ed93e6281c2d289ec85f70bdc17d80b7018203146cb4cab943a1bd45084c9f89ba001263ac5d102d1312e6018478974f167c0024b6fa50a2e9a4f9c5a30b5627ca4c1cb6f000925e6325856c887310e440f87088a43260c4c2852112f131061a582f4987f205c3824c33810e0012616c17b0769307e7c68ddd02b23c423a5d023203e14046e143eba0da442a11cc3eb083e0b3423d847300de08e460f88f50e95307ea1b921e973b2e747b94c099fae3f542718da4980702dc060825297eb0c4481c4bb98b12572a0f0c2db069a11ca043c1e1010d137e41484de96df2dbc5dc850109e636b25dccdb709ea3fca2cfcff51771137668c84dd0b3e36ca4bec4a312f92f4625985d0977336dc80184e91ff12eb63a8848e97571d4435386a9174f3dec1d74ba58b4631fa26ecddf09ba36b25cec4f51ed92e5e07785d497233fec7d586cd200d2dbe8018db309f63fc256ad1f727292b16259932494bb48d4089939493b337447d0833f867e544a294d61506c214a40d3802890670dcc15e8833065126e624892269303279c91345b3a06e594a21fc27906190be69119213022e049c8fb40cd887e0be44ec80cc887f260421f85b30856521c5ee45b3887e2f7402989ad05f2209c0859223244a16cc25c91f7137110fe029875910ee1ffc4d680cd13020be4413810b073609e4852843f244629745458c6301061b149618ce094bb26b40298827021616c406649b9935a014c3ac88770ffe0e6c13c86c105f110fe2d88af685f3033456a82f9087e5224645443f819a2b5417c8ac529122f7217ccad51372014c3ac8881103621dc3e38981019a2dbc17c8a9d193e08b422f842d17de0fb421f42f9958a014c3ac8881103621dc9248acf14ba2f9c116846107da0c0467a8d051ffa0be25b7d0a517de033456a80530eb221dc8209248969b0aac4134ad7a9322bda535c64714d526e661389b9019a2ee4562c12900a62aa625882b09373260456c8053293226b24c0c981137203324c0c981019a014c4d68827021658a24c0c0cd13722604029875910ee1ffcaf889ac93032b5456280530eb221dc3ff89ad073a042c554887f109a033456b8981000a320c6318a8b045a18049bf4ad78c46487256ac0cd00a61d6443b87ff135a0e7408580530eb221dc42986110b62179c24886b519152b160668ac5169a18fc60a4ac5819a014c4d68827021616c460a43318216279a118c5a72a8253cc3d9874328be0cc40fe8230955343240664a6b8c2e54da527c61121c1260630885b10402045c09384a7277a00a2448cfcb241a2242091c12308362604a1f4a199dc61d324f3c491244927669ba829d28b526e609483ed257926061c982e908261564aa645238a4641f24beca13075d211e8599414819b211c06692670bfe281430089e7231a35a44fd4847819a181430385ff24ce312c8c68d6919051f3e248817e8f4f0ba487b478384522b52318c22712f9161e21887ce8233249c25381188aa7129c94242a1a0fe0fea0f4ca6715ae310460340cd80a61d540668b9113721d74440881b03d22eb44238a4f044e0b842308ac506a61ee4150846f07f22eb45c880530eba220440d822705c22604562446f905e0a64a188320854303345c889b9108e293c11381e9175a014c3ae887f109a21dc4298ba727da26b40ca8bab1786124487d8ba529e62e5c5ce918d0c964efa0f4c053019a2e444dc875d1102206c43f884d108e293c113846106a60834936916b0f4d0336029875710ee22043ff881b019a07a42a982a108de26b493380530eae220440d887f109a29cc22f842d0f060b842c38a2d0c622c023c1ccab17f62aa4318cfcb070e18c432887530fa21dca237cefd073a16ec170810b255229ca150d2670f060a5415080cd03d2154c3dc8783052a27645398255032a014c3ab887f109a21dc429846f17de2f9c35a94f30cfe12445e885ab000a192c3ba446f80a61d5c440881b08be10b42378631042641247b049d994e62fec554944f05611e0e2a980530eae21dc3ff875507f226b41ce810b255229ccb0345bb94324aac554455383d203342a980530eae220440d85bb00a61d5c43e8787214a2fec61f8ace8b7742945fd8587959e272488d8be68aa7154c0ca8c7517e9154e32687b903d2014c3ab8881103621dc3ff875507f226b41cd839d04f2042c954931320860c4c2488553105e12e4978835306e2118403a82211cce)) (q (ReplayFast.packedGroup 6 0x3044aec8a70803f00841c38419003e25d41aa83870ab90d564e783552c0e0ee44328630939f228cb034975803e00841c389750abb01442ae4975a1060cd41c3841907b609e43c2825519ce33d40ad815911464a64a258cc910860b14143478593b6275478486f320a1007e010838708320fb400f8355077225d4432863123da17fc3028785190925d645191ed0bfe1814640878595de084c4de43b98f0a0ee453191df00c640623c2c255141e228c4c9878506b2334ca2a8cf286ab0d544ba88650c6247b485f8605190925d645191ed217e181464048658de621948ef92cf0aff089c513435586aa0ee485f89fc87731bcc96789912b3625c21aad0bf13f1007e01083ed04aa3bfc00f8efd05060d541adca6d15b6308460582290c0a020c8ed81cb19a6042c75d82b086ab1bcc8298279070e10647e692c912690a0e61488a31836301c302906104fb169c1dc401f93b6274c4c5897513aa26cc4e78f090de6169c041905310ee21f443a9227265a09e4141827d0f8e20dc3c38809092a0d6c1aa82b1201a55041de810b0afe007c0e44f0993b6355c4ea4eff80420fb420c90bf13a2106485f82551dfb305c6078a65182208a43798cfa9df70b0c1434c238e2a379a3c5cc2314de08bc54c465f8f16181c32f4ed9a7163dec8c34e9d9cbe09d4736cfa71cba553272fc4131bc25532537c9dd184629ba72ec0c105ee378218dc31b19261ba46464e5186b233ca6fac2d12b55379e35291229bcb1a9461dcf930e0912fe61d84bf02aa37d26f0c40d042a104a6efc7fd22ea1c0a6eec6450bd1374e212832891ab37b40aa8d1c8e4f0e1c35282950162235417683710ab21c9a6e6c4e500092eae24b8bca90db2eac4c244f389e621b46a0497d884e25f402381f49b8b13c40024dc3a4fa0b346fb4dc1808201d26dfc0410a1e3c2403a4db38a220d022a9c4b90aa536b610985ef282936966e9856c9b2f1d94a1c856e814302840fa49f3a00a3de40ad8ef093af35d44f98f6c92fb0e2c0fa897d2222028605080b5037108e61a094e113ae08e26c5c1a90c8614d431c44cb803600940138c3f1b16490c14a837305ce132c15f82d49b174e943a44d65891258ca6b1c6ab1ac3552421c42c185821d2268cc535091d278ea6d832086830b741a082d88a5f41144f143e9a64e18fc1f48efb0a5e1eea65bc63d1ca132ae26485fc984708a41138c2298971b9c50e496392c603e25d5ca09045a27725ceccab0df21bdc50749f389c63dba4f2c0cd1435275e05b82be930703a4194497d870e4a14aa4872892cf136498287fd018a508235bcf190d4a1c547c9465f942227945004475973a35d220fd38f0e050fa6012863f0a6a3bea1edc21322de103a1e8ca0313ad00861ed802085f7482422284472712413432f41198dce2c42010c02107d2107c23a844702320a541e8828d05f648cc14d829d00c2473435b80291b7e4a14b238753216a06547ef8be08d6f0fa420f8475088e046414a83d1051a0bec9198061004a13240a7933f0bf90f4620f83e907a21ada480c72b253d0f461e8919f2ad51f7633294d50c7614d437d92850ea51ca63a8843925091ade1f48061083e0464146829b0cc718345b7937b00a1133e0b28f78890308746f044398a561c221b4c5330cc50c6e379823f8dda3222018c0d30062120208cc3e9083e0ed4a16823f00c201c408c423f87d208fc16e411988ea45bc08c423f86f60da41f4909b285a018420f8bab12021adc26792be82332404266866d0bf901860308119083e0fa4aff8021047349f403a803d076901861f4823900c2046420f831b047e473c166847a863758cc00d8119083e25f4aae80748473462408c841f02f625f411c83b480c3018408c909d053a1f743a8838900b6061e25386c280c3018408c841f06de1ca44b3406182320c6c16282cd007e107c1468983066a0ebc3a89285289a27cc0378475030e018426987fd08721d84102910d20c61ff42b48626830f11ec83c81870bf127ce08c82cd083e25f423d498382320c6c166841f0e5305ec23d449da24a17e218dc119083e0ed40bd847b0232107c1da803d01d201d40c1816d07a217da08cc3db023108ce06a9218823304643948232823308cc1f481190466107c1f4831b025e0eba18dc31b04660fa420f849d0e9708fc23d449d87120e1c1c5823307d2107c326812f124e27cc3a5806122fe084c2fe8217284e06e218dc31b0939137e8ba8168863708cc1f4841f0c9a04bc4939539075e362c3a584bb090a0da41bd838b06364c7c0fa449d87d232dc119d3dd04650e9626f8004846708cc325921684670e946258385224a50bc119942d051a127408e9306893b3b74a1643a59896107c1f483a5051a0a6c5b784831a3217444c143a5893a0e941b483e9175505c60b885fc98970fa468c85d1174d2eae84d82d907120afa24ec3e9083e12742a5c4d517561d4c1c583890a9512761d283e9083e2eac3a9838b0712152c00d8c4b05821272625c41f07d22eac3a9802125fe34642e883b50bbe327a0b8c1710be90e961f4841f074a0ed414681e1083e0ed414d83af250a13541c580212a6611d43b495cd0bf90e9601083e91ac20e241d282d31ac60d3462582be9ac734646b083e902624a1408e80210ba2135400291a10bbe13726b0c11d02620fa420f83ad266a) (q (ReplayFast.packedGroup 6 0xf402d87290a56128c18a8978826304ac0a2412f805203f42fb412b8042007c89680cd084a03c414a87cf107d03c600f8021225a0334212829501e2420c0989085239e04ac38b84cb26b904ae00f912d00420334212829501e20eb43a88131210a04bc95e812b24f6473c1c49083091a0d0411c807109b613249bd85d51b662eb468c8145288619bc24085fd0ee6084c3f0951f06363d047bc90031ff23fac7e280db02f9051600f912d052a0b5482494d68263146400f8425052a03c41d683890ea24af4010912d019a04c40928173025e510c33781450bee060c1a04131803e44b414a80f10a320d8c21283ad07120afc00f8425052a0eb41c492bd004244b406681310cc65382078c021003e44b40668295063a03c41c382b11087483c0ea954281e30fb4078831c825f14c4395870281e3007c8968021019a109493d829501e2254c0978927259219343a88ddf208617f4b0d952d26d120aea6e80432a850c7618e801f004244b43e780cc89e7053c89393ac863b007c14a842507661d441588021225a033418e87172052505ca52876a863b0c742f3860d09e51b868c9876a8a43353473d8d7302aa3b12279c02107da007c89680cd063a377412a8295084a0ecc2f385ff071612343aa8005040a1744480851928860d4c16893ad010e449c26c84f300365364290431d803e0a5421283b30ea2008489680cd063a4fd438b83730c7e394c381431d8042007c14a912d084a0ecc0669643000a1d446ef851905a20c742bfc5db0ecd0c7618e8c748a33007c8968425052a0ca493c94d6891b007c010912d019a0a548f943b193da277a0cccda70086357c04e85670172354a00fc01f0dc206641c2801f053a0f7490a83b1210646cc8af806d0c4d0ec68a0801e8333007c14e8021023b47cc066405d9d0a3a0a00fc01f255a0172034c2bd0ef50176034805d023a3b4400f411d823a01a400f805d0762192ca22838508a65304af388650f82464467480c71dc616e42b59075221a0234251802924ca06621d8c3b1051a04740348385091a20ac5ee448d823a01a41d8806d1d76189a1d8c069290201741c291b3023a0ec21d2c5190749065640b8d610051047600f806900ba3b442298717205211543a385b90ec5028694c88a280d3007c0108678803f007c1c28195003e017405085ff023a0a3414d8ed90afe35a43e0806917b9047600f838500ba511490a9481210604c408e848d126a2f722bfc385126a009408e85e50eca2dba050c01f070a02840cac06303290d56117857e8143007c1c2805d0142106419a897d1c750286050805d003e51144328bdc814302841aa82791086007a050c01f00ba511401080a086ab007c02e838506aa48524bec051262d210e036929917b120ae3a98e8b284d01a68418419070a01a240fc4910dcb166c857401fa4ce007a19cc7250d4a207cb1986e50912559a00fc3390042033439286a50eaa007c61d481f8f86227219cc021019a1d5400f805d067118c633289bd2cc234da19cc1211a2105ae42186f30dda3092090c3390241028657786651d722194b238fee80bb00841ee80cd0142017488c816a80bb1c5c02e86450ece3b9c20c878482d700841ee80cd01421c5c3aa801f2b0e1db43b187cf2cbe1daca33953b1922461c0da85ef021230fa050d26707ba00843aa80a10c62033400f816b18a217fc06687cf0bce12445ec801517b51f3e1d18355823a0d520b5c5ff105646d2050c63107ba0084066875524ce007c3e784270c9a04bc49380a10d4a3bec0b58753259245f44be8665113a207c7f740a18f9e04bc213864d0c62249c8bf926700420fb41ee90430eaa033400f89d326262a4c0fa80470141274e32681a713a6199496c49d3924e04bc213849f2c8649941d947cf87ba0084066875524ce007c1f687cf10ca2746352875312eb2bbc3328963abae3fba4acc6f30241219631f95970c1a41ca3e7c25510ca3bf44e8463180420f7406687cf0c6217fc32591871eea0e8c08e89348f9f008406687550832413c00f4631a4ce0fb4010863100420f74066918d000a1bdc648875d00a21d4c43b86ad10a63dec3e786b490cb1d6c440881b17be295c4e0956915911d8e38b95870ec51e1638b8763aaf61daa33ccce3019918de32c87630c6e1dba318d2af103627145db8bf117c6446c566455da5720332207c7251bc9103638b90ee86b7196431e8cb710190d56098893481f30b2ca0c401f99c6007c07c82b106130a6c1468387004201440bb40f9825e007e1c380f90832007c216840f066a03fc184838700a10a0e20c919081f30e1c20c801f085a103c1f682130042095420682f305060d6c07c8355056209e41678efb0aba13cc37486f70bf64fbc45d89628abb44ac50a40f9870e106420783ed0426008412a81971146283c4ac8ca1153e256c83080f90c0a21dc43f84db0f8e21340e28679021619441588fef059e0814279435b870e106400f842d081e1034179835b0de62aa41aac387083210b420682f306a90ee611381c486b70a0c1f682130042095445183b905620b3c1658efb1ca2264c58386ed09e50a0e1f6802104aa0a0c4ed835b2572305a141c021032e0fb4109828304aa1bcc1dc82b104f20b3c279878487730e1c1aac0511ef50a0e4518c1b14ce2754141860523b607140e3810b00fe) (ReplayFast.packedGroup 6 0x361408e491b894e4e5242dd0c921ce269a08ec85b23e604748528bdc90b704748f990c90539214617981769087182c9694835aaae1c94ab39573106920fe38b941c902310f481447e1904e042c9168af08fbb1a447bc47cf9c4243123c4c43d08ee42244fb919484fb09f43ae411d823a1e2436281d706fa4b1c1968f4b057e0a341f882d48f77124469047898f120cb48f992670f76320c3008c428f131e243ddc11d065a1c623c4d1f31516499c8f9811d003e0cb42e889ad19064fb4ac183f113f51ca64d68a81255627c2393d63500091c6631f91eb2b151b864c6810f1561079621e84170d3e421c0f284768d4f2d449f689ea8cc704143a9420388360bb4101463ba9ba011caa14631842e031a11dc23b04961c62315cabb145e4aac4cc461b8d3e1d4a2eac9e3013e02dc17e45cbab7e4c3a2d9c7530d424d4217ad1f300a50316a0e920b05ea031441a458fa376145e04385170009152e17582028a3343e41de4463a3ee1d4a213c725283904468759115022110963fe93050e0d106669585f687ff07fc1ff818c87db15640d943dd83fe58b404342f185e2031a144d30f05121dba1dec26b23710ece44e94671fdd0ebe411911087471cb439580c6853b509c332829c870f1c5c81483bd1a261daa1b1d2950b010ce622293fa866b4e4c26886650ede523430d85fd088e3be2184c22d0b56180433f42b1816e0d9c1a48f05064a158c3a640fb8e4a559c07d908a849f172c127427d845209f2127c659175e093c883429593822f2c52b95fd17bd05c632293ae82633d5c76b81591b1d04ae6518aa1045a30aa092d45508c61d3208ad13d222d03ee315876a80b746740294021a06649fa00fc1310042106400f8edd2901007e8e6802100b6429400f405b826200841c392350832199402d84130c7603ec946944080b7045401083870262084c0d7916300b5007e0988021003e04940958727193104ae0108387083204c40318308824b04c401082b1003e0cd477d8c98822b04c4b11802080b7008409887890d4e0d8a010d1cd0042016c098838507ba0af41ea814b22c5016e098802107ba3b7490a40218262016c09586650042049408a81712c424cd2010c13100b60fb400f92bd00420ce45fe4021803e04ac02d83ed257a008475c83af17f9016e010805b02560a543188eb90cca04c42a58dad0bf90a5633281312c6613544b0405b8262016c1d192351f623dea02dc12b0cca04c431f922d244a4e741d98dad052a10942fe891b09ae016c3dd43b382561994098863f245a48949ce8dad090a17f426b83b3084e324420787ba876704c40958665245a36b42fe84d7244a00849ce8aef0c7e007c75c83b31df62ff21d9c91b0766258c3dd4427884e37ac1d9405b82621c949308c5123a65444299853500b50a6e02390d082634734098428385da397a098c29b050604c2265c0910ad90fbe38b85b914310f6e7fc8ff310222b921ebc4b70d850a6e098801f17c24ae45fe428d9b7e0b5a098c28d214a04c43b0801f17fa04c43b08131051a04aca1385352c650a361eb813107b6420c14d828d070e106431f8b6f25f658521ebc13107b6420c146833505360e1c92184191cda01445b743b5858a0f5a1d7c3af076a1d441c5871f0a6a49921edc131003e219486f8be0877b1c5c370902886d31aac25d85e885cf1c24381872d24fd070633884852315068e824879282630f740d183ed038210941c3829505620f6c09882e70cca0ef2173c13107de007c64c429d9bfa25820d1c01f07de2ff4098c1c1052a04c41c382b1108620aa098c3dd004204c433281a307461d4c69b94d50ede4b9c10a863a834704c40e08425052a0f741f683b30716132c32184f303460da4a21829529ae374c82482e7011e025416b8545283632ac98441c187ba0fb42c78419070e0704332829d10b6084c1dec5f71a0a17f214ec58f07ba07041f687cf070e01441588363053614620e0c58f070e10640e0829d214a0c2674e8752853b1f3c0e0c58f05620a74146838708320c2407c81c08613397485290a7217606ca0e0c3dd24ce00841f7858f070e1d4c00f82b1053a0b2c167829b051a09e420c83ed0612014440b80a304aa05241de80f3038230dc6158c3114de1b9c67d43bda4a2240406341c18ba218342f384912b2604d41099425085a070435c885110120ef45d041c184aa2a8458588a319760d640e0458f89960f7401085b30261146610987dc89970fbc00f886517c1123673593288903169496543ad85d6278a1c4c2bf069a52ca1b1c2b12bb24992051cebb28aa443405180a505ae02dc00c82be863b45f487c86ae8637415c876876c8473115ca3b4183841e1dba0bec7170e9a507c3814173895e48920a2c7050e0e1aac29b413187de04ae00f8be080bf06d410a803d842e1dba00fc021003e44b414a8425019a00f4392805f075a04ac05e8a128257007c212829500be008489680cd007a559c392828724d2163c6288d651cc60dc4ab7914480bf007c010912d019a00f439295dd0d4a109414a805f017a0a1c16383290132506c078d36d0051017e00f8021225a033401e9567052a0a1c934858f18a2122402dc05b058e374a02dc6a500b60e8c3a9405b8e4a4984a0d808b2ade017a01ec01f084a0a5409583ad07121d4495e80f1004244b406681310682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21945ec40fb81f61a0438583df136a01b49338a1301462a2c1ef89b51426028c89d8bee81f7028c9338a13192203ea0d1ca0116d503ee00f80fb0bfe35340d184a1297a1814b0244a18bfe1d64413887702161ffc9168a010c0a27e20d1cce325c903ee00f81a31a6e03eca6485fb27da52f207dc335087a105c3ad887d0f0e4abc4038cab1b1e128407d85d8894329f49f689ee866b2cb44e293ed14b5068e00f837d052a1d5c0d18877082e10f481487ff08ee26b4500822122621944a508c8a852b338c02941a38ec62fba07dd1e32b71028e93380fb0146068c1ef82bd08864dcc22183df057a53ac485873b0009068e0518339034610841b788210146068c07d85ff24ce242c002829506de108419c843d1a2e1db423b89f722a6094c0738d090db6146a14ac36f06720cd42688c4518a20adc17e83231bea529a0d1c0fb0146068c1f889b50bfe007c9c98c0b0eca565c5ee8725291a474c61d876c8347499c07d80a3121600140d1872f00a5068e93380fb0146242c00285ff034610f43b68725206a084c8ac41a381f6028c93385ff12160014398896d18a2189a051c0a328c63242051c01f0346014c03686f30dd2028c6718b0f16fe31dc66a8aa48347068ca1d829529322194564429583460fc44da801f10ca2ca20d1d26701f6068c00f82950c0a12842dd9499131916ee30285bb087a52644cc89950eda169c38587ac8b7752644c444a1803e0a5430289af12e6268c4c385a7010626b4480899d087a345ca0193ad0a8a454421e841708ee1e240778cdc852b17fc14a8b6d002a12441008b5e8347068c07d8a1307e20df495b85ff2982503460580b700de43743b285e305a6548c7ba91d483470df493381a307be110c96d84790422423412941a381f617fc93381a30c0200143988ce30c4e0df420b843d206a11dc10594af04a5068e0d180fb24ce0a562ff94990fc1068e07d85ff003e068c3028601130e25cc4d1800501061cc467041a3a4ce007c1be85ff156a269c303940d000a01c439881a281f72604a3180fb00a61bdc68c800519220fc419a8c5081f726041b78421140a0ce44108a7b130212841b7801f01f61d7443b87ff0e5103ee53d8981140a4ab4250836f11521ffc3ab85bb10fa21fc3c3884d238a0a5407d8bfa94f72604502833906de10846b2882187e22084ab8847b088e4e4c65b4a05894226041b7801f140a2a543ae88770ffe29ec394c72901622954a0389be94f712844c08adb152a28141b784210ffe1d5c43f884d0b76521c14a45bb884210f405884770b7608842ec4a0593020dbc210801f135a02c4a438b28894326041b79267140a1b1c6d384a114f64fb4a6383f1252e2f32250c981140a369c1b79267094231ec68944a189421d749f6922725620cc45434da7940a499c9568da6940b26041b792671b66281454ac3f11a31281644c92b10922042c6df80b1140a043c54a4dbfa44a2f5a56dcadb130136ce4c0926706de007c56d8b7116b202c45954adba8c62b6a4c0c01f1426260402986f719c60014a4b86e90de653247818b0e9ae732c459449819a4a2602673c281245e4d124c0cd6525320a04413875b19ce042c4c04d65803e499c6b28d729b4f007c5b88b5916561c943424d739ae6363e3ab887d10fe1e1c4268d8f134628e4593911321b5363e6c78da7135e2674aa087b3087a1dc26d3d0db04521944a798d171665363e5228a3522261eca6b9cb5f23d62caa6b2c01f1ac3338c4d64a91849a44ec59847bb8b4e1eea500ca0125562a426a6c9a90c0a2daa69bca0115224fb45b5472f8bfe4564397810500c533561408cd49a4b0fc46884a79a932288a353c6a714f117662ec94f29a3310841b78e629a27289c44c4d058502020c70d4cf380824892622c2dd03fe1e6a127d269049e3112673ca2527da263a315c7ff02ce18aa65bd25d2ad932ae5078a9f25562de2648c36f0842254493c8320990701bc1bd82dc8347068c16b4c7587c656da243c6ad090d211e31f8846988700949eb44398d5610e261dc59128e130de993916098435304b2d4c0b87e255aa600c0b9273d1a56a32869497b7007c8bb4bad8c2250a25c1c64b1f51280e22c8a0296df101460049299252481a56dd3e120920df4b2e92d6955344e46e24a8b8eb221f43c38be317e255045e74a81840e1dba537c2ed29ba18ec415801700364894537875107da483a537d525278214da536c2ed1792366c9b885931a49298e216870b26e1289e24b80049433539c97d4a1383ae08324f8c41d2029195e33694428b67114caf380c6841b083432b811d1f6e42945ee84a7097216ca4f6c4292631195e48d811c8113034404445338cae14cc9ce45d5808617524a9c63f10ca1994b0a8f9f25ce3542106c11d1236499c4a982f5065a061c10649eb90ca1994a5041878c22061a4efc6111db5246ea90869f0972246a4edc2b5090d16ce94185b292a70cb44a949d3894e4f5c4bec4b9094e2b52242cdcb245a080424290c4830f480c91b814727322bac0c34953a3e604744a984430d020d141be924d057a0f7c89a937329d9258e01484d50bf925862f28f751c424f5c0994953823a254c4b08443084611ca21bc437273525861ef811c92a704748f9895312c22f74774811c92c30e3420b84371d5a3bcc19483df242211e40708b8292a7) (ReplayFast.packedGroup 6 0x125463040a38146284c009812103d203343aa838718e2175484941e98242284c00980a3180e29f40f48c69280e0334116882702162f3c537861f15cd07a600f8a13002604845aa81e900da2d320f4c1211426004c5aa80a3019a1d5420682ab2802424c4134121803e004c509812100a607a4413810b075a043c64585b114190eb60098a13153907a64d6812183d2004c50992670a9204840368827189e042c24a8a89021e320411690cb085a40a41d68af314de2f621d6c2e1141e184491b95f309323efc03591568243004c50980a30a3629bc2998a5b075a2fc409085d58df209f22c2d12300090eb653780131426209c0878bd9075a271228dc1e90026284c2c2851b0bb22bf4a0389930c4e175458486f90dda0014a4b8b068c4f209c08585b115e5146e2c280131426028c451822d0c4e175465086f90dda146c0024627904e042c2d88c808bb3020c807810b021e187c2ea85d90df21bb417080051026146cb0488370f75187e627845f05c210b481485d9941e16c464645858026284c0518a290bb2209c2c2810b114616c454445d99426004c2ea8a9f0bf61be43528725224629d22c2cc4f23be0b842169029153d152693381e90026028c50994e90a922adc2c285d529922de435287250df2448c5a545d58e2e45543b14585a3be313c21682e120522de22a4ca13002629bc596451ba92e32721c3d5870e2e45541c341e9803e028c509801303d2309a24cd23727be54542648117282107a60518a13002607a45378bb6875b29bc3dc86110c7e48b4100937d1eea045c1d692f283d3284c00980a309322cf428d87b503d2065c5778c108a371844085922d1821126650980a300262cf453389d524ce501c60d44878f7210aa198c5d521a1019615e86ae8027007c03280130a360cc40368011104e1244085922518c50cc6009806d00ca146ca4c8331071a29bc24388270dc2113424c451b8662028c0329267002601b459b8a3916a608b42268c4f135a29bc8148fc08933018c91b914d15d212f415486d486630194009806d164e2f2c0088331104d12564e88952890f29e451c4289925a3c1c0584065803e004c03680110922125c0028065104e042cb04406580ca26b20cec44d071a1dd40ce82890bcd0196009806d0022125c002849100ca29bc0cec44d071a1dd43b2955e821b169c99640d5a44a2f72032c19d090e004c0368011092e1254002806d00221244413810b2bc24894829827f050a1264087810d13822f5c482890718a60f8c039877719921e3406a80648933209c085922514ad121e009819d00da28d40088491092e00143ac8b2910ee21fc31f8201244a1f1c426868b0bfe042c4488b2a856729045bf8ab9237a2db20cec0a300262c8c528806d0022209c24b810b021e2ec49ef89ba8027028c0668755090e004c0ce86f7212a09f6a4b8004833b004c1598487003e06740519499019a09f4413810b0022124424c854918a60d4c912851b01622f2a2a4ca8314aa288c05883531a76298c79644998216489462f427d81460044413849102164894602419d8146033459b8b5316b628e41168759164e220440d846105c20d4c0588ab08027028c1598487003e033450980130de61ba437b8005010209f40ce8499280e15245378bdf12b2272c2da87252bb91526a4b8b0e89331bcc5178a6f14bd0676509819d292e17ea13ec6f3152e06745818a6f17d1067678185ff05fe1cc466a4081819a0166a4b935e80af19442168fee8027028c1598487003e033400890530922126424b8495000a004c3ac88751012515c02b9499104e09fc085805904fa02049128a2514de295a040c7591102206c43f884d10fa1e1c43b87ff0f8e534c629822d23c2432c3bf877d0ef210c421787810f8a06748ee8081221e15243d095410b0a19ea13ed4991b7e48945378af080b348945d98a6f15a5015e05187550eb2220440d80cd00ae01646b9827d0bb208b42308353016232c45b382e1156517666588a3a84fb32c45af405984aa0fe44478cf480af2d0c59c8b3b146e080465885ff04fa267a009c48701460acc0088497000a414c24a84990922007c066861f0bb2209c085801300ae043ca4b95f3136d015ea4b8a4c8027042c13f949901460334725887710fa22043e3885d1036189c32c810d23c2432c02b86d50da601642c1882d002519669128a4a8c4f2b045378dbe8bb3007c5908b1b146608b42ec85ff04022c6230fcb171492209c087810b2be626ca299d587070d07de43f860103ed128604187ae87731bdc06683b90009121e051867887731c5c963928b18410ace25082b301460d6ea0080cc8567284c3aa82b32126007c05186450eb221dc3e3801109220d6c413810b0bd648942ff86210d4d0d6e59b8a3916a21964a0a92250402065c08586210772268a159c0a3019a284c3aa86270de61ba410286450c3e197c2578c9312b23ffc299869506b6215415984868cbf187c1008c928c4f0cd4002801109221a2a2ddc7171d69146ea4c8ae28943028c20680cc866b125c00840fb8c024d82051c0fb014634941f8833900a6320ca1a8c508147284c051926701f6128400f8755066a17fc32f896d09a249a464543359a6e4abc4038cab066a1d6c21e8d1710fe1db4328884d0e4a1ecc63744a1a1ca57b421e8bee81f7284c05180fb2876)) (q (ReplayFast.packedGroup 6 0xa6a034c0690bd60af435b871d0dbd226613c8a5e8d6f19345c285e909224f642ff88988bd70fbc066406980d21c542f58d870d6d17ae00f85eb07de1d5434590c928fe3c641fc900527ee4c542f691f48bd717fc352871528fe3c642f58a611b8e008c139933494c304b491693f68bd719342f5826d0dbd297e036905282b7056c0ae8d80945f338c85293a289c328bc27084fb1af1296e133801f054d197e21e865f1501295621e841701060bfc0dd863f1a2e25dc3348cd519ba2e5c85c4a51a41e1d44a924a4d87e2491a524c4a70972511a4a6c69f05da253421c953c946f1ee43b3411da4be047251ac0b7016a115a27fc4ff000928ce01285a0945f3df42778d7694571bac3c94a298e8a316a511cf0b08b605646d44a1fa6d6349a506c0b7232d281673f8d7d02aa3b22500ce411a46138c71f49ef840a3de24f3ce971a72138c74a49dba4be08324e8cb95041926ee911820c937352e44cd49b78c8a1a5a4d9c023002e0a9a4ccc5e3094e50fa4c9ce210bcd26369c88f04930309ac3c6496da46e1324a1f426384c60c924acc6450c424f8c25385e285e319141784953872256a2496c60b291d24a63228e7c92174434a2a8ebb05b912967a593cd094922a6229837d08864b6ca55874e85f30be450948918d3e373a42dc41b202d21562ff8890905b36942e8482199a23a141838e8c903f1aac0d2881721fa0254aa1480d9462043c4cd411982322c52403c39127a51f8e71093268fc34bec29e4437864a0ca413384368f8b183404287bd825a12bc18944c78a62127c26347bb825a33ca3d9c38f056a09ac94a95a482e704b40b9452b8d4a135429584a3091d17ae9c592d3096a04b42f543d5872203f41ea46e7970e1b9c5c047798b4a498a0a1c2bd02861a04221877929f11eb61c6892c8f431aac9ea452f8a5e32bc5d28c5c8f1b4a544f14789871a11344964785abca1e123c0c85b0c0a434a1eac2bd07a91dfe02482a68efb151496d4779849231223a5c38f21b11cee1c689da8e5f0e3452e4729857a5134a70928327a643f2370c453205247bc22a85b88d9f192c21c84a30a560c5c2b643cf8e2e4a6c814876b043a16e2042c3cf261500ce01980848d4f50cc02c454b85161ab42a5468b803e1524345469b8a5600a234ac725076617b4866468b87de1d5434583f91a211a2e86480588987190c261880c8cb3196403a401d825a0072120c2410ed5197e53695da8cb303ac6664637817a1c1417980288c5714b490045d988460fc43a545b187464dc2293c70b0ed908c643f884d10fa1e1c43b883723d208c2152c5b10549146e32681a9172604b4530922487df4ffc02c438787465332178c6210d35016600f8058856738a43678e5480b301641c380cd05660fbc37b851b00090ace02c8387019a0fbc159852705e21d6488e8279012618ac2ec875910fe2134413810f02165264008849115a6263ca3a95c10bfe18840028d6b15e1176643e87870bb118ae02c8387019a149c159911d04f2024c3ac8877104e042ca4c83ef0d6218acae08af90abb4c9c912953b13c10bc63ac9499223a21dc43e827910a61e1c0498a2f144a14b4178956709222f0c51545278a4e0acc1c380cd00b2157495c8637104e1d6443f884d021e042c00889c109225704a3a80050bfe18846b58bd68c6f0e1c5d9455d87de15745ef4527870e033402c92b914ad0ace1c383ef00b2033429382b325722d9c3ac88811036414c13c809316722acc96782e1085a08b48d28b5e8bb326e4178c52d215e20c42cd80e50e7a1c2c903956f0e0e19a417842b38a4e0e1c1f787591102206c43e878700b2033451b8a3b148a18dc29680a32ace287c159904b103e0052293c387019a0164594801109223d12049c41b05da550c04c80930872424487b8de10fc60e8c29387068abb0e1c2ae805887df01641c380cd0bb219641768a8123361144227852707dd19661c380cd0bb20ac638b87b92052597c3b382b108ad189e13c911c8c3f550c14480992121176602c8387019a4644215871720525304b2f844f07dd1756a4690e516de018a2dac7bd125240a22d8c2f321ed0e1e1c380590a93014c37b80050a66146e2a494970a35152695c80528a671c5c76a451b8dd21bcc64944b1a31a00121c3c01f00b20e1c325908a877310f4540438787720e1ca4c8827021600444f38af6870f526402c864b25c60e1a1dcc0590c9626b4971805925722ca21c3d2b91591093ea4c8ac883d30a04564416b86de31ea051c52d12522f2202cc6b1003e0162040c0250365016602c8081014605ac009827920a61bdc22c827d019905ae009827920a61bdc379912b1e0200140b593ef0c0a406413585b5192505ae22c83870199028e009827900b2020482986f7014609e40b5845906b505ae82986f7000a1bcc895839b1006215c935865e8147116406685bb0009020602c845901460ee40408db080b3028c02986f70dd21bcc02c800503d205ac9748de683d30e1c029405980b2028c37b86e90de60014127829500a6004c13c8f01292e014c9f78bf70c0a105c0f49018849f028c37b8005052a1ba43798053049e2fdca328c9280b3028c37b8053052a01640024499aa2a2f6a24ac04922f604ca1d6d17d28b907a64808c0a814712c4009c01f0242284c0098c6f0242284c0098b550146) (q (ReplayFast.packedGroup 6 0x34bc740850104bd049664a812517f218fc878418983120952092cb1106022a9c5fc82bf18620c141a983591982325465f87170b6a56243a68125102a31e465487e92b4d0c1600f8b81060a0c045538b1118f2020c64a8cbf0c7e25dc66c8cdb059633548f98cb4860b0afc6188301154e2fe43258c95197e14b491586391952065c0d7822d14e2118403f8dd48607190c878430197f240dc64a42bf97f210f415f830117f24dc465f430186060afc180837717f232fc176871b26a90c0e180953f057d0c06181830117f20afc5408cbe86070c045fc82bf08420c0c172841103523252181c30117f20afc18181a11b360bb4a3b43039f5e02e42d89476860310f45fc42bf857e2fe44088cbe857f2c4415f8aa719820c0c63c801f17020c1465a83011952169c64a8a5517f10c1615f8aa716220c04654830318f2020c00f8b810452285c22082bf154e2c441808ca919820c0c63c80830b4e174418292c319b908a60878229201d0c1618183010ba233046548c790b4e2c4415f8aa701060c1475d8cdc860b548465f4303992a431c5fc4301992a007c5c082bf154e2c4431e8cbf10c2195491581972af231e47d98a16857f32fc5fc8423192a10f428d426187be491a106c4df09e106161708ab682131d4408441318e9e1b14286875e801b04c400640c196762dc41ac8ab4801b003400f80c101b206145ba8b790dde07b20c2c18503db186400241858dea1bac5bf40d98dce2dea060c01f058e00bea0c89ac801b0b1c161801f001a014c17a8a7c801b1d5406082c705920b0c154801f001a0fe41e283c9005e08340c28b3d135203648d28d4d03da2daa0c2c527030a007c59f89ab01b209848d28b6c84c318140f6c75d10fe2134a07876e805f007c0608755001a0fe41e282c7005e1d3c2e39654830b452c725402f85520b0c16482c70182003400f875507f20f141e489d1005e06144d58e4b10fa217429386d2830b030400f800d0eaa0fe41e291a505520b0c16482c70182003400f875507f20f141e489d1005e06143ae887d110221743c3881b0eda1dbc385865103da1b4c5bf8b6d168229046e88b3f06b22ae20f6cda91dca33dc0ac84611685061630384b0805f007c59e89a901b21d6443f884d005e2de4936876f0e9e35345b5865101ef166c33e402f803e2cf43ac888110360b8455b802f0f1226b2017c01f1659003606082c705920b0c00f815107c6412406691f328321d6443e88810f0e206c07b868b167a2dd44778b1d16f22cb40588ab705c20d6427c904b22ca11747cb802f01a615e43878431001903de06694190eb2220440d887d0f0e47cc8248151002606ec0c280f7117623c458f8b3f16fe2d5c59780b115720b841ac84f920964b3cadc80d30b3a10bc2c34185967a2de45aa8b2d01622adc170835920962d8411095b90b362ebc5b540f7819a50643ac887d10ba054415486d50da6005425e858309220e940bc8185031207b4002849709c62d6c4738da91b0235746a0870f01ed07b681280128263007c1618a7881b30884511822f044e04c478583371b75030616183df01820fbc53d83be81830f7c82483f307e20b1c161801f150607b455e82bf1516007c16182c9058e0fc41f983df150607b406c826101810afe00f82c305920b1c1f883f307be2a0c0f680d901822af44d89049026a0afc02e826181c21db48d292a1069e0984129405d91aa208402e42bf803e1db41a7838904c209be00c946e84c31db412182352caa2a52060cabd1362412422c80c104c209bc0ac82bf1a3909be55e904904de3d447b183050f263842137cabd209209bc7a783071c1e0afe3ec877a84df2af4824830306021e4c7054261826a1484137815902aa39d41308e7884df04d42908d3102a635c41808d6c81832af44d8904910122a5c13782bf01821cdc2908d470602352a137c26f2ba62cd239bc9b1069e03042908a9d0e6e1d245c34a9d9d9a057c73740c1818202dc109814f002e459c04e4a97a0922a2e6f682131b362cd2404cabd209220246f6821322da030415f801928d6468a404d0490f271dec21181d508222cd23bdc04310d604cc05b94b481b3007c1f981ed157a2a0c1ef83f11362412422c82c705920b0c27c87930ef620240af8a8b1a6a3bdc76b8ee101b23b923c9d049157a1e4c07096550eda4a841a78a95874651da545ce891d220c0474941ed87be412416382c303d92a0e1ef834d84e20d3243ac01f135920263bd815909f10efe1ef904907e60fc416382c905860aa400f8b7b13522c74541875910ea20241df8a8b2bc62ada545d04908b213e40ac877b07de41242368321156e116427c8cff1a1609846834a83803e0b1c0298a7da832532253dc01f14f347cc4d6477b9b023d5c7b582611ed1139e3bd8a7909de139c6be4a799f0214046bc4a75840a2b92455c69f11561a7c53190e90e3e246c6a795588efb0dec3be4a6d840a3a6a531c4170f55298612180c69407482c8378d328c7712dca9090fe88771a7c21d82ed2a42080c7e1863a92ff0f7c454482988762a02274cd1f1c6613a471b477b9052360238ec751278a4f0a36fd09108291ade13495648a0f4a043a4426d81c23a9a042c15112fe280c1148c1c80d301a402986f70d4a3c64a3f87150ef61b741368489000a1ef404280290a0e046cb04429b809a) (ReplayFast.packedGroup 6 0x2cac2a986f300b2209c3268fc88d1f154c00f8b2b066a1a3c5f1933117d617ac02c86930bfe308c5f286e9002a209c248810b2bdd1a4e9988beb0d1e2f8c2a9801f165617ac7818ccf15951a3e19a868f0d2318645f5468f8aa60cd45e99171019918f68c680128aa7154c99e8bea8aa701b42a9810b066a1834afb4553803e209c595438b89b249bc9024335a6622fac1c58335177e007c595855317ca1bc43ab88770ffe39a47bb89ba8aa7007c65e8b2a87170e2ca098bea871717fc19a8bbf0c0e270c6aa8a13071654ac2f181170da50e2e31e83351aaa284c13c8bbf0c7e154c952826902520e2c595911d0df2014c9fb8be88aa718f419a8d5514261a1c14785528d0f00940a093d48aa704a491e89df0d421d4a094c3970252154c2f3463d866a3554509827900da051c5759397223a2caa19acbe30c7a4cc45f583350d0e270c325868d975a493a343c01f17c64cc45f58bbf0dee18f459586070d0e2ed4a4c875d159621dc44087ff1036414c13c868d1eee3bba346d3ed14b11a1e9988beb177e054400f8be3066a1bdc595949915960f7c1b7905304f258bc4a8463d8c7a19869988bea8c7b2efc5e68be30c6b125c37b8010866b2efc37b868b066a2f32149c42106ee0a4ca9f42b38566398230ec6f10009185e37c86f11429138e7c28f7f09c636022dfc3a3230916b60878a988543484c509425187f60a8211bc4ad00b508c600f911d005d031662080c4805f00bc11889a50c824b8c4ce402f846200bc4d885ad135212cc11b402f84a216fc118802f0b974cbc5ac45bf846230f42e58231133a41642df45cb9342172c4d48231005e1bbc4d587a916b108c611882518b9626a2118c2311ac226ba118c251046226c43d489ac84a308c44d892730c32268c4d385a713561cd44d085d10dde3452118ca130462185c877870b24ee09444cf934d1339185e11880530dda1acc4d5436b8c6a48947a38d7e846308c41b545cb8b5a26c43af85ad0c1e26c22dfc255133e223c67d45ad935a16b4291899c8b5b26942d68ce3135d16b63aa85ad2572268a2d6c9b10a8216b44d5912b002a4a1c13c8491134216c6ac280128b5b26c4379899f24ce269c2d38b59133a4cb41fe8359130d148e53183ee86d7284c14c836b00b6268c4b98a131d7624944c3436b94261af41b586f900a61bb44d0949513550dae4d389a306d612b4aa089a110d218045c5436b93461c2c509823106d626843008d4310fe21348e1902686d74edc850861b135908c6118864d1e2e2682118c36b10fa1e1c118436b89b6350c93387808463268c2d286f914261d0c1288231133d09461ac8299130d08c637c84db0376224c22c90b10f02269c1188d42846f46744d640ed846e47046a780ec83071b1435f86a12ab103b611b863d030603b4206915d1c9a1a5a11bd273081a32640c18a130532103432d9509046e03347248bdc846f03b411b8183142642c475d96650b9e0e0407942378cb603b411b8645225d08de157865b01da370c362850f136d062e1c685ca830703b42e18baf0c8e4fc477a840d0a4503b612886910e8e1a1c07682370c3903b6128868d0d221d3c0c18767053e10345fa8ea506fa007c076874703161a1c21586171a5225141a8915b0b5a1b7c35f84830bf909461288cdf234a50dc66f91a50b7e20943a44245809204ca0c1d27304a209140c1861719bd094676782458d221a243478c54847b1a84361418383ae1b140c186910d1219820c1c5b1030611c400f874701da0fe41b5823d0e42091211ec23d04a116c62d881d70d221a243628661a0d217d22d8c74703ae16c436086c50d4619843b4869320ee23e41a04661a7ca060e0c186610d8a1d3c28782dc8cc311b483685b10ecd060e3a487210e4609146fb82510cc2060a341c9f51cca26122d8c68d0d06337a283c5072839100e133888c87f7100caa383fa884f17bc31943fb884e19041fd90a5258e315c2dc95c48a4b4e2cb0043fb87f6149433585b08807109c201852d252a223231cc2730ea5100e3208767080618e2213c41b217d0ce619c84268e1f417c18246d5853210ea32ad5b114250a8e34f952505220a8ca6f85350051168e32a86d5002609e42d1870f20a62de2387c6550daa004c14c86d5148a19545ad8abb0106004c75d85a319c11b862e88cdc8b47195436a8013148a499c5b88b5b00da01645bc805b095a2d3c2e885a305322aec9618fec8dab429459946d3894e5562359c835233919f640784348cab2d9c95c89ac8c9308b4977875d085a3c8c43f402f805e26ba304c04301fe075409945b5889a0e344a0402f805e16d41be8679266226c22dac6e11359109ea3484268b633b8cacc4587804e006c15340d9a99203622c1c27910e5083e107949086f316f41bc45279ebe35ba280c6470c92004a0acced31b1205647a941f99a02508c5c84139a00a400c7788f790cea07e4304813889fb10249cd44f98d124e0a26fc6ff20ad12f627e800488ff48b48374473ab860312220c01f026510de83785f487a31acc23f41df83be52ec50841df8dd2312a05fc04303be02fc03090988243150409043bfa5f207543ce844925ee027a1d2c0632bbd0d3e0369498866f10dc239430780a64472182c2991425069e0d39148860309e417a42bf85322e52042c08507a1097e73a8e7f1cee)))) (q (q (ReplayFast.packedGroup 6 0xe2c25484ad002603d496f878a81eb004c1ef92450442052c1c880f507a63bb409c821d2c2242dc0ef42b982ca052c41185f90a12141400b9657071603fc0128491003e12a425685e105720f7c755877d05b90ae60a5924122b2095415c821d00264b7cb08812506a6510c3b48361078a1cc40ad835501af1b2c06b473194221a0c4dc87f513350d867a98df113710ae612a93770296004c1c883d90e3a4b7c15c83610a8a03cc398931117c1208e30681648f171e2c436479b87be0f520b2c38b0bbe17841c8801f12c2052c15e83d900c603fc22681648b032e74002416586c22f720adcc1f02b605921c5c023004a50fa1b5c665003e3d1cb15852906d5060e6b394c12bce4ab4771838b0e92160435f86c503061d440a5882327a11606a6095e71dc650647a585b30e9e03942c0888d18b203ac6b392ad07164cf43cd897d246e1a141c885df2c3a284c589805d14351e6e0a5897c8b031ee43cd876705224f2c35e8753071a1602411c7690bf9208606f860d0a291bee1bd901c84831cac9dd82410e5a1512266cee90cca26f4a6a83a71a2e1dbc1098219099213348e4928d029e14e437d8662841f44cc107929c87db203455e426984d2099c1f690a890133dd46bf85e490030844a4841659aba059476547e9810608a23ecc6030b56598a3d4c6a508d2461c031864b1eea09bc9b69091072d151e7ac8e0d0a8e3d6a3d1c023002e42d466347a181fa4f523bdc77b1525171641293e485e31bac002424b84961714178478383be007c06c810f040a042c3c190c10bf51e0e10290c10e6752b455041df83be285450586f30249149e37e873286ab149c76140d79b063e3c76640d181a225c44c5822d132103461aa87831441032e06580d701a2346a065cd7d019638623cec04d17b51e4e5e980cc8f033c44802816f1d651dee011947a8ef348b451981b28e9751ec0ff472b81721cac120474787f2401239fc1e710d51ba6998823087f3007c1fc4231939a007c0178231138a1ba4a4c89890e7e417c4df86e924ce193408e80fb002253c4002473f8e8e09e439f80128b6753042d94747a0a61ba602986e90dee1bcc4e380051846272a3a1c06d0eb108c64e6801f005e0e7c4e6823100a61a7c3a18ce313951d0e02986f90dda0014a4a89c684632734509827904611cfe4e092b913910c06400887907360c043ac4485a1c61212271c6f5092e1de21d5d3c925a509161d5824489c31384271473b8eca33aa128c2511e991cde35287a08e371ab439d47138c064e0227cc0ef09f1075e0eb89da8dcb0f8c3a546b387c2534234bc5a3170d1a46a3e95bc8d0b12b44e943db89b60f6a1b4c69f06d106deade81b68b630b3c6fa43e9804a0fa2294c6410a510c7e306831e8b531634600459d821e3ef22a6c2df208d141e13c810b079f075c4dd428d85320afc509420787be479a0d7d4a32b5906b628391f2826310841768d17087a197c10381dd082103c621e8828801b00344d640c182aa3c3a006c11d001a2db41fe80f08127192c97a841b10b6405470281af035a0b945c180c6801b024c078800d16e61bb40298ccf16e1003604987610d8e03c4953800d079e04c45b886ef018104c6467829906e604c414643cf96d61bac060409381262dc40788ccf13590c168148f07079d024e08e8093169203c41828b6b0a9a2d4c4d680f101462d7a2a6c5a5092e51cc960885910a61c2c41e8867135a1d0c17683530e0e576c28f807f0a990c1607892d51359024e078861916e6024c5b583052afa2d4a182c0f10a820c12049c0f1023a18645b980152256124413c85b1012626b2217c0bd16e60fcc05e876116e503c605e933116e5030630c8b48817b26b407880bd16d610bc5b686e90eaa16745b886b3002a44ac060849104f24cb45af86e50025167607880bd16d60164af2811c817b26b405e8bc5135a03c451e842f16da2ad45b886ed16be4ae45a98a130aeb3aec49240bd935a10bc5b6811d0b3a02f45b880c10dda1d6443e87870e7e1c2c4488b5e817b1a7c5b68717107e579488180bd209215d436080f903f116764d680f1147a2ad45a98a131d76020c670842f16da1bb46718b70875f1d6443b887d0fda1e1c8238fb922c903c60788b71075e26b428dc69f107e28bc15043af81e22dc42178b6d16d61ba4008869116be04744d6868b102a315c9a1871716a619a47718b0d144d03c655a8b5901e22dac34b8b3b023a4b3c20e842d0a362d7a078cb590d3e2d7c08e862b14262d7c08e86431b1606a420e83af2152208c078442fa55a1a145b5871b07de2cec3458b5316362ad436388eb11da2dc406086f3259e4cb493b842f086216742d487128e3726b415e811d0e4a2f1c226838d0f463542342d2ad135a1c943428de721551a164d68339113a0b7c55a92ad0e3609e4509950b16bd0ce6392868506711c6e5b88b3b208e3aa43ac46dfa91e284a361c3df057a4c0a359cb730d2f148c08e4693a15e0394418469196be04ec08e468f889a0e348174661a7ce154ea73805085470a8c21d43358626095208ec68f003e2cac2a98335023a2f4c5f1933117d60164781864d20ba2b2a08ec3350cc22f8c08e86908cc3154c2f586608d1f1a3c5f3411d8aa6007c595833500a61d6443b87ff1cd20472347c3350d1e2f4c5f1468f8cc21a3c5f485ff003e) (ReplayFast.packedGroup 6 0x60635783bd02f700643c6404da67a013206ac1bf1555026623a89d7141a218a026c17b009a0e3c1c680330f72035404c81472192184452783e315da1d2c19881df059a098a04cd4a30131056e1b980751111026606a838507220e3c1c680330266428404c815a81ab05ec1c6803301a905ee1c8817b071e4bcc52980332c3105ee1c7838d00661ee414d415b80262ff204cc7b9013254ec02490d0809b1ee491f94630f7246441c68033294609547fe89552406544c92b898c8067007c0ad838f072200cc02681b903024bcc01490fb091214c491b81330f8a064c0bd88870a2d064e0ad8181009a0e3c1c88029091214d40cf801f006648dc09987b90c9a07c40dc87c525e643ec298808f0ba64c24619418180661ee40c085e10ecd0606026815b071e0e443a880290e06007c01981b9091e46fc26a84d303e618449018e7d0ed206040a383e303be064ca81820d000906060f9815b0ea201341c78391005246fc1f380332192184424784d521f61c0c00f81b91236004c38b80050ba208142978181041907ce00f815b072200cc02694a30265077e16783b483731a6c014962b1c42128c9ab404d809a06c63258a36809b4cf40ad838d0066012c024812d03be18fc3ba897520e500ce0ad8391071e0e343a88033003654eca5181b1009a199c91692251e8e18b42f69493282a4a24a048772809b056c1c68033294654ec0dc804d00264cc45f041b98362056c3a880332a7641bc38185970036582462884d8836300cc14b81b0836f1c14ad78708836300cca9d815b071a528c00981b717c2056c1c694a30c7e48b4ac693ea8067528c019419f87220e34a96936f037100ce0ad838f07221ee40198029033e120c0db92370ea24bcc381817d264e4aa41c6801307d2518c12a8c470f1606c20dbc60f2b22437a0d8c1b100ea139a0d8d4e50ac101d6984898300e9067e0ad838f072200cc014817d264e246c95492250bce0c4caf9860f033e004c623838f072200a43a881b109121354381871725b6174429786bb04aa1e2c7c541b18f721d44247936f0bfa0f34298944307864cea0cfc38d0026311c3dc89e307220e3c01487510bda123c2c88d450f72597ca31876d288609543c583c106524c244eb403382b61d449ca803302fb127cb04403382b61d441c78391033e06dc954838d00521b3c0d883e903e6179caf9860f11ba17b43dc80330f560cd2019c38f0ea20e44014848f1c7a16443a887b905fe510c00281f50e6a4a6c38b85b301f205f407582c11a0206f46048a010066279a0fac0050ba207d43b6943d078229d20fac0050dfe0f7419241f382b60e3c1c8802925520e343a8819f036e06c44be92f309061c0c91b8769146e176c10392df0bf209541e187170e4a574453682050dd205847bc41b78f72193418981b703e506c60cf815b07220e3c1c687510f7250540d8864d062607d40dbd2f3062e1c220d8c15b03620f2c3b741b1833e056c1c7839100521b3c13c8751003e17dc2fe89630c1e120c24487030e120c5c90192a90e2e4b6c3b785d104aa0f040de8543147229fc542861d2239067e0ad8391071e0e34014819f042e053474f936f12c618342419225062606da0cfc15b071e0e441c681b103721994261415b8f120d0c141860d02b61d4c031819f0c9a18fc0db8953052e205a0cfc34305061834164946302b61d4c35586ad00c617a402683692572067c0db89530051067e2f492a90f72026c9258f95033e447c12c84f70ad50d0e141860d0592518c0ad92a90ea61aac34f80630f720d0c49a895306c2176c25d8789257206dc9258dd1033e09621b0d22502fe0c4ca6e81b686870a0c307860d0592518c0ad92a90ea61a7c03187b92a760d849128313066a004c3c5834326120ca4168837313dd0d0e0098c470f161aac0278343084a13821a1c0130f161a7c37e831507161d341a1438b8e9217421b0c7b90afd0a0e164946302b64aa43a986ab0d5a018c3dc93390bce461c141814b24b2004c01484af008e356412a869f0ba24b7c3c58343840a0d0a141c15b2672179c3a9873702ca0a0a164c15b0ea6051c30893df0e6d0a0e257893482b71d4c35586ad00c6007c14182c902b61834308860b0c1e17742ef836f06ab1aac35680290092010c096949304aa1c042b680130f161a7c1b98371040a20b41a1c52f1f15056e00f87530d5a1aac141815b0052012c024812d21c2080499e81de85931ee4a1f8935025a035a141d46302961d4c14185f7023603d42fc85950d3e01c438e834306e2469a141c7b91ab5056e90782ed287e03fc30490cf2925035e71090cf2a5e04ca038c023004a277c87d814b0722005c3dc85f921c2179c07f875300e2310c39b87290dae1d242e8885b15520b3c19840718722178c3a990e10402052c2fc906f0bee165487d85e7267a008c01289df04aa1ee48ac87c105060d543a487070592087491c80710a3a1f4c3748df102b60f1403690930f16049406b85468593052c1c887b907b20f4c9e882c906521f4c28e43558ed21bf49e88320857337c437441df80262f820b2c60d0296456425680f512a6595c3e0931303361d942268a810d1e1db209cc5090a2217e207ac165029603d432d965681eb059425680f5003e17840118a3728b903d615c81650296208c2fc85090a0a49048ac965709b6)) (q (ReplayFast.packedGroup 6 0x54543dc80650f4e432430680a1890a2f72032c49f27c6127ca80804d0126127ca8a90c90c1a46343dc85e113c601940a080bf0142255444540bfa1a20bf405b8ec0814305043dc951521924634306909f02920ffca218328809b024c24f84ad2a2a432430687b90142427c84893db1a5601348ac90ba814300c424f84ad2a2a4324306918d04d64f8c014943f028217e48ac81390bee2ddc0c681911d9e08441f88ffd0471024e04984ad04d601cc933849f2192183401890fd287e0504a719159031a0fc43d19552812743248c680130c1a35a43af8c9880e300a484893f880cf0504014404d84d200a2018c067006601340c38031008e01c4306826b0a3245640a5925880e35824ac280490ea6032c306819f22b1019ea518071008e00c40c3933d009a00cc033875304d60ef428c8e8b091643ec12a80a1003e556c3f185e9244a024c166927d2612587c16280b7017203ac9e58d2b0e9e150c29381bd03f229fa049c25501263de46db8ff92002034c7f940a180ce011c019804d030e00c4038933d0a3243ec3a983bd091609ac74587c1048a179c2ff82cf04aa09e41658093017e02843c540bf9f0e36047bf8f8504663daa049c25500da1e2c270800480cf01c403080470062061c02680330ea61464aad803100661ee40bf806680e300c414b87b92322013491a8031030e12ec03885e9219e013491a803301fe211c42d8bdc80e3013491a81870976011c018864d0126177422083d50f360b2c0384093809a48d431f864d006209ac3dc8093062e3a9c01480b512a640540da4093806600c40269235057a09ac04982cb279604440144093809a0af4403933480cf09841ef836f04da0cda023c04d00ce011c91b86d9226d011e90192370b2a1f6a018c0310126011c033c0670dca25b2049c093006218448648147009a1ee42f3812713c6127494a943e808f024c0189203246e16543088147030e01343dc917d1526120ca1f802927321b640238041229a0ca4412818c812700c43088147231a293c8c384b5017d00c60198031231a1834033809302361ef4ac2849f005235a494a89f117b9024e01880670c1a05342f18f750125053601880670c1a463401987b90bc2067404c40cb803e556a033c60d231a061c02680330f7205f4b048753267212bc0b2933503010196b0484af005100c603286c30062019c99e831302fe004c0df406780ca1b1c3dc804d00624aa499e83b7146e192c32685db246a095400984c10f16011c0208833057a174429780cb1f123e2c6be8f551eba140c03341118296254c27e83d880cb06c43dc804d00624aa40c3933d006604441899225002600143a987c10302019400d848b141a471c1f5807513c606cca898ead0f161382088c187009a00cc18e875280cb00c40c3804d00661ee43a9831d06260194892818080cb01343a98031030e00cc3dc8313010e01d400d81808063061c02680330f7200c403280190036010c19490d11f3e1abc0ad86d909ae0f641b8844880cb061c02680330ea60534088827100c904460a6804d0ea600c43dc8075017e061c01983d902b604443578833009a1d4c01981870d5e135c014811b01fe43ec0c5817b0009062e5dc82d682f700cc3dc84f10bba17b49478567089a0262088c15b006201341ec8753029a1ee403a80bf21f6061c99e83b705fe1aa494a84d927aa1ff498291b1292602e406185710bba159c9ac83bf298200141028a071e6e04440bd89e907624082088cda3022236620bdc4f51f4a3e2c7dd833b207d056e01887b91ab617e20a6c04d00621ee46ad849c81a7034c90c40bf809a177c2fc85f709064e643a98a5d170a03d2018c187009a052c018804b21f212ec01492951f42024e00f8192806300c40a580330f72024c04c864b21c256340dc8440813305ec1984093809a1d4c01890fb029a052c3dc8187267a00cc04991ab212e09bc099955b00860ca48a380bf0c9618fc42080130fc21e2c7b68d751ea63de47098f7101320f4205fc04329261ee401985e30bde34b4a0a84fd1e49024e02687530296061c01983c9224e062c2b9863f0402109c94a85f125f63a2c3718093281100c687d814b0f72061c99e804d0066249c985812d0be217bc03a81df03e24d5c52e803106520dcc0fa403182961ee403a9357017e18240ad80310826502c18a961680631ee40f98ff907b63fcc6db900100623de20adc075224e502c0ad81f58ba2145a0f9c15b040907c6026803303e2026c3f041f18296061c01987b929260ca419f8f9f0e5e0ba474541df825a19340a6814b030e0134019875323ea4cd431994151d164be494a94928373192c8e5419f829611020c3c299030e052c4be86c4830f1ee402687532062067c14c81870d464a94358933d00660bfc575860b0372488c4dd81df097225f403a895307be07c41e284fd042a58444f18ea504b206942e8852f03e6123437441f384be3b246be8155143507c63dc804d254a1d4c818819f053206e40ef897d097201d44dd933d00661c7444495d91931077e02692a5053206e44dd933d037f00cc9128c98837301343a9903115d60a642ef86c4833f051c3088aea830f40c49e3804d254a1d4c35087b905322b54621860b0296061c03a933d0066067c1b986c513a22e542ef852f0ba23a6450d419f85320b720c9c0f50265) (q (ReplayFast.packedGroup 6 0xc44014866326da01d4065c6112c5611fc490407587f2095403a8e670dd1022e00b803101a6032404082b1013e4cc493380370f72022c3a980cb0e4a2274aee8311062a00a44ef80750cc6041c9b683f904aa399c0bf81bd00262612065c031006e499c064933101a6027c04082b10116005c00f87b910ca02641fc946d02fe17440db8311120201d426c8c9e813300c401b926701924cc4069809f01020ac40458753002e007c3dc8611149e57cc4c087a1072d022e34f86a50d5a08144ef808787f209547bc878b00b2228a00bc08101a64cc40649267003e00dc01887b90032005c1cb875300c6021c325953b096a58ac1aa80d6810f4cc4064803101a6007c00c8017072e018c43280cb17c1020606487b904820dd4040808b10f5020601880c901a6027c39580370f72521c8c885372ace136400f824106ea499c04c8081064a19c40ff800514d2021a04fc01f0aa5026608880c90f7209048c8948700ca1cac0699267006e00c429b80292ace1364072920b0132027a072c01f0ed2546c0828660813f559c1ba801f24160014534809f065201d40728086813f0dd484583170252078407c8467013d04a6167820e822303243dc801f0482464439580d324ce00dc01890290eda4eb43b785d10e5a1c941b28477131a092440091950dfa0ca43a988a7052e539c0028a691899034e06480d301e74ffc1dc40d38f724644a5180c905da0ff49989267006e00c4069861107f203548ec85d101e6044402885591bae10940d98005040a2a4c57241118192575c54040f38f7200c406480d30c2200dc1fe80d501e60bb49078a51082241bc5b785fc81e70bb4695920f08220e54228814e81ab18446d6961a81a70324537826b01a618fc5778d912c29034e06482ed12022a040a28769083210dc52840898d0e0222064d331005b00dc01887b9005a03348c880c90e321ee401691910192004c14c8031005a17ac64540cb852e004a064c031005a4ffc066402d806200b48648c99053a40dc6c689d904d614a2050c66f0cad027e2e880f281331844012877b13bd00b6016861117fa0264a3d8d691931026630880370032008c01390090726168409193350c7e5142044c6110252118a040c7b90ba20ddc6de940c805b0224040802d06c61ee48c8809901160dbc782409986de0c8c9e58f3a810300b43dc80891a2e1994337866d052e4944063808b12a100b63dc80892322499c00f803700620dbc016931b1a2e10f427c89f704a65244070866523521db4453804d01021f5484f8099090650142ed908a81334d3c2f68992810306cc20580250f462a4c2c7404da1ee0204208402d811200dc018804d06de1ee48c8845924ce007c17f8363164a16c46f9805f1996311c534908b13c6027c78283252c5a0b0c05c80c90526021c278852f2ac613642f685f10bba1b1c04c80a1005a0ccc1af8fe70a421602016cf671d1e3cc40168da081431fec3fb87df108a22f47e98f671f9e07f42be865281333eec7d684fb1b2901363dc80892322499c01b89b506c62c9402f8099013e14bc2e8847b29b23cfc02680d51c89027e3dc92a1228e263204cc377131a4cda044d2670062027a026c5d10a5e3dca01bc0370c3200c404483ef009a18342668099014204c45f040a18062022401b83ef0c32013430684cd193102668458088806f022404c8037095a013430684cd211604c45ec4099806e183402684ad011213346454089a4ce1864026803107f200dc25680892946273a044d4a30c32022402682550f16013401883f919e902263dc8031236e016201bc01f2c120134306809900924c3407e80ff2b0a388406580310c320fe487d8255063e08048c6803720ca034c2859560806f233c065804d006218641fc90fb2b0a0954050831f0c1a08048c684db05fe144c837811103fe1d3c2a190931c8e3de480087471fe6400c01b8675011104468c6860d04020264289906f2c120134024930d01fa03fc06580310c320fe487d958504aa034e6f889e514a22702065c01f2c120134306809900924c3446795850eea4284018831f040242ec098924517c202d61f78bd881430dbcac296090f721834100804d013242841888e5f059a012401890fb04aa18641fc801f261a03f415c40998c3200c4026918d2b0a43ec04c8013013f09541fc878b19e902661b787b92b0a463400996090062013418f860d04020c84194904903fe0b4c0509245013220ac5f040998f720ca49ac809f016a553448e8098814318641fc40998f720262026c04d0c1a582408b94492a2a4324050816b149a43f484c84c90bf1028602692a71962028401880bf819a3262050c0a106e60134b04918d196201943dc945313be46fc2648775219202fc37f83251e0a1f4c41040bf8e920282032c02700c902860268cb10c1a463405080651db50286039804d21f618348c684c92c12514c2638775289200c428a87d32522576ca82404daa2a4324306918d006212b424f804d014202fc322863f0bc2019403380cb01a644144aa8ffd24ae576c3af8be100b22f62069c60d1115032e30685f680cb1ab403240bf809a127ca8a90c9231a1ee4a8082eb0516278a050c04d149a024e124824080cb0bac0db404da1921834050860d00ca43248c6804d0126127ca8a87b9213e4f6c695812307fe2542032c093093e) (ReplayFast.packedGroup 6 0x2294acf855c8213030c00340df800e24e4061c69f0541028e00383ef10ee1fb403b807b11de10fc43e8787000e0bd4509865511ca23a4448870b0e7a16ac933842e8137001c048809b014602a66c28038814702441ef80910136527c04fc0070a46230a04dc09b14c622ac486409b94c62422048c131012223fc1c6809b118a001c03694991232186c48f409b812223fc3c4891e812304c400380cd00ee01ec04888c50f32246434f83010fde0c3404bc2790541024600380cd0122246447f894d05462452048c00700b223fc1818914800f4cc449f80a9124602444b78007117e01dc03d809b11be24ec3f987cd012d026e4b5893f012225bc03e807701361f2c41d89130146499c49891e5129d026e49f80a91246001c45f809780f201dc0e481c723c2042c113894f258a22b2048c93f000e22fc054892324ce253c8f0891307f624c43e5883b00fa01dc4b591f10a9d001e00390a51225001e0549273214a001a02acfe91ee2116c7ec400780aa01e403d801f01863f8404d80070ede1dac47d951909be3cd40488a3514320d4478a928f271a01e403d8717068e0e0c7988f270ce6245c46883591295024622a80c7076e01e403d938d1e52465406f80e3078e0f1442f4007800e1db404d80550186050c9c68fe1003e25949d68097012233b4a73907e81230e8c04f80910a6d025e03d807907ca3ca2003c09b00aa030c0a1938d1fc2007c10e80070cca42f4674907f01225544a7340078186015404d876902864e347f081bb000e02ac03c807b0cca4c0479581e30e0a051478a86ad0c9e1d9c04b8557032a079c79881091ce243cc2f78f328137030c02a809b02870c6c37f94670ed9026e0a180770135030e02a80c3028601f403c807b1e5e0154a3380550186007c03c807d00f61db40a38f2f1e860c6c62087d12052099c0f183831e423c7479c845b118a238c1408d491231051e02a80c30287076c07dc1dd0ecd030e03e807700f638d418d80c30eda1f4438f40c380ee01f403d8e35055a030c92a409b80f6335a02ac9ed120e416495389ed013601547f080fa80ab026c03b805519a227b403e807b1c6a0ab420482ad085201f403b876f0ece074c70b889b00fa01dc0a981611bf217bc72c40558136015415681d920b9030e1f28e4280ab27b404d80fb0186164402a82ed2782207c9c640fb8a76576c176938d0342510a04dc4292632241c07d808f012a026c214807900fa04e481b90bd19dd04e690782ed072a104422885be8263007c471405580aa14f207dc1dd20b902a607d907b0152105c48940a981f602a449f40fb81f64b4449f4129917601e403b807b026204a46ff8e231c4a54343648e2a826322ec08f807900ee01ec7048e392a1a0aca094c0770d961b3472b86ff2b91047e03e80771c9e389a07dc0fb023e47ac489411f823e007c8f588e0823f21bc08f8077045247ac1fa8896823f527445940fb803e01e403b894f001a21bc45b8f9107ea228207cc01701f200e407280fb0c6a2b8207dc0fb01f3016401c868b002e03e2088c5ab1a2903ee08886f701f5044600280e5806e039207ccae3206e2b1a072c3ef0bd6525c07c803900b203943aa90c90c1a26541fc86051a1d0396072805881f3016401c8aff01cb0054248958481af226400940c982e6362c0d488512122104a01cc0c900720a0478086052932014c0368ce30d621bdc00280590de64324b2290188073007c3aa803900a61bcc671869681971cf43b886768143193c6f4856f012e1a6a01cc0a1003e00e48528b288073007c06589ad002212443ae8877014200e495c80d716462cdc6c58a43000a48940b9811b2a89035e06480cb0eba21f43c380a1003e26b495c8881103621fc42680d70b462054328866b0cd219dc2cd8ee32535035e967904b05c210b42d38221045e2c9c3eb802f083a362c08f82a481430324065875d10fe213400f80a100b228ec0088a5f092209e44d691430025032e064801f05fe1ac43008605000a00bc065918d0932004a065c01f01921814864802e8073032400f80a107de01b4a4c80cb1c961d74302802f0072050c52040cb803e0fbc340870b019201b4a4c875501961a5c43e8787135a148c39e859b2a8200442488b29215e2c9a065c3ef00da526400f8a908193007c00680c9069e0fba064c01f001a0324a4c8f1300a61bcc37b827d194d032633c801f069e0032050c1bb00b201b4a4c80a104f2004c00f800d00da313c3aa89ad257226b459495e514c61a5c8de8b38814306ec52f805881334784458408b950a30341168c6a8113120c7c1407589da0012033c48d1409005ea5180c900ce018c00b803101a6027c35287252bba00a40838aef24d2007c8e9810100ea41bc3d485ed0ed501d6065802880cf1ee4064803101a6027c4328067013202242a5943e80cf034c3dc80c900ce00c404082b12662499c01b83f908de035a033c03101a6032404082b12662499c00f80370f72022c03a88650a96019c072875301420e5a072c69f01af081404340a1819200dc3a98ddf020a02842fe40678f72032404580d300ea21942a580170062027c01b861101121e8404f801f072e019c39b87528113184400b80310192034c04f80370f72461c2d08981011101d600b808100620324069809f2662499c01b87b90e4a22748e986a52bba))))) (q (q (q (ReplayFast.packedGroup 6 0x2c01288db1aae234a012c09100ee01ec49d88f70502256a005c7ed0015003e3f6809b000e1a7c1508279003e002e08487ff013d002600087c70136001c00f800f004a002401c80330d3e025c04d87c7001e000400f8025000e002401c80330d3e0a8413c87ff0736002a019c0911286478445c40258136024422c923f0856009445d8f190802018a012c0070eb21bc41578004801f003c3268001004a428c4844025800e392c03488ba801f026c28d80068013024446891e1115d000600f8017001200043f687c701360244003807700f6230449d88f700164ecc07688ef2bca0162005c091000e02f485280988013037c000c7ed0136001c03b807b0002002446187af12121a7c0a182a080130024000809b268e09e4005890909665482005c0090136001c019868a80131ffc1cd80011206001c41b807d00ee09e400992290c9a001c2f18fdd062500063ff8e690016000407d80070fda01dc03d8a130026002420e809b244a06a46c5812d023642445e080288017000407d8007106e1fb403e807700f6124496e8a1300161ebc2a888c8801720dc03e80770aa224aa000c7ff1cd2026c07d8001096a5484005852d0fda01dc03d8008801712d43f6807700f625e40219225001324e43d788cc80031ffc08f809b0002009449a40018ffe0244003839d0216488c08f864b01f61f1c04d84590eaa461c2f4800105e600a4005855b001e002461b817912a60fe2004c09b05e600a42ad800f0122001c03e92fd0812069401a800900da3f94808845b1f0d003e048807900fa3cf497e8409034a00d402a400b81361ffc08f807d00ee002c72187010ea5002e04d82f300521ffc0488007073a042c8c3811f08b21d540058c37055a05e4380937707f1002e04d82f300521ffc003811f0f8e01f403b81a5001201b43a987011cb500260488459000e1d5434583f911724f8c8f089428003192c3ff839d021617a425480fb0002416404d807700fa01ec71a87ff01220e7408591870c9617a408f83a5244612a44f09067271a38bc0048817005206cc13b821504160b1c7188e0f08b638b2004c07b00ee4e346958def2b92024422c81ab0012383c09b80e709d20012004c7ff211e001c053800b015e02ac056807700f6002400784c50de238e2000c09b00f201f403d855b227e3cbc3848fcf25fa1a9440b8f65084a06940818fc7221a3b7c0008d9e823f0e7408593272a76424207dc0911102206c3ff809b05da03ec21c8e690c3d03ee3ff800701f60c0c734801281f70244003888110361ffc04d934704f20a240098751073a080cafc40df803e2382051c3532831027e1cd88c08137001c029809108b2033404d801f135a526401888d8813724344ab809b10ee1fb4048807700f6027c49d88d9083604c43b3409f92d2001c04884590306033204dc007012211643a180cc8123001c048809f052a1d62048c0a3000e024407d80a3013e001c04d80df0eba17fc08f82790dbd047e00f80a3013623dc003911d01bf007c47b800705ea09e414c812911b5026e04d8091000e39cc90f828d028a037c029806d00b657b48339069227e22ec56e811e828b001c03e807705ea284c3628555227e396a051c0070122027c3a183ef0136028c49c412980ee01ec3ca40a3800e027c3ac86f9000a027c00387590dda22ec3ad80530d4a17fc88484d11241026e04d91eb0121026e003809101360fbc48480a3000e0a34487809f0122001c3ac80530dda0ce445d40df813e037a051c0070122028c04f800501be014c37895ed1175028e048931d012225fc04f8091000e0fbc05180df00a65944af689432c96418445240df8eb2001a051c007295203b4509886f1d4e0a34739921f051e442401280a300a6016c34f95ed029243d420f8add0251028e03e807700f6396ca048e38813f024405180df028a051ca4d863f013e4b8c484409f800e0fbc054809e828f241c0038939049a0fba0a2c00701f7256c291890e81bf007c07d88770ffe001c0a280df051a1ffc0a3814907f623a40a5d1790735052634f90a525c601e403b807b008a05246a7814b036e18bc700414b82921bfc90f4149800e42940228a130d3e51fc38188bb15ba467408f8e7329fa45d20a3c007028e05240a584031425052e9718007028e0524029807d00ee396c2b1856512ba0db444a4149800e014c03e807b1fa1051e6a7825081bf001c47b839d0216037c1cd4145915609344b440fb81f621da0a1c8c30fda01dc03d843e81f71ffc00f800700fa01ec48788e1073609e43628e73258e47cc17a8a1326f215547e840a390ee0244003809b07de028c00f80fb211604c4078869f012f025c4704131906e01f403b893d24ce190409840fb8842255c484843d0cbe0bb454080fb1b3504c64a491e5125d025e3ff8007012e0e6a084c07700f60c32051c00707de21dc3ff87ed00ee01ec051895711b2007c4d6839d0a0e0c3206fc279079d028e00383ef0146234c34f82a1119a21dc41b80df119247a493388d081bf1a7c4488fc30696431c93f40a381be007c05140df800e0fbc43b87ed00ee01ec186827901be04243f6807b00ee0c3413c800707de20dc3ff80131426108c321890912560e740d491e9021607bc1238942821321dc3f6807b00ee0c3413c800707de1ffc0848909073a18ac08588b9021e) (ReplayFast.packedGroup 6 0x7b464d407399c601340088072813727dc98d40338e460d9c3a44011800a00cc8b88010806700440028bdf082e00cc1f78c8d2322028a019ca6317bd0046008809b17be00140508bd900662f72050c0a1003e2ca4a4c9053159209e4a518012814301b402985bb01c9026e008801f013600145ef8b29015e2f64a4c94c51591026e0088bdf0152193c00291030b822df489e85331aa5004605580a1002255f400240118156028400f800501362d9c646868b00da004204dc53301360332055c0a1003e02ac00280ad0a660334226876d0ede1c842258ee322d102be2998052815b32342a4809e815702840558005265e325a055d0590153001499781148143005c00280a9142602ac22680a10ed902ae0668ce30152028e5098279003e028c5b340a9815219e457c8c8d0d4e00e2054c01f00da027caf28c8b2bca007c5b295e500da2b5a04fcb6715f25264646409b88364054172838d089a1db43b7872106560de2026c0170099004641380110922042c0bf409997b2518c1f740979092219c33d82210e820d4c98d407383da3262026c09703da01340398c471832026404f8c9915f6026ca0e409f9832027c64c869f2316467488195c2814f1ffc0a5409f95f6026e16f8c9922f21e44823409983da2bec60c8097191e3f8c427842d024a1db43928c9880e7013404c809700e64d04002809f0e16026c6088359014e01b493b40a7a68230440668b9b0e4a08fc03f409b83ae09e405080cd0d3e4674392910303820b7c04d40a1871a11349e8902d13e234ac20a409f813e11343b6409fa682033404f8c11173601fc3769497191101fe0008359268224dc88e8f2d104e1d6493b932d04f60cf4218810b10ee22042bc87ed10360b8411080db0f4a1e7c3f5879705c624ec03f81c3027a2a24086841d23a2320204fc0cd03ae1a7c905941d04f2440c83782df24d2026e180911d0fde1bb48238c1280e7025c56f807315e6026c02986ed00b62bd425587251405026e31381d680e7025c0268ad315be0264379905304f2026c039809f01f101ce3798adf20a609e4039809f8a02184a039c001089a0e343798adf0eb221fc426887d0f0e0d5c1ae809720a609fc142827915e2027c57a801509222bdc38d80a728160694050870d0e72116c112822f0af6263c03983e31b550286aa0873d15c6166c05040a780022bc43ac887f109a21f442e88770ffe232c04b8a25024208b4a698739093611f4368409f9af62bda04dc6f30022313c413849108c21174085800103f61bcc4659277265a0cf42bc80db0f4a203c21a83b72bc203e204cc1ed17c207b404b8bbd01362b249a08bd8809b025c0f680050132027c85280a7009a47cc64c404d882e10f4147829f217227dc5e9804d20660bda053c1d704f2028e5e9830681372f840eb809b17b9027e04f8be081370a3c34f809b2339027e04c81d704f20a3c88e805300b61a7c04dc2e7095611ca04cc099191e026c04f89f907e226d45ec409b80a61bb404d8c88813f209c085810f21822a2204cc09907de027657d828110e6049464c809b8e4a0a1c3b69261087a1f0a04cc3df136a2f84379824e812f07b400f8b69168e026404b8ab301362d8405483ee8137007c5b4801f0b96026c00f875910fa1e1c0eb809716a2027404f835306f60b2cadc82fb0019027e00f8b5101361d6443f884d10fa1e1cb09800d0bb200bc30291c4813b2d4455985751475025e00f9463013a025a04cc01f03da2da45a3809b167202641ac8ab3013a2d8404f86a701f1027e00f80a31359027614c81d68137007c02986f30dda026c5b08b631a7a280a04cc01f135a007c0f68b690eb221dc3f68b47265a49dc3858b39013a2d8404f8ab301322d4434580a38f122ca204cc5a70131027e38590ef007102760eb92d5283a09e42a68ab28137007c02986ed0e4a2d8a04cc01f21de003204bc3ef16c102461f18d1080fb284c31d8ac5054101ee147895880f31b944944077891214142aa902b0096022480d800323e501561e1810502e9010e10983c30ea500d62c58630804b286c3748025206e27fa012c02513ba010c508803501e207944fb92e300aa105c341804507d62f4c322852f19b9015601289dd218e27fa021c02513ba007c01786b1008608c420b843d150226e43c787c90fde464400f86b11372266c01289dd087a105c4c2802f13ea1a0c250830f05be0d4c2088ca52635010e374802513ba1ac401a8a1d003e00bc21e8043137221cc3888124808710f4211865f05da1dbc9b8808f0822085c1d140358dd2009440889dc804b00944ff40338e2e06b2012ca1b04620094508869f003e18fc53b953d0c7e4ebc6c58e20804b009481b86e8804b18fc01289f524ce282422c878b006617fc30680052c2a125c28f91d68067261431f802524ce282400f802f143648b4404810b215a1ed467281010d06483c3744025a572286a007c60d2a51002e5ae8a4701062af2004cc0322a5001e78d8d5f013a41d407184768003001c00088770e860024003800110ee1d6437688bb0df209f404d4009801223f404d95bb0012000447e809b0122204c051845c8013026c6718007000221dc00488bb1c961d6404d801f0c3a256c2d192d50caa236c13c812880130004405809b050e0aa41dd842d0e21000600b801f001e002400087ed000e)) (q (ReplayFast.packedGroup 6 0x53a40c28b3c81830a7c0864057845a4bbc02b9130817b114c182409581c626b2047c64f07461bfc265406b85da107404783272bb60dc414b806a811f1074047809500d704e40d281a10b7d013e0e781cd009e01aca3040b58b56032a051cacf00722fba04dc01f1661024e0368093165207a45ec409996720ebc55940978df20042049d11d1651017e16f81c080ab001c06640418016421a00dc0172c6d002e9688007087a002c4b28c9880174b4400587250eda10f400394d517c1002e00d83f3000e0fc401284670442007c12090290eda25948d2876f01ce090c07080ef0e1619445f080f30082002c633800700be015455687e91629017e54c94f7160901562d383a9012d002e34b800b00190106003801f08ce46944b2876f0eda0094092846d1dd60fb4348902f1b361d4402a8433007e0104005cb5d0016169c66e40418216043c4278a851542292425f403f8b5a003201dc2ef187d00865f982811669006e01d801b11563d2caca802105b5006e00d946306de479c2228ec70077039c120401b800e1d840928ce3003e116400d8021252e3f6c020805f05b600ec01f8e47054e296c067825d1f8a4ad43f3405f84f209943e187bf256a2af45858873162901067ed82dd05aa3e7401d87c31c8e1f947e2401b803600861bd82408037001c67187612b9e4a5c00d82dd05aa00ec3e18dfa8037338c3b080930f06007c00395cf212603641108279074220143e6801b1e3e1cca004c0c11bb5001e003828d028600840048bdc8067413c32392eb0cb6469423285b680130084004905b0286105c21e8d17206a1a443b64021800e22ac003800920b6050c0108417087a345c3b686910faa0e542524021800e030c003828f0012001c34f801f0ea60e5c9b69222801300cc0a1800714260024010801f0d3e0b9c33888ab143100ce004814317b900268528007142610f43b68d17082e050c00f86910faa40d4854839527724672003c00907de050c0038c8a8037090c1204007828600241f78bd9000e10f437d82408013552c003c143000e136c00840078286052400384210012006c21e8a8124a2074200dc1430132001a004c007084254fc1bb93a100661634a0c8009003650ac22393892b1e173c00989471d41006e0038033254203ea004c43d26aa4c6c04d93a6800f00249a68143000e02d2004c1490012006c3aa89108037052400383ef0082007c0a180050012017c3ad887f109a0d4c0518d25116a006a051c37d0011017e1f78c808083001400f85ff1b3a18042e680f1002643848c3926f2bd2042c09a8d3502da02f2004c0090286001c1f78bd907e24a5a004c1490012050c00383ef003e36743ab88770ffe068c020859b21ae19443b5876f0b1a4e245b080eb1e0209e41a682d68083007c00383ef02923674004875710ee1ffc0d1887f109a050c00280410222006a020d29b1915006e1f78147153e4fb450740098eaa014ca0c8204800f110c96d8d850082001c00d80091c05006e22191f907c2420405140078082110c8fc806d029200143aa801f00be03d400d80e9091245cc003856881eb05248fc804100da1d5426c80e9888600141ef88a91ff211e42cf900315ca139483b95d080bf01b40098587075a0f7c26c8ae48083361434091f90292001400f94e50082004c2c383ad059a3132020c681068a110c0a480410032008c013837d282251da020c6811b0a05245318c4100be03d43a8897f23f2006c26c8681068a539422194770e12052c886804101d2365c3d5414b974e11ac28b40f5a5b6110c8fc814b22a1017e34083451b0a539496d844323f205240a1805f188225fca3b8d63032a1094941814b2a1e254c07a85168297086ca584149828618a41f78149087a2f620a4c62907de050c3b687251915051e2d18a3f005e1f6400641438cca4ffc0a18147003e481c009949b2251051e8f5814325b60fbc5f74145803e28642c9853925ce50243928753084a1adc9f541438286284c82d91912afe105c43241438c7e4b8c0a1922d0402129c35e80028287051491293ff028505160a285df233a051c82d8ee90539051e0a285df233a18fc00f826f06d61f3a0a2d1eb26ce35548648b24828712b42598b24827b06bc0244035806a085c83e41379a061d22090c9650ea6101c95140dda946012206dc0dd0aee036a06ad4c1018e23d4a5f40498092060c95680d502423d2c963813706fe1d3c07594fa8243129c11e40d58242035495680ed03064b1c9e493312ab204dc1bf87490e9e2a8c0758ec707f218440989386826f5304b2a8545018e08649f3876a809353048ff93b7065a18349e486a3009204bc96394af20d504c69e4943f0d46000c36040d5aaea4644259864b022a060ca60817f291e463406a93a90ace25e42e3873e8243048425993ff095a0454b1b8b2517b904a620b843d21ed04869ff8115259a27ac08a963717b9045634f86bf178a4eac6a78717107e1a7c81481832cbe51041a48457096e0bcc663410d87ae284a084c80f01b5040e9549483032643ea07dd53f270a4e82078c26b0f3a1dfc2f340e584f2038e036911c81bf037c18c40018002545a06fc0010eed036e00087a4817b3fe46db84ed0f0102be0688039114502ae5a29362815326642f240a39a4e11e2050cfb516c501ce2e99383235d0046026801100e6) (q (ReplayFast.packedGroup 6 0x7c058800116c200bc310948f003e00cc02d800116c203b45b38057016200bc17c82790c4226b404c804780ca02a2000c05b016200044bd8a8905f203b413c8a8d00ae1d6443b87ff05560e82000c001073e011c02d80ed0162004c13c829100e225644fe4047808e004c13c80e3008e004c13c805b01da00cc05880cd00e22be463289fd0106188418087ef1bc6017c186407180ae4472023c92d00b5000602d8645003e00cc058800f013a304449b89f90e8601b4310887d11021e1c40d80b528f609740238af317b200ac64682e12096459481d83e3056a08ac1118001067a220c6804047813a02c402389f8804751ec01180192716048c17480710ab254a43bc402ba1e2413c01595eb0476030a05ac09d01ca004a058c011002e029c05f80cb191e02c40198c19044e02d4087801f02a2016c57d82810742200c40287ff10ae1f34409922105c2049464d80d30fc6170c77395c72c1a16a429f40d39e3e319a065c0b1014e00cc05f8c19044e02d4087805b01da326c065827907421ffc40982e105322bea065c033014e02fc02d80b11832089c05a810f003e05440658c670f6a2f840e5808315f610ec64c40cb8c8a1f8c25992232426548415f8198817f02c4b2080b5803e02c40198b39044e029c5b486070066007c59c805b0eb6220440d95a308bd02c602d80a7151e007c303875b10ee1ffcaf88a3a814f49cc02dd33100b602c408a80a7193102c60538c99014e323c5f080b101a62bea058c0a717c2007c5b4828100b600441cd85d51006049442b9220814f00cc02d80a7009a02745ec803900622b22053c0a7022a016a053c03300b603340c18bdd0066013402d409d8066003c02c8b9a80b7016c5ef805b00662ecc00f809d00b62ca204ec0a700b6295c11680b5002216ac0588be1282619fc42487ff254e0e6c13c92ab013902d6998822d002216ac5f0805903ee1d0a053c11d00b74cc402d409d93f247cc4fd405b80b600cc04e80be80b700cc00f80b5013a029c5cf8c9b190a168c00786d506020384a038af91072016c11b89fd1aaa12446328c391a41029e019801f014e2ce460c8b8d001e015c07040a78022029c5cc80cb174102c62d5860112bd029e008803301b2029c0078c8f190e1bd411685ab10e20d4c1ac8afb07fa02c42c1812481b3007c5b4800d01971be43ac822d0b5607da053c011019e032c0538812819f1be407040cb990e08b436a82e115f502d604e8033003e28ec5328a4b150e2a349988a8f019a003c18088690daa289400886f920a9027604e80b52662326a05ac09d016a4cf464340b5813a02d400885ab089a0e34065822d267a32643d68afb06b221c403180f281974cf454740b580664cf460c409d80620044226803300da027460b8c85151a1804324409d80221d0c43f884d006602745698af10612289204ec0110e8621fc426887d0f0e01b40438c0f0c0202d2043c0110e86220440d887d0f0e01b41db904b22ca0b8481d90550af216bc19e81fb086a24cc0844081956600e45b04033a5a2001c0198a6317c100ce00392d10066323c043801f16d2020404e40c7803e2da414086f5151e319c24b8083090100ce00f92d1000e032c0128b69151e031c63380870022033c0198c8681970fc400392d1136a2f82063c00725a2031c57d8a8f003e2da42a0808324ce321c114802507e201045f040c7a5a2001c547801f16d2021c15f8011211620bc14c8df3114e0dbc82481ff05a60fc401280cf0c8a321a02bc6f900ad021e9688087018e326c02c8c8c818f001c9688c9910222f82043d2d1000e326c96881151931015e11b8004809b007c33c95e5089a1dbc1c6876d21ca112c026801300ae42ec7cf80170fa216d202bc63f21e244a2026d5e5089a1dbc225876d11ea1c848728453071a0fec8c885b92a6233b4046907509460e3485d8f9f0b6a09d4014400f876e03346718087076e0164007804d0026015c6148279076e03341cc911d1e021bb42ff8c2507fa03c2061c6ad00460064aee8637085500ee310947b0d5a008c00c86470cba092c1c383a30076031a026c3b700b2003c026808707f63042043c00f076e01645db404d876e01640078a671852192c8c680050df21d6443b87ff009a015e00f8b3c809b209c955810b2a562752007c3b700b203343aa800f003e013432580570eb2220440d801724ce032c06188272b66021a065c01f0ece40a4182844f090d015e37884b0809b005c00982790eaa0edc00f800f0d8e016402680cb00ae1bb437880d921262c241cd8f01010620142ff87cd0022499c9168ca10216339202bc01304f2007c1db80590eb2447443b8ab716aa168c3f68359061d01361db8678801f003c1db80cd009a1c94352889d002e1d4c20784050ed9013667183b700b2007c5ba8a9b0eaa32cc10286f9231a31b400982791e020e6c2ff8803107601349338201193a12442d38d21002e2c1a007c3b700b2033402b911d104e09e4085801301ea003c5f6855d191103d61db80cd223a09e400980590eb221dc3ff950b17b21a9408f875280af0edc00f8059147e2dd406687250d4a0d6c00680570c021612079c6ef0df20492077c4f327d503a636d881d004e1362054c645015102ae055800c81c344742838826819f4aac99087d88187030c34b40cb80b217ec88e8a3e8187) (ReplayFast.packedGroup 6 0x14200ec007005e003c027800300564f24a1f8299003e1a7c8ce93b9008e01bca778d5524ce00742ff922d006604fc12b8141031d007600f800f0056499c00e804f1aaa174434f800329de09e478080ab1a19013e02980cd003a499c0158279003e003c1f88d550ba2400c88e80aa805f00ac147800e8007011c015801f001e000c027805500b61914034802f05324b8c14f806b026603fc87d8861006501ae954805a80671a7c01940699c4205c2017c05b2552042c001875507f2007c015805b005e09e400e80051b921a5c37c80658c164012017c0030056007c0028607005e189c002860700b6003c001801d0c2e4f24b0592a502024aa202dc00300b6017e00e801f001e00143038727019e00ba02dc04f00a300742e8802b04f2007c3aa80051e021a5c05586f91a29013e007805509664672001c00f1aaa000c007802b009e129c1f894e32ab1000e308800f019a007402885d10056013c25386bd000a05a46ef800308fe559a028c00f00f600aa027c611009b08040004047a192001c027800f009a011c015875500a246747a584b9094e0fe434f817700b6462ca0e8145036d0146007804d21f6129c25c80511085016e940927f0f8602dc9ad4051a9fe003a027c70f001d013600f804f009a2d62027c755003a007c34b804d80a6038400740479b72003a015c05523e6003a00ec00f051a0124007c00f24ce03e2007c007003a2e3c00790a5176d0076933801d000e00145d18017158600ac5d48b89214a0132015c6012025007600e8007001e528c8528acc803b001c00790c9000e003c00e90a50dd10076003875524ce36743ad887f109a0bfc007864d019a001401d80471b1a007401585e52ac245bc2f9876e80570fe417f80230bde205410294e104e241241a09309265500761fc802b0039011e17f8047214a1d8a023c87d0f0e011c6348ca10b4a453a023c881103621fc4268713223631c201dcf3b17b500ae6c6802300561d4c02886ad02ee259c2fe865123320472015cd8d004619343a8802b0bfa377c3fe85e912f21c0c384871f03aa4404202821f011d00ae95c86510cde17b482c87511b1a193438f925b005617a46c9906703d641dc5d3402b800a177c08e865901ee1372011c52b00c6424434a401d8c9a179498595610e6e17dc08d848301121d4c9cc852504e6227200ac6ef00090046301800480034cc4000801d01ba528c00a80111736008c3c28c8a8047007400080dd002241645ec40118022008c01d86f1002a0004a51801f0056011c5698b39171a059c43b8742808f008c000801d2946037400f804724ce0202023c03b0022008c378875910ee214ca39888110360054000801d2946526455f8af7017a2b8a01dc001003a008ca51801f0022011c00a8001003a03745cd8c8921ca11345ec401580760054000801d0046528c00f8011008f1bdc03480a1223a2d8a00ac001004619341db8767083a004401d868b1756005201dc001003a19343b3841d01ba2f6200ec017003a00ec023804f15ee008c9a08c8a809f00ec00e804f004600ac06687431102206c43b87ed0002305457b8bdd2076411c20e838d24a5013e011805b0001011e00e88748077325c00ec023003e00ec00e8c8d008e027c37b8010808f0074023878917bd011e00e8001085200ec646802324f603e200ec05f0046007c015801d1672005c6178ab2803b008c032805f2932004400080470056005c564841d24ce03e43a1838d202e21dc9a481a5148624d457184b5009e0072032c05f00762f6400f8b6100563044011800100d62bcc03f8b9b24ce021a02fc0970045011e011809704f2017c13c80230076007c03880470e86019443e40718056007c59c803b16c22d4400884e306b2005c5594065a1aa2d82023c0230d1644745b0403b803e00ac0118047182e00ec59c405fa23a008a02dc27900f9011e011869f01820004387801f002201f413c828f008e1be41d7911d1565011e000802300fa09e45b38f010bfe0eaa01dc0cf002100ce0db80c505de49fa015c007004700048528be08003029c000802300b618840158c8f291e017c05380010056323c011805b0066007c91f803b0856256401382f30ce100ee31080468057016c322805f005600040538c9b00462f84008803b018e43c457d405f8002029c64c40578dca51ea015c0230002016c00f83f716d2016c970805b01da000401183f7191e004409286eb26662bec64c805b0002008c1fb871704b647645f040238162000402d80250c2a02c4000875f00490006000805901ae000402c874310ee01b4058805702ce008c00b898e8047016c000805900da1d0c43b805702ce414c13c862128f6008c564871b15ed008e02f80010d6200cc02d805900da1d0c43b80570056414c13c862128f60e3c011828504fe1ffc429800f14ae2ecc48294d306ae0f8c31e82b5000a340424980de80bf016c310800100b21d0c015947b0d620e3c011887d0f0e33dc38595dd17b900ae02d802b00be1884a3d405f80020164036874310ee015c0b3805b0c8a02c44c790f10dd100ae000805900da1d0c43b805702ce016c32280b100be00ac878898e8057017c0008059071e1ac402d86450066007c310802b004602b202fc00100b201b43a1887700ae059c00b8ac880af007c058802f00b600ec4d6400180b6)))) (q (q (ReplayFast.packedGroup 6 0x1cc2e484ad0c4a01de001801f01123afc00b808e80e749cc048807500ee182c0394077802a03b432292e3005901ce03a807700e61a141fc40779e96256203ac09105e2000a039c50f00ca4acc01280731b6a00147fb8589090645cc954948300ea37c42f980fd025e433c13894ec80e7143c03292b3004a191403480731b5e16242419173255201d46f885f300ed01d6a4192a90d122eec8c0812e80cb4acc012864500ca143c6db807d200a01d4267816302ba3fe43448e9b1de201de07e8077007101f62878db700fa1f72032d003010a36dc27f8064810b400c95980251b82039c30590050d3227cc6e685f31ff101f695985df004a057c74d400589de0012039c4eb000901ae2d5800480d3140c002403d8dea0012000c63f000100d60258192804f30b4002401980d601a4045839d00161ffc938805e801701f400580191c29002e00c91ef0e9e002c168802680170064a60874f0b8a002c00c91ef0ebe003a013c761001d002e00c91ef001e00648f7800b004e429495692a7006a1864002926f013500d600c874f06fe53049a18517006a1dbc22891ac806b17b428b402780321d3c9a191ef206a345c1c0803480334ab40398019030611341c68ce31c925474852844b12ca027a00cc01700e64ab48248099214a4d0c1c48019004e0e4c094808508a200f4a8e4085a55a0e2409b8745298200646af809701660264824800b01aa16e42de938501d60014074917d09c20214953800e80e7593c9a18ce3002e02742dc800b0b7a003c5148073017204f43b0801f255a000405082d713664a9c99e80ee814313643fe848b0241027e0d981072175027600585b90b7a03ac47a93830ed5021645180851456034204dca7309cd01f6998800f2b0e01f204cd2ad2092505c3568388812f4ab47a5963c801749cc206800e8007000c00540218006008201fc003007d025600183ec804b000c012408b8006022a049c0030f1502460018124811f000c08c408980061b9a043c00326950206001880c80ff000c297407d80062f8203dc0031c0d01c6001888480db000c775406b80062d72034c0031819017e0018c7e80b7000c5564059800628c202bc003166901560018b1480a3000c5824049800632ba021c00317a901060018ad0805b000c5ff401d80062af200dc003148d003e001800f186a006c5fe400f8006499c656802d0006007c4d6800715562c4c007801d0c7e3262007c0031626001c555822d003e26b422c80491932330c00782e10216043c40c9223245a0094426804118f90076001800b05023adc64c8803100a215c3e6884d0d721244912820102162152009c00317f9001e0018bfd2526000e021800300262e540038611000e010c001801300ae0162003c0430006004c003805104aa0074451805900da33ea028c0430006004c03480588007015413c800300b64674028405b8d7a000c9e493c72729000e00387930005015602d8053803e44a4000404380e2007402190a517dd013e33280008087528c02a80030086017c25a804f00a5017e02180550006005c0bf812d0236014c02a80030e8621dc3ff804302fe042c1ce90a50135014e3d98935071a0652021c055000601ac021870f00a61a7c0608f9f0ea60b9c94185350001010e852806b00aa000c3d990c9002e499c002864d0ec6174402f866515de509c1d984c30ffa4b643dd859f078e541c021407180d601549f4800280d701ac00080550006007409d8bee80d7014c00f827900aa02540014055806e015400e806b00e22f6202ac055004e1f1202acf4900d6001c326875500aa1ec401d83f90c1a561498987c52ac201be138806e80ab05cc02a864d2626046c49a4071a4ce0154003841d01920002037c50905b10156852805500d7007c0038bd3019a014c13c809480d3007c081405f803e024a02dc031006e000a02cd18d0005015600e8bee80a7284cabf89d0803b005c00e4051803e0252027c1a7000100e63198000803b001c00e402fa82a000200ec01d24ce00e200ed267003e007407c806d0e8621dc42987ff155e414c0008279005e4ae400986b52bf60e72017c01d0d62028a00ec01d24ce03e43a1806d244e414c2488279000204ec000801310621a4c4359224803b499c07c87431102206c43f884d00da0edc3588039005e42940578a2d132e2b6446b8b0108be11843028b4123f60cbc104801c805f432402c806d0121007633e80da801700bc012801f16f60074550810f001630ac11387b5038a065c023caef000100be864802f197101062ff862321860012017c02f19c632ea017c00b24ce04ac5508ca3005e31cc39a85a70082174400b8b0b19f2020c8c18cdc8083188c550802f18e6007c00b8b0b2a2a020c052800119b618fca4289bc805f29ac6518001005e19048c692f7008217fc100938b1eea1decacb83a720161362020d18d000a00bc550800b1856010465d85ab02ae0d6400b8b0a80830fec5f9400b97e63e8c005803387e20102005c02517e631cc00f8b7b087a105c005847706a60dbc5858033214a2a82019d2ab0106200c7c887f1032e0c2c16f843d1b3500be81b8bf2805718442f1401da14a2fca007c9ad19862c4c6628c348007003c933801d0006033434f93cf005d000e001802b003a49f4075800f26120b3c93382cd008e083c9d8802f80be) (ReplayFast.packedGroup 5 0x58ac49a839300690056020828100ad00260068ce700a1001e002801b011100160038005000254aa002c02f000a0b3c01040058036004c998802f07f2018401280072552488c005807f0ba200142f393390972129c7a5800900da00fc008903d1bb200540aa802901223c3408292a4801334fc75780691d6100160028013266200bc1fc801b000e4aa4911800b00fe00942e8801d00ce119c2f6876e800b004c998802f07f2006c00392a92446002c03f80250ba20074033847100c2001400480910d3a4a9415b882f0dba157c2fe82c3057608442cc91f3232a0bdc042805d0129002600d80072552488c00585d1266201fc012801d0012004c01783f900c200549ff806c803b004c00e40059a7e3ac40028ea2805f006c99880072552488c005802e803b084c00e4007a66200c401b919d000d00de018811b0da60082018c13100424284b0e9331233a003a017c5d100fe3432010d1f32662003a00ec5ef005d006e00d860d009a00742f080370076127c025860d0026011c02785f70bea04bc3fc806e803b183403e4013a67a004c9e3801d002643a4007401d8026003c9e494108037000478b4013803e000499e801b003a008408d812d0026003c0188d632821004e010801b025a046c00e80432b0a127c00940438042006c096804300ea2e1415e944d2729010e018801d0006006c0858043144e00d602b88f3008100ae02888f30019008600e801b006200ac01a90fb092a011412a809319e200840204045809e4b6a015c01d0036045c01592370906049c009d4110025007600d90a5003a43ec03c8034803b429400d801d008a00ac024807514c609540498cfa80930e34031800e808b1a3401a401d801600c401d90a500361dd401a86b323fa41c463a401ba4ea002c02292a900624c4ca95801f2b6a006c028806b003a4294020401d803a009402c80812646598a00dc5e909224c4c954952b2b6a00940018045007a007c024800d00d6015c852801b0d6a212cb3140498bd212440018045262600f46734045808e4aa402480310006065c00f8697010e0004a95878f004a1f242ce808a806700cc02a804500060a0401690a500e2023c8c18ebb19e1023e02a805f00b6020c1408071113e042c6698cdb031201f2022c0450117022c02d404580be01540dd8083008a2f4c03f86e08067022c02d804900be015401687e900660092045d0a5005902267ba87b6810b08d4530407780aa3af434b4073a4ce013c00580730ba2155401c407380e61434257849f0a0a17e400085e501fa044c0148271257500e6000803880e74cc40398491001601dc2568bd080fb00042f240738922)) (q (ReplayFast.packedGroup 4 0x66c02340018036001400080ba8013005c004400d8002001a004c00500a64cc40028003003600542cd800b003e0024933801700fe192c00e800d001e124412085e30ade02349848023004d00360088ce70019004602a806b00a10036006806b0d2d002600492672662002c00a801b003a01fa004c01700264cc41fc80050042000c00580150036004401a83f900120954049806b010e3d4a008d331000a002c01080150006006c852801125520024035802c80230084009933107f200a4002800b004a0054001801b0216177c0089267005500460358011010e3e6a014c0052662002c00a8003003643ec7cc8313010e042c035802a8043002c00a9331000a000c00d849121f601fc0bf810b002e01dc03580512666003200ac01f1a2a0084017801300524cc41fc800b002a345400d8031003600d603290fa80630fe450f809319e900be52785550c9658ac998952b001e514c31c87088053008400a8d15003600a487d817f0016175c7d1923b008d00a668a80210aaa013c01c4015a7fe00846c690c91a2a006c00a850f0cb1005600990c926620fe400d80051a2a005c0058025214a000c93385d7143e00547a98d8902b2057c8b68e868043006c68a92670016174200ed331000a005c325952b0216006c3088a4f0ef612447ba8003001e) (q (ReplayFast.packedGroup 3 0x2c00f80170d2e00cc0074001a6620014001801b001200f40008017003e001c2488a2721f6438498585e70bc6017c463810b00320df439d4007802e001400d9331001201d40078063000e192c9c58f752122103a003c01f000a005c00d9331001203c40008003007a001c485800d0d2e017c043805500b6341404180731c3a12f470f400d800a006c998800900ea1c54a99800c800f001400d9331001201d4009864d219211a40034001a662006c00880050012000487080730c963dd49c58075000639cc0078063212201ea008c0010c963dd49c590e1230e001400d9331001201d400983f92192045c0b7900b0bee) (ReplayFast.packedGroup 1 0x16001c325933100021844002801b0012000c01e8013003e005c043803b00f63e8c1fc8cfc800f4cc4000860b000a000c00d8009007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33887 : (runProg 6 (evenMask 217) (s33887,get4 s33887 0) p33887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h69 h84 h106 h107 h116 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s33887 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R (R Z7757 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),Z4883,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1478,(R Z5590 u45 45),Z1478,Z1478⟩,⟨Z2259,Z6920,Z2259,Z2259⟩⟩,⟨⟨Z262,Z3864,Z262,Z262⟩,⟨Z882,(R Z5008 u53 53),Z882,Z882⟩,⟨(R u1 Z1672 1),(R Z5817 u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,(R Z7080 u116 116),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z421 65),(R Z4374 u29 29),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1077,(R Z5294 u53 53),Z1077,Z1077⟩,⟨Z1837,(R u61 (R Z6411 u28 28) 61),Z1837,Z1837⟩,⟨Z2764,Z7273,Z2764,Z2764⟩⟩,⟨⟨Z586,(R Z4747 u53 53),Z586,Z586⟩,⟨Z1228,Z5410,Z1228,Z1228⟩,⟨(R u7 Z1995 7),(R Z6791 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,Z7469,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R Z7810 u116 116),(R u65 Z27 65)⟩,⟨Z758,Z4924,Z758,Z758⟩,⟨(R u126 Z1541 126),Z5635,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u106 Z2281 106),(R Z6957 u116 116),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨(R Z296 u69 69),Z4023,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z908,Z5045,Z908,Z908⟩,⟨Z1741,Z5840,Z1741,Z1741⟩,⟨(R u121 Z2541 121),(R Z7150 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z478,Z4462,Z478,Z478⟩,⟨(R Z1124 u118 118),Z5324,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1893 u45 45),Z6720,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u127 Z2859 127),Z7314,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z628,Z4787,Z628,Z628⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5486 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2036,Z6824,Z2036,Z2036⟩,⟨Z3385,Z7548,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R Z7849 u116 116),(R u65 Z65 65)⟩,⟨Z797,Z4947,Z797,Z797⟩,⟨Z1585,(R Z5682 u45 45),Z1585,Z1585⟩,⟨(R u126 Z2382 126),(R Z6994 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4191,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z997 84),Z5215,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1787 u43 43),Z5866,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7185,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u107 Z523 107),Z4650,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u71 Z1161 71),(R Z5348 u53 53),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1924,(R Z6746 u116 116),Z1924,Z1924⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7360 u28 28) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4818 u29 29) u45 45),Z657,Z657⟩,⟨Z1368,(R Z5526 u29 29),Z1368,Z1368⟩,⟨Z2068,Z6858,Z2068,Z2068⟩,⟨Z3443,Z7636,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z817 1),(R Z4977 u29 29),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5726 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2437 127),(R Z7036 u116 116),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4259 u29 29),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1044 u29 29),Z5251,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1821,(R (R u61 Z6095 61) u116 116),Z1821,Z1821⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7236 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z559,(R Z4695 u53 53),Z559,Z559⟩,⟨(R Z1205 u20 20),(R Z5391 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1963,Z6764,Z1963,Z1963⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R Z7421 u116 116),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z691,(R Z4841 u45 45),Z691,Z691⟩,⟨Z1426,(R (R Z5564 u29 29) u45 45),Z1426,Z1426⟩,⟨(R u106 Z2180 106),(R Z6883 u116 116),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3503,Z7714,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R Z7774 u116 116),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z4887,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1487,(R Z5604 u53 53),Z1487,Z1487⟩,⟨(R Z2267 u43 43),(R Z6930 u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨(R Z887 u20 20),(R Z5030 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5823 u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,(R Z7093 u116 116),Z2489,Z2489⟩⟩,⟨⟨(R Z436 u105 105),(R Z4399 u29 29),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5300,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1848,(R u61 (R Z6495 u28 28) 61),Z1848,Z1848⟩,⟨(R (R Z2770 u118 118) u125 125),Z7277,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z591,(R Z4770 u29 29),Z591,Z591⟩,⟨(R u121 Z1270 121),(R Z5425 u29 29),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2010 71),(R Z6796 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3337,Z7479,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3647,Z7819,(R (R u65 Z34 65) u69 69)⟩,⟨Z771,Z4931,Z771,Z771⟩,⟨(R u126 Z1546 126),Z5640,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2287,(R Z6969 u116 116),Z2287,Z2287⟩⟩,⟨⟨(R u7 Z304 7),Z4038,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z917,(R Z5051 u53 53),Z917,Z917⟩,⟨(R u106 Z1749 106),Z5845,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 Z2548 121),(R Z7156 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4483 u45 45),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1128 u118 118),(R (R Z5332 u29 29) u45 45),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1902,Z6725,Z1902,Z1902⟩,⟨Z2864,(R Z7333 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z635,Z4793,Z635,Z635⟩,⟨Z1326,Z5496,Z1326,Z1326⟩,⟨Z2046,(R Z6837 u116 116),Z2046,Z2046⟩,⟨Z3412,(R Z7593 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z801,Z4953,Z801,Z801⟩,⟨Z1590,Z5687,Z1590,Z1590⟩,⟨(R u126 Z2390 126),Z7002,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z334,Z4211,Z334,Z334⟩,⟨(R u84 Z1004 84),(R (R Z5227 u29 29) u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u107 Z1793 107),(R u61 (R Z5991 u28 28) 61),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2619,Z7197,Z2619,Z2619⟩⟩,⟨⟨(R u107 Z532 107),(R Z4659 u53 53),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u71 Z1169 71),Z5356,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,Z6751,Z1937,Z1937⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7377,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4822 u29 29) u53 53),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1375,(R Z5530 u29 29),Z1375,Z1375⟩,⟨Z2073,Z6863,Z2073,Z2073⟩,⟨Z3454,Z7668,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3828,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u65 Z845 65),Z4986,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,Z5732,Z1640,Z1640⟩,⟨(R u127 Z2441 127),Z7046,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4283 u45 45),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1054,Z5263,Z1054,Z1054⟩,⟨Z1825,(R u61 Z6215 61),Z1825,Z1825⟩,⟨Z2668,(R Z7250 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R Z572 u28 28),(R Z4711 u53 53),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1213 84),(R Z5395 u45 45),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1973 u118 118),Z6773,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u127 Z3257 127),(R Z7432 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z696,Z4846,Z696,Z696⟩,⟨(R u84 Z1431 84),(R Z5569 u29 29),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6896,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨Z3521,(R Z7735 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R Z7785 u116 116),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),Z4892,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1497 u125 125),(R Z5626 u45 45),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 (R u106 Z2272 106) 107),Z6935,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩⟩,⟨⟨Z288,Z3982,Z288,Z288⟩,⟨Z897,Z5036,Z897,Z897⟩,⟨Z1712,(R (R Z5828 u45 45) u53 53),Z1712,Z1712⟩,⟨Z2498,(R Z7116 u116 116),Z2498,Z2498⟩⟩,⟨⟨Z461,(R Z4414 u29 29),Z461,Z461⟩,⟨Z1103,Z5305,Z1103,Z1103⟩,⟨Z1859,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z1859,Z1859⟩,⟨(R Z2848 u53 53),(R Z7288 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z596,Z4777,Z596,Z596⟩,⟨(R u121 Z1277 121),(R Z5439 u53 53),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2018 71),(R Z6808 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,Z7494,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R Z7825 u116 116),(R u1 Z39 1)⟩,⟨Z779,Z4935,Z779,Z779⟩,⟨Z1559,Z5645,Z1559,Z1559⟩,⟨Z2336,Z6973,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z317 7),Z4059,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z941 u20 20),Z5197,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1754,(R Z5853 u53 53),Z1754,Z1754⟩,⟨Z2560,(R Z7165 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u106 Z486 106),Z4547,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u7 Z1139 7),(R (R Z5336 u29 29) u53 53),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1909,Z6734,Z1909,Z1909⟩,⟨(R u127 Z2869 127),Z7338,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z646 u69 69),Z4797,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1338 u122 122),(R Z5509 u29 29),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2050,(R Z6842 u28 28),Z2050,Z2050⟩,⟨Z3424,Z7612,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨Z805,(R Z4966 u29 29),Z805,Z805⟩,⟨(R u127 Z1595 127),(R Z5694 u53 53),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2401,Z7017,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z338 7),Z4227,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1013 84),(R Z5233 u29 29),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u107 Z1799 107),(R u61 Z6031 61),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2634 u49 49) u59 59),Z7204,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨Z546,Z4674,Z546,Z546⟩,⟨(R u71 Z1175 71),(R Z5365 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6756,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7400,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z681,(R Z4830 u45 45),Z681,Z681⟩,⟨(R Z1389 u123 123),(R (R Z5538 u29 29) u53 53),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2077,(R Z6867 u116 116),Z2077,Z2077⟩,⟨Z3470,(R Z7676 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3832,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z853 65),(R Z4994 u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1649,Z5740,Z1649,Z1649⟩,⟨Z2454,Z7056,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z370 71),Z4293,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1064,(R Z5285 u45 45),Z1064,Z1064⟩,⟨Z1829,(R u61 Z6295 61),Z1829,Z1829⟩,⟨Z2674,(R (R Z7255 u28 28) u116 116),Z2674,Z2674⟩⟩,⟨⟨Z576,Z4734,Z576,Z576⟩,⟨(R u84 Z1220 84),Z5400,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1977,Z6781,Z1977,Z1977⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7447 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z702,(R Z4855 u53 53),Z702,Z702⟩,⟨(R u84 Z1437 84),(R Z5574 u29 29),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2224 107),Z6906,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3531,(R Z7743 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7799,(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R Z4898 u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1533 126),(R Z5630 u45 45),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u107 Z2276 107),Z6941,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z292,Z4006,Z292,Z292⟩,⟨(R u84 Z903 84),Z5040,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1731,(R (R Z5833 u45 45) u53 53),Z1731,Z1731⟩,⟨(R Z2505 u128 128),(R Z7132 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z472,Z4447,Z472,Z472⟩,⟨Z1110,(R Z5319 u45 45),Z1110,Z1110⟩,⟨(R Z1868 u116 116),Z6715,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2854,(R Z7297 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R Z620 u29 29),Z4781,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1288,(R Z5481 u45 45),Z1288,Z1288⟩,⟨(R u71 Z2023 71),(R Z6816 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3375,(R Z7523 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,(R Z7832 u116 116),(R u1 Z44 1)⟩,⟨Z790,Z4941,Z790,Z790⟩,⟨Z1581,(R Z5655 u45 45),Z1581,Z1581⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z6980 u116 116),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4099,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z948 84),Z5203,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z1758 106),(R Z5858 u53 53),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7176,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4627 u45 45),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u7 Z1146 7),(R Z5344 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1920 u69 69),(R Z6738 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2888,Z7347,Z2888,Z2888⟩⟩,⟨⟨(R Z651 u69 69),(R Z4809 u53 53),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1358,(R (R Z5517 u29 29) u53 53),Z1358,Z1358⟩,⟨Z2059,Z6849,Z2059,Z2059⟩,⟨Z3430,Z7617,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z809,(R Z4972 u29 29),Z809,Z809⟩,⟨Z1606,Z5700,Z1606,Z1606⟩,⟨(R u127 Z2430 127),Z7023,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4239 u53 53),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5243 u53 53),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1814,(R u61 Z6059 61),Z1814,Z1814⟩,⟨Z2655,Z7220,Z2655,Z2655⟩⟩,⟨⟨Z551,Z4681,Z551,Z551⟩,⟨Z1197,(R Z5369 u53 53),Z1197,Z1197⟩,⟨Z1955,Z6760,Z1955,Z1955⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z7415,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z685,(R Z4834 u53 53),Z685,Z685⟩,⟨(R Z1393 u123 123),(R (R Z5560 u29 29) u45 45),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2082,Z6874,Z2082,Z2082⟩,⟨Z3495,(R Z7691 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z864,(R Z5004 u45 45),Z864,Z864⟩,⟨(R Z1657 u128 128),Z5745,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7070,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4306,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1073 u69 69),(R Z5289 u45 45),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1833,(R u61 Z6331 61),Z1833,Z1833⟩,⟨Z2683,Z7265,Z2683,Z2683⟩⟩,⟨⟨Z582,Z4740,Z582,Z582⟩,⟨Z1224,Z5405,Z1224,Z1224⟩,⟨(R u7 Z1987 7),Z6786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,(R (R Z7451 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R Z4877 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1443,(R Z5579 u29 29),Z1443,Z1443⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u123 123),Z6911,(R (R u107 (R Z2239 u105 105) 107) u123 123),(R (R u107 (R Z2239 u105 105) 107) u123 123)⟩,⟨Z3546,(R (R Z7752 u28 28) u116 116),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R (R Z7761 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),Z4884,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1481,(R Z5594 u53 53),Z1481,Z1481⟩,⟨Z2260,(R Z6922 u28 28),Z2260,Z2260⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z883,Z5009,Z883,Z883⟩,⟨(R u65 Z1689 65),(R (R Z5819 u45 45) u53 53),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z7083,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z424 65),(R Z4379 u29 29),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1079,Z5295,Z1079,Z1079⟩,⟨Z1838,(R (R u61 Z6443 61) u116 116),Z1838,Z1838⟩,⟨(R (R Z2766 u118 118) u125 125),Z7274,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z587,Z4748,Z587,Z587⟩,⟨Z1232,(R Z5412 u53 53),Z1232,Z1232⟩,⟨(R u7 Z1996 7),Z6792,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3327,Z7470,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7813 u116 116),(R u65 Z31 65)⟩,⟨Z761,Z4926,Z761,Z761⟩,⟨(R u126 Z1542 126),Z5636,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u106 Z2283 106),Z6959,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨(R Z297 u69 69),Z4026,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z909,(R Z5047 u53 53),Z909,Z909⟩,⟨(R u106 Z1743 106),Z5841,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 Z2542 121),Z7153,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u106 Z479 106),Z4463,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R Z1125 u118 118),(R Z5327 u29 29),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1898,(R Z6721 u28 28),Z1898,Z1898⟩,⟨(R u127 Z2860 127),Z7320,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z629,Z4788,Z629,Z629⟩,⟨Z1317,Z5488,Z1317,Z1317⟩,⟨Z2041,(R Z6827 u116 116),Z2041,Z2041⟩,⟨Z3386,(R Z7550 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R Z7851 u116 116),(R u65 Z66 65)⟩,⟨Z798,(R Z4948 u53 53),Z798,Z798⟩,⟨(R u127 Z1586 127),(R (R Z5683 u45 45) u53 53),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2384 126),(R Z6995 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4199 u29 29),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z998 84),Z5216,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,(R Z5869 u53 53),Z1788,Z1788⟩,⟨(R (R Z2611 u118 118) u122 122),Z7189,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z525,Z4651,Z525,Z525⟩,⟨(R u71 Z1163 71),Z5349,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1925,Z6748,Z1925,Z1925⟩,⟨(R (R Z2904 u54 54) u64 64),Z7364,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z663,(R Z4819 u29 29),Z663,Z663⟩,⟨Z1370,(R Z5527 u29 29),Z1370,Z1370⟩,⟨Z2070,Z6859,Z2070,Z2070⟩,⟨Z3445,(R Z7641 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3824,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z823 1),Z4979,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1633,(R (R Z5728 u45 45) u53 53),Z1633,Z1633⟩,⟨(R u107 Z2438 107),Z7040,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 Z363 71),Z4263,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5260 u45 45),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1822,(R u61 (R Z6131 u28 28) 61),Z1822,Z1822⟩,⟨(R (R Z2664 u116 116) u123 123),Z7241,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z561,Z4697,Z561,Z561⟩,⟨(R u84 Z1209 84),(R Z5392 u45 45),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1965,Z6767,Z1965,Z1965⟩,⟨(R (R (R Z3120 u122 122) u123 123) u128 128),Z7423,(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R (R Z3120 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z692,Z4842,Z692,Z692⟩,⟨(R u84 Z1428 84),(R Z5566 u29 29),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R Z6891 u28 28),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨Z3505,(R Z7716 u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,Z7777,(R u1 Z14 1)⟩,⟨(R u71 Z733 71),Z4889,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1490,Z5605,Z1490,Z1490⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6932,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩⟩,⟨⟨Z285,Z3895,Z285,Z285⟩,⟨(R u84 Z891 84),(R (R Z5032 u45 45) u53 53),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),(R (R Z5824 u45 45) u53 53),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2491,(R Z7105 u116 116),Z2491,Z2491⟩⟩,⟨⟨Z440,(R Z4403 u29 29),Z440,Z440⟩,⟨(R (R Z1100 u30 30) u54 54),Z5301,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1851,(R (R u61 Z6527 61) u116 116),Z1851,Z1851⟩,⟨Z2825,Z7278,Z2825,Z2825⟩⟩,⟨⟨Z593,Z4771,Z593,Z593⟩,⟨(R u121 Z1271 121),(R (R Z5427 u29 29) u53 53),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2012 71),Z6799,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3351,(R Z7481 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R Z7821 u116 116),(R u1 Z36 1)⟩,⟨Z772,Z4932,Z772,Z772⟩,⟨Z1547,Z5641,Z1547,Z1547⟩,⟨Z2323,Z6970,Z2323,Z2323⟩⟩,⟨⟨(R u7 Z308 7),Z4042,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z928,(R Z5052 u53 53),Z928,Z928⟩,⟨Z1750,(R Z5847 u53 53),Z1750,Z1750⟩,⟨(R u121 Z2550 121),Z7158,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z483,Z4531,Z483,Z483⟩,⟨(R u7 Z1132 7),(R Z5333 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1903,Z6726,Z1903,Z1903⟩,⟨(R u127 Z2865 127),Z7335,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z637,Z4794,Z637,Z637⟩,⟨Z1328,(R Z5499 u53 53),Z1328,Z1328⟩,⟨Z2047,(R Z6839 u28 28),Z2047,Z2047⟩,⟨Z3413,(R Z7596 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z802,(R Z4958 u45 45),Z802,Z802⟩,⟨Z1591,(R Z5689 u53 53),Z1591,Z1591⟩,⟨(R u126 (R u106 Z2391 106) 126),Z7009,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4221 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1007 84),(R Z5228 u29 29),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1794,(R u61 Z6003 61),Z1794,Z1794⟩,⟨Z2620,(R Z7200 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u107 Z535 107),Z4663,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u71 Z1171 71),Z5357,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6752,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7378,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4823 u29 29),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1379,(R (R Z5534 u29 29) u45 45),Z1379,Z1379⟩,⟨Z2074,Z6864,Z2074,Z2074⟩,⟨Z3455,(R Z7671 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3829,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z847 65),(R Z4987 u53 53),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1643,Z5736,Z1643,Z1643⟩,⟨(R u127 Z2443 127),Z7048,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4285,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1056,(R Z5264 u53 53),Z1056,Z1056⟩,⟨Z1826,(R u61 Z6247 61),Z1826,Z1826⟩,⟨Z2669,(R Z7252 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z573,(R Z4715 u53 53),Z573,Z573⟩,⟨(R u84 Z1215 84),Z5397,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1974 u118 118),(R Z6777 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7442 u116 116),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z699,(R Z4851 u45 45),Z699,Z699⟩,⟨Z1432,(R Z5570 u29 29),Z1432,Z1432⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6899 u116 116),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3524,(R (R Z7739 u28 28) u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7792 u116 116),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),(R Z4894 u53 53),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1498 u125 125),(R Z5627 u45 45),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2273 107),(R Z6936 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z289,Z3985,Z289,Z289⟩,⟨Z899,Z5037,Z899,Z899⟩,⟨Z1715,(R Z5829 u45 45),Z1715,Z1715⟩,⟨(R Z2501 u128 128),(R Z7126 u116 116),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4415 u29 29),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1104,(R Z5308 u53 53),Z1104,Z1104⟩,⟨(R Z1865 u116 116),(R (R u61 Z6647 61) u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7290 u116 116),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z597,Z4778,Z597,Z597⟩,⟨(R u121 Z1279 121),(R Z5446 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2019 71),Z6811,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,(R Z7502 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,Z7827,(R u1 Z40 1)⟩,⟨Z780,Z4937,Z780,Z780⟩,⟨(R Z1574 u29 29),(R Z5647 u53 53),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2342 u105 105) u125 125),Z6975,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4067 u29 29),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z944 84),(R Z5200 u45 45),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u106 Z1755 106),Z5854,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2576,(R Z7168 u116 116),Z2576,Z2576⟩⟩,⟨⟨Z487,(R Z4621 u45 45),Z487,Z487⟩,⟨(R u7 Z1141 7),(R Z5337 u29 29),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1911,Z6735,Z1911,Z1911⟩,⟨Z2874,Z7339,Z2874,Z2874⟩⟩,⟨⟨(R Z647 u69 69),Z4800,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1339 u122 122),(R (R Z5513 u29 29) u45 45),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2052,(R Z6843 u28 28),Z2052,Z2052⟩,⟨Z3425,Z7613,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z806,(R Z4967 u29 29),Z806,Z806⟩,⟨(R u127 Z1597 127),Z5695,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),Z7018,(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4231,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1017 84),(R Z5239 u45 45),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1802 107),(R u61 Z6043 61),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z7205 u28 28),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩⟩,⟨⟨Z547,Z4675,Z547,Z547⟩,⟨Z1182,Z5366,Z1182,Z1182⟩,⟨(R (R Z1950 u46 46) u54 54),Z6757,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123) u125 125),(R Z7401 u28 28),(R (R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123) u125 125),(R (R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z682,Z4831,Z682,Z682⟩,⟨(R Z1390 u123 123),(R Z5539 u29 29),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2078,Z6868,Z2078,Z2078⟩,⟨Z3471,Z7679,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3854,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z854 65),Z4995,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1654 u128 128),Z5741,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2463,(R Z7058 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z386,Z4294,Z386,Z386⟩,⟨Z1067,(R Z5286 u45 45),Z1067,Z1067⟩,⟨Z1830,(R u61 Z6307 61),Z1830,Z1830⟩,⟨Z2677,Z7258,Z2677,Z2677⟩⟩,⟨⟨Z577,Z4735,Z577,Z577⟩,⟨(R u84 Z1221 84),Z5401,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1981 7),Z6782,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7448 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z703,Z4856,Z703,Z703⟩,⟨(R u84 Z1438 84),(R Z5575 u29 29),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2233 107),(R Z6907 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3533,(R (R Z7746 u28 28) u116 116),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7801 u116 116),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),(R Z4899 u53 53),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1535 126),Z5632,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2277 107),Z6951,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z293,(R Z4019 u45 45),Z293,Z293⟩,⟨(R u84 Z904 84),Z5042,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1734 u42 42),(R Z5835 u45 45),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2506 u128 128),(R (R Z7135 u28 28) u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u106 Z473 106),Z4450,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1114,Z5320,Z1114,Z1114⟩,⟨(R Z1869 u116 116),Z6716,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2855,Z7300,Z2855,Z2855⟩⟩,⟨⟨(R Z621 u45 45),Z4782,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5482 u45 45),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2030,Z6818,Z2030,Z2030⟩,⟨Z3380,(R Z7527 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R Z7838 u116 116),(R u65 Z62 65)⟩,⟨Z791,(R Z4944 u45 45),Z791,Z791⟩,⟨Z1582,Z5661,Z1582,Z1582⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z6982 u28 28),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4103,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z950 84),Z5205,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1761,Z5860,Z1761,Z1761⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7178 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4631 u45 45),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u7 Z1148 7),Z5345,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1921 u69 69),Z6741,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2897,(R Z7355 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z652,(R Z4813 u29 29),Z652,Z652⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5521 u29 29),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2061,(R Z6854 u116 116),Z2061,Z2061⟩,⟨Z3434,(R Z7625 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3783,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z810,(R Z4973 u29 29),Z810,Z810⟩,⟨Z1614,(R Z5703 u53 53),Z1614,Z1614⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7025 u116 116),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4243,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5244,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1818,(R u61 (R Z6063 u28 28) 61),Z1818,Z1818⟩,⟨Z2658,Z7227,Z2658,Z2658⟩⟩,⟨⟨Z553,Z4683,Z553,Z553⟩,⟨Z1198,Z5370,Z1198,Z1198⟩,⟨Z1957,Z6761,Z1957,Z1957⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7417,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z686,Z4835,Z686,Z686⟩,⟨Z1421,(R (R Z5561 u29 29) u45 45),Z1421,Z1421⟩,⟨(R u106 Z2173 106),(R Z6876 u116 116),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3498,(R (R Z7695 u28 28) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z869,Z5005,Z869,Z869⟩,⟨(R Z1658 u128 128),(R Z5747 u53 53),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7071,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4354 u53 53),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1074 u69 69),(R Z5290 u45 45),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1834,(R (R u61 Z6343 61) u116 116),Z1834,Z1834⟩,⟨Z2757,Z7266,Z2757,Z2757⟩⟩,⟨⟨Z583,(R Z4743 u45 45),Z583,Z583⟩,⟨(R u84 Z1225 84),Z5406,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1990 7),Z6787,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,(R Z7459 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4879 u45 45) u53 53),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1474,(R (R Z5581 u29 29) u53 53),Z1474,Z1474⟩,⟨(R (R u107 Z2240 107) u123 123),Z6912,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3547,(R Z7753 u28 28),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,(R (R Z7764 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),(R Z4885 u53 53),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1484,(R Z5600 u45 45),Z1484,Z1484⟩,⟨Z2261,Z6925,Z2261,Z2261⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z884,Z5010,Z884,Z884⟩,⟨(R u65 Z1692 65),(R Z5820 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z7084,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4389 u29 29) u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1082,Z5296,Z1082,Z1082⟩,⟨Z1845,(R u61 (R Z6455 u28 28) 61),Z1845,Z1845⟩,⟨(R (R Z2767 u118 118) u125 125),Z7275,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z588,Z4749,Z588,Z588⟩,⟨(R u121 Z1265 121),(R Z5413 u53 53),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1997 7),Z6794,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3333,(R Z7472 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7815 u116 116),(R u65 Z32 65)⟩,⟨Z768,(R Z4929 u45 45),Z768,Z768⟩,⟨(R u126 Z1544 126),Z5638,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2285,Z6964,Z2285,Z2285⟩⟩,⟨⟨(R Z298 u69 69),Z4027,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z910,Z5048,Z910,Z910⟩,⟨Z1744,(R Z5843 u53 53),Z1744,Z1744⟩,⟨(R u121 Z2544 121),Z7154,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z480,(R Z4481 u45 45),Z480,Z480⟩,⟨(R Z1126 u118 118),(R Z5328 u29 29),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1899,Z6723,Z1899,Z1899⟩,⟨(R u127 Z2862 127),Z7325,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z631,(R Z4791 u45 45),Z631,Z631⟩,⟨Z1322,(R Z5490 u53 53),Z1322,Z1322⟩,⟨Z2042,(R Z6829 u28 28),Z2042,Z2042⟩,⟨Z3388,(R Z7559 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3750,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z799,Z4949,Z799,Z799⟩,⟨(R u127 Z1588 127),(R Z5684 u45 45),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6996 u28 28),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4203,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z999 84),(R Z5218 u53 53),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1791 u43 43),(R u61 Z5959 61),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7191,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u107 Z526 107),Z4654,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u71 Z1165 71),Z5352,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1928,Z6749,Z1928,Z1928⟩,⟨Z2914,Z7367,Z2914,Z2914⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4820 u29 29),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1372,(R (R Z5528 u29 29) u53 53),Z1372,Z1372⟩,⟨Z2071,(R Z6861 u116 116),Z2071,Z2071⟩,⟨Z3446,(R (R Z7650 u28 28) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z163,Z3825,Z163,Z163⟩,⟨(R u65 Z840 65),(R Z4983 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1635,(R Z5729 u45 45),Z1635,Z1635⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7042,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4267,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1051,Z5261,Z1051,Z1051⟩,⟨Z1823,(R u61 Z6143 61),Z1823,Z1823⟩,⟨(R Z2665 u123 123),(R Z7246 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z564,Z4699,Z564,Z564⟩,⟨Z1210,(R (R Z5393 u45 45) u53 53),Z1210,Z1210⟩,⟨Z1968,(R Z6769 u28 28),Z1968,Z1968⟩,⟨(R u126 Z3209 126),Z7428,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z693,Z4843,Z693,Z693⟩,⟨(R u84 Z1429 84),(R Z5567 u29 29),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),Z6893,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨Z3517,(R Z7721 u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z7778,(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R Z4890 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1495 u125 125),Z5606,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 (R u106 Z2270 106) 107),Z6933,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩⟩,⟨⟨Z286,Z3947,Z286,Z286⟩,⟨(R u84 Z892 84),(R Z5033 u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),(R Z5825 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2493,Z7107,Z2493,Z2493⟩⟩,⟨⟨Z446,(R (R Z4407 u29 29) u53 53),Z446,Z446⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5303 u53 53),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1855,(R u61 (R Z6551 u28 28) 61),Z1855,Z1855⟩,⟨Z2831,Z7283,Z2831,Z2831⟩⟩,⟨⟨Z594,Z4773,Z594,Z594⟩,⟨(R u121 Z1274 121),(R Z5435 u45 45),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2013 71),Z6802,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3352,(R Z7484 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7823,(R u1 Z37 1)⟩,⟨Z774,(R Z4933 u53 53),Z774,Z774⟩,⟨Z1553,(R Z5643 u53 53),Z1553,Z1553⟩,⟨Z2325,Z6971,Z2325,Z2325⟩⟩,⟨⟨(R u7 Z309 7),Z4043,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z938 u20 20),Z5054,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 Z1752 106),(R Z5848 u53 53),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 Z2551 121),(R Z7161 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u106 Z484 106),Z4535,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u7 Z1135 7),(R Z5334 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1905,(R Z6729 u116 116),Z1905,Z1905⟩,⟨(R u127 Z2866 127),Z7336,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z641,(R Z4795 u53 53),Z641,Z641⟩,⟨(R Z1336 u122 122),(R Z5503 u53 53),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2048,(R Z6840 u28 28),Z2048,Z2048⟩,⟨Z3415,Z7607,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z803,Z4961,Z803,Z803⟩,⟨(R u127 Z1592 127),Z5691,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z7014 u116 116),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4223 u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1008 84),(R Z5229 u29 29),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z1796 107),(R u61 Z6011 61),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2623,Z7201,Z2623,Z2623⟩⟩,⟨⟨(R u107 Z538 107),Z4666,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u71 Z1172 71),(R Z5359 u53 53),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1947 u54 54),Z6753,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7381 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z679,(R Z4824 u29 29),Z679,Z679⟩,⟨Z1381,(R Z5535 u29 29),Z1381,Z1381⟩,⟨Z2075,Z6865,Z2075,Z2075⟩,⟨Z3456,Z7672,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3830,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u65 Z849 65),Z4988,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1644,Z5738,Z1644,Z1644⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7051 u116 116),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4287,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1058,Z5265,Z1058,Z1058⟩,⟨Z1827,(R u61 Z6267 61),Z1827,Z1827⟩,⟨Z2671,(R Z7253 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z574,Z4722,Z574,Z574⟩,⟨Z1217,Z5398,Z1217,Z1217⟩,⟨(R Z1975 u118 118),Z6779,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7445 u28 28),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z700,Z4852,Z700,Z700⟩,⟨(R u84 Z1434 84),(R Z5572 u29 29),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u107 Z2220 107),Z6903,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3528,(R Z7741 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7797,(R u65 Z19 65)⟩,⟨(R u71 Z745 71),Z4895,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1499 u125 125),(R (R Z5628 u45 45) u53 53),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2274 107),Z6939,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z290,(R Z3994 u29 29),Z290,Z290⟩,⟨(R u84 Z901 84),(R Z5038 u53 53),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1718,(R Z5830 u45 45),Z1718,Z1718⟩,⟨(R Z2503 u128 128),(R Z7129 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z469,(R Z4439 u45 45),Z469,Z469⟩,⟨Z1105,Z5310,Z1105,Z1105⟩,⟨Z1866,(R (R u61 Z6683 61) u116 116),Z1866,Z1866⟩,⟨Z2852,Z7295,Z2852,Z2852⟩⟩,⟨⟨Z598,Z4779,Z598,Z598⟩,⟨(R u121 Z1280 121),(R Z5450 u53 53),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2021 71),Z6813,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3372,(R Z7510 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R Z7828 u116 116),(R u1 Z41 1)⟩,⟨Z787,(R Z4938 u29 29),Z787,Z787⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5648 u53 53),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2344 u105 105) u125 125),Z6976,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4094,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z945 84),Z5201,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 Z1756 106),Z5855,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z7170 u116 116),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z493,(R Z4622 u45 45),Z493,Z493⟩,⟨(R u7 Z1143 7),(R Z5338 u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1914,Z6736,Z1914,Z1914⟩,⟨Z2878,Z7340,Z2878,Z2878⟩⟩,⟨⟨(R Z649 u69 69),Z4806,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1340 u122 122),(R Z5514 u29 29),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2053,(R Z6844 u28 28),Z2053,Z2053⟩,⟨Z3427,Z7614,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z807,(R Z4968 u29 29),Z807,Z807⟩,⟨(R u127 Z1598 127),Z5696,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u107 Z2428 107),(R Z7020 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 Z340 7),Z4235,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5240,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u107 Z1805 107),(R u61 Z6047 61),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2637 u49 49) u59 59),Z7208,(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩⟩,⟨⟨Z548,(R Z4677 u53 53),Z548,Z548⟩,⟨Z1186,Z5367,Z1186,Z1186⟩,⟨Z1951,Z6758,Z1951,Z1951⟩,⟨Z3071,Z7406,Z3071,Z3071⟩⟩,⟨⟨Z683,Z4832,Z683,Z683⟩,⟨(R Z1391 u123 123),(R Z5540 u29 29),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2080,Z6869,Z2080,Z2080⟩,⟨Z3472,(R Z7689 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z189,Z3858,Z189,Z189⟩,⟨(R u65 Z856 65),Z4996,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1655 u128 128),(R Z5743 u53 53),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2472,Z7068,Z2472,Z2472⟩⟩,⟨⟨Z387,Z4295,Z387,Z387⟩,⟨(R Z1070 u69 69),(R Z5287 u45 45),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1831,(R u61 (R Z6311 u28 28) 61),Z1831,Z1831⟩,⟨Z2678,Z7262,Z2678,Z2678⟩⟩,⟨⟨Z578,Z4738,Z578,Z578⟩,⟨Z1222,Z5403,Z1222,Z1222⟩,⟨(R u7 Z1984 7),(R Z6783 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3317,(R Z7449 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z704,Z4857,Z704,Z704⟩,⟨Z1439,(R (R Z5577 u29 29) u53 53),Z1439,Z1439⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u123 123),Z6909,(R (R u107 (R Z2236 u105 105) 107) u123 123),(R (R u107 (R Z2236 u105 105) 107) u123 123)⟩,⟨Z3534,(R Z7749 u28 28),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7802,(R u65 Z25 65)⟩,⟨(R u71 Z751 71),Z4901,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1536 126),Z5633,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2278 107),Z6954,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R Z294 u69 69),Z4021,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z905 84),(R Z5043 u53 53),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1735,Z5838,Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z7146,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4451,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1116,Z5321,Z1116,Z1116⟩,⟨(R Z1870 u116 116),Z6717,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u127 Z2856 127),Z7301,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4785 u29 29),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5484 u45 45) u53 53),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2033,Z6822,Z2033,Z2033⟩,⟨Z3382,(R (R Z7529 u28 28) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R Z7844 u116 116),(R u65 Z63 65)⟩,⟨Z794,Z4945,Z794,Z794⟩,⟨(R u127 Z1583 127),(R Z5680 u45 45),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2377 126),(R Z6990 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4114,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z952 84),Z5206,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1765,(R Z5863 u53 53),Z1765,Z1765⟩,⟨Z2596,Z7179,Z2596,Z2596⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4635 u45 45) u53 53),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u7 Z1149 7),Z5346,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1922 u69 69),Z6742,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7356 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z653,(R Z4814 u29 29),Z653,Z653⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5524 u29 29) u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2062,Z6856,Z2062,Z2062⟩,⟨Z3437,(R Z7628 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3784,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z811,(R (R Z4975 u29 29) u53 53),Z811,Z811⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5705,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R Z7029 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u7 Z344 7),Z4246,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5247,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1819,(R u61 Z6083 61),Z1819,Z1819⟩,⟨(R (R Z2660 u116 116) u123 123),Z7231,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z555,Z4686,Z555,Z555⟩,⟨Z1202,Z5371,Z1202,Z1202⟩,⟨Z1959,(R Z6762 u116 116),Z1959,Z1959⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7418,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z687,Z4836,Z687,Z687⟩,⟨(R u84 Z1422 84),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u106 Z2175 106),(R Z6879 u116 116),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3500,Z7698,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z871,Z5006,Z871,Z871⟩,⟨(R u1 Z1663 1),(R Z5748 u53 53),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2479 u64 64),(R Z7072 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4359,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1075 u69 69),Z5292,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1835,(R u61 (R Z6363 u28 28) 61),Z1835,Z1835⟩,⟨Z2758,Z7267,Z2758,Z2758⟩⟩,⟨⟨Z584,Z4745,Z584,Z584⟩,⟨(R u84 Z1226 84),(R Z5408 u53 53),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1992 7),Z6788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,Z7461,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),(R Z4880 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1475,(R (R Z5582 u29 29) u53 53),Z1475,Z1475⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u123 123),(R Z6915 u116 116),(R (R u107 (R Z2241 u105 105) 107) u123 123),(R (R u107 (R Z2241 u105 105) 107) u123 123)⟩,⟨Z3550,(R Z7754 u28 28),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R (R Z7768 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),Z4886,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1485,Z5602,Z1485,Z1485⟩,⟨Z2262,Z6926,Z2262,Z2262⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨(R Z885 u20 20),(R Z5029 u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5821 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,(R Z7085 u28 28),Z2487,Z2487⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4391 u29 29) u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1088,Z5298,Z1088,Z1088⟩,⟨Z1846,(R (R u61 Z6487 61) u116 116),Z1846,Z1846⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7276 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z590,Z4768,Z590,Z590⟩,⟨(R u121 Z1268 121),Z5415,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2007 71),Z6795,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3335,(R Z7477 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R Z7817 u116 116),(R u65 Z33 65)⟩,⟨Z770,Z4930,Z770,Z770⟩,⟨(R u126 Z1545 126),(R Z5639 u53 53),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2286,Z6965,Z2286,Z2286⟩⟩,⟨⟨(R u7 Z302 7),Z4030,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z915,Z5049,Z915,Z915⟩,⟨(R u106 Z1746 106),Z5844,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2547 121),Z7155,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4482 u45 45),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1127 u118 118),(R Z5329 u29 29),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1900,Z6724,Z1900,Z1900⟩,⟨Z2863,Z7332,Z2863,Z2863⟩⟩,⟨⟨Z632,Z4792,Z632,Z632⟩,⟨Z1325,(R Z5495 u53 53),Z1325,Z1325⟩,⟨Z2044,Z6832,Z2044,Z2044⟩,⟨Z3390,Z7571,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z800,Z4950,Z800,Z800⟩,⟨(R u127 Z1589 127),(R Z5685 u45 45),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2388 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4210,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1001 84),(R Z5224 u29 29),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1792,(R u61 Z5963 61),Z1792,Z1792⟩,⟨Z2613,(R Z7192 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u107 Z529 107),Z4655,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u71 Z1167 71),(R Z5355 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1931,Z6750,Z1931,Z1931⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7370,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4821 u29 29),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1373,(R Z5529 u29 29),Z1373,Z1373⟩,⟨Z2072,Z6862,Z2072,Z2072⟩,⟨Z3452,Z7667,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3827,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z843 65),Z4985,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1638,(R Z5730 u45 45),Z1638,Z1638⟩,⟨(R u107 Z2440 107),(R Z7043 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 Z365 71),Z4271,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1053,Z5262,Z1053,Z1053⟩,⟨Z1824,(R u61 (R Z6195 u28 28) 61),Z1824,Z1824⟩,⟨Z2667,(R Z7249 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R Z571 u28 28),Z4702,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1212,(R Z5394 u45 45),Z1212,Z1212⟩,⟨(R Z1971 u118 118),Z6772,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z7429,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z695,(R Z4845 u53 53),Z695,Z695⟩,⟨Z1430,(R (R Z5568 u29 29) u53 53),Z1430,Z1430⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6895,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨Z3519,(R Z7725 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R Z7780 u116 116),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),Z4891,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1496 u125 125),(R Z5625 u45 45),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 (R u106 Z2271 106) 107),Z6934,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩⟩,⟨⟨Z287,Z3974,Z287,Z287⟩,⟨(R u84 Z894 84),(R Z5034 u45 45),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1706 u105 105),(R Z5826 u45 45),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2495,Z7113,Z2495,Z2495⟩⟩,⟨⟨Z452,(R Z4411 u29 29),Z452,Z452⟩,⟨(R (R Z1102 u30 30) u54 54),Z5304,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1857,(R u61 (R Z6555 u28 28) 61),Z1857,Z1857⟩,⟨Z2832,(R Z7285 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z595,(R Z4776 u45 45),Z595,Z595⟩,⟨(R u121 Z1276 121),Z5437,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2016 71),(R Z6804 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,Z7485,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,Z7824,(R u1 Z38 1)⟩,⟨Z777,Z4934,Z777,Z777⟩,⟨Z1558,Z5644,Z1558,Z1558⟩,⟨Z2330,(R Z6972 u28 28),Z2330,Z2330⟩⟩,⟨⟨(R u7 Z310 7),Z4055,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z940 u20 20),(R Z5194 u29 29),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z1753 106),Z5850,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2556,Z7163,Z2556,Z2556⟩⟩,⟨⟨(R u106 Z485 106),(R Z4539 u53 53),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u7 Z1137 7),(R Z5335 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1908,Z6733,Z1908,Z1908⟩,⟨(R u127 Z2868 127),Z7337,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z644,Z4796,Z644,Z644⟩,⟨(R Z1337 u122 122),(R Z5504 u53 53),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2049,(R Z6841 u28 28),Z2049,Z2049⟩,⟨Z3422,(R Z7610 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,⟨Z804,(R Z4962 u53 53),Z804,Z804⟩,⟨(R u127 Z1594 127),Z5693,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2394 126),Z7016,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4226,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1010 84),(R (R Z5231 u29 29) u53 53),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1797,(R (R u61 Z6023 61) u116 116),Z1797,Z1797⟩,⟨Z2632,Z7203,Z2632,Z2632⟩⟩,⟨⟨Z540,Z4667,Z540,Z540⟩,⟨(R u71 Z1174 71),Z5360,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6754 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7399,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z680,Z4827,Z680,Z680⟩,⟨Z1384,(R Z5536 u29 29),Z1384,Z1384⟩,⟨Z2076,Z6866,Z2076,Z2076⟩,⟨Z3469,Z7673,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3831,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z851 65),Z4989,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1646,(R Z5739 u53 53),Z1646,Z1646⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7052,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4291,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1062,Z5266,Z1062,Z1062⟩,⟨Z1828,(R u61 Z6271 61),Z1828,Z1828⟩,⟨Z2672,(R Z7254 u28 28),Z2672,Z2672⟩⟩,⟨⟨Z575,Z4723,Z575,Z575⟩,⟨(R u84 Z1219 84),(R Z5399 u53 53),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1976 u118 118),Z6780,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7446 u28 28),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z701,Z4853,Z701,Z701⟩,⟨(R u84 Z1435 84),(R (R Z5573 u29 29) u53 53),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2222 107),Z6905,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3530,(R Z7742 u28 28),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7798,(R u65 Z21 65)⟩,⟨(R u71 Z746 71),Z4896,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1530 126),(R Z5629 u45 45),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2275 107),Z6940,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z291,(R Z3995 u29 29),Z291,Z291⟩,⟨(R u84 Z902 84),Z5039,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1724,(R (R Z5832 u45 45) u53 53),Z1724,Z1724⟩,⟨(R Z2504 u128 128),(R Z7130 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u106 Z470 106),Z4443,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1108,Z5314,Z1108,Z1108⟩,⟨(R Z1867 u116 116),Z6714,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u127 Z2853 127),Z7296,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z599,(R Z4780 u53 53),Z599,Z599⟩,⟨Z1282,(R Z5460 u53 53),Z1282,Z1282⟩,⟨(R u71 Z2022 71),Z6814,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3373,(R Z7520 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R Z7830 u116 116),(R u1 Z42 1)⟩,⟨Z788,Z4939,Z788,Z788⟩,⟨Z1580,Z5650,Z1580,Z1580⟩,⟨(R Z2345 u125 125),Z6977,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4095,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z947 84),Z5202,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1757,(R Z5857 u53 53),Z1757,Z1757⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R Z7172 u116 116),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z514,(R Z4625 u45 45),Z514,Z514⟩,⟨(R u7 Z1145 7),Z5341,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1919 u69 69),Z6737,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2885,(R Z7341 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R Z650 u69 69),Z4808,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1341,(R Z5515 u29 29),Z1341,Z1341⟩,⟨Z2058,(R (R Z6846 u28 28) u116 116),Z2058,Z2058⟩,⟨Z3428,(R Z7616 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z808,(R (R Z4971 u29 29) u45 45),Z808,Z808⟩,⟨Z1600,Z5699,Z1600,Z1600⟩,⟨Z2429,Z7021,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z341 7),(R Z4237 u53 53),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5241,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u107 Z1808 107),(R u61 Z6055 61),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2651,(R Z7213 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z550,(R Z4679 u53 53),Z550,Z550⟩,⟨Z1191,Z5368,Z1191,Z1191⟩,⟨Z1954,Z6759,Z1954,Z1954⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z7409 u116 116),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z684,Z4833,Z684,Z684⟩,⟨(R Z1392 u123 123),(R (R Z5559 u29 29) u45 45),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2081,Z6870,Z2081,Z2081⟩,⟨Z3489,(R Z7690 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z859,(R Z4998 u53 53),Z859,Z859⟩,⟨(R Z1656 u128 128),Z5744,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7069,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4303,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1072 u69 69),(R (R Z5288 u45 45) u53 53),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1832,(R u61 Z6323 61),Z1832,Z1832⟩,⟨Z2680,(R Z7263 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z579,Z4739,Z579,Z579⟩,⟨Z1223,(R Z5404 u53 53),Z1223,Z1223⟩,⟨(R u7 Z1986 7),Z6785,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,(R Z7450 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R Z4876 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1440 84),(R Z5578 u29 29),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u123 123),Z6910,(R (R u107 (R Z2238 u105 105) 107) u123 123),(R (R u107 (R Z2238 u105 105) 107) u123 123)⟩,⟨Z3545,(R Z7750 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7808,(R u65 Z26 65)⟩,⟨Z754,Z4921,Z754,Z754⟩,⟨(R u126 Z1539 126),(R Z5634 u53 53),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u106 Z2279 106),Z6955,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨(R Z295 u69 69),Z4022,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z906 84),Z5044,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1740 106),(R Z5839 u53 53),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2538 121),Z7147,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z477,(R Z4455 u53 53),Z477,Z477⟩,⟨Z1119,Z5322,Z1119,Z1119⟩,⟨Z1871,Z6719,Z1871,Z1871⟩,⟨Z2857,Z7313,Z2857,Z2857⟩⟩,⟨⟨Z626,Z4786,Z626,Z626⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5485 u45 45),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2035,Z6823,Z2035,Z2035⟩,⟨Z3384,Z7547,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R Z7848 u116 116),(R u65 Z64 65)⟩,⟨Z796,Z4946,Z796,Z796⟩,⟨Z1584,(R Z5681 u45 45),Z1584,Z1584⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6993 u28 28),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4115,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z969,(R Z5214 u45 45),Z969,Z969⟩,⟨Z1771,(R Z5864 u53 53),Z1771,Z1771⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7181,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z520,(R Z4643 u45 45),Z520,Z520⟩,⟨(R u71 Z1158 71),Z5347,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1923 u69 69),Z6743,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7357 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z654,(R Z4815 u29 29),Z654,Z654⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5525 u29 29),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2064,Z6857,Z2064,Z2064⟩,⟨Z3441,(R Z7633 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z814 1),(R Z4976 u29 29),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5725 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2435 127),(R Z7032 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4247,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1023,(R Z5250 u45 45),Z1023,Z1023⟩,⟨Z1820,(R u61 Z6087 61),Z1820,Z1820⟩,⟨(R (R Z2661 u116 116) u123 123),Z7232,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z557,(R Z4694 u53 53),Z557,Z557⟩,⟨(R Z1203 u20 20),(R Z5390 u45 45),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1961,Z6763,Z1961,Z1961⟩,⟨(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),Z7419,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z689,Z4838,Z689,Z689⟩,⟨(R u84 Z1425 84),(R (R Z5563 u29 29) u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u106 Z2177 106),(R Z6881 u116 116),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3501,Z7713,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z873,Z5007,Z873,Z873⟩,⟨(R u1 Z1666 1),Z5750,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7077,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u29 29),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1076,Z5293,Z1076,Z1076⟩,⟨Z1836,(R (R u61 Z6395 61) u116 116),Z1836,Z1836⟩,⟨Z2761,(R Z7270 u116 116),Z2761,Z2761⟩⟩,⟨⟨Z585,Z4746,Z585,Z585⟩,⟨(R u84 Z1227 84),Z5409,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1993 7),Z6789,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3325,(R Z7466 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),(R Z4881 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1476,(R Z5584 u29 29),Z1476,Z1476⟩,⟨Z2242,Z6919,Z2242,Z2242⟩,⟨Z3564,(R Z7755 u28 28),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33887 ok33887)
