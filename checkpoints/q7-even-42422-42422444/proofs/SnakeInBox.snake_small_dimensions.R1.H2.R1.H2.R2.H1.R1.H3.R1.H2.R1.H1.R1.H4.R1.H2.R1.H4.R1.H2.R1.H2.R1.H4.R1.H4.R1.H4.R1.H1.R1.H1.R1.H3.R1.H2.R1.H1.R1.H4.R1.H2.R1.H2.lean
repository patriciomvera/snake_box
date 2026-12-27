import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s36356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 1053942375476805656) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 918839884616663104) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14967070927) (lf 6494019600652427411464) (lf 14967070927) (lf 14967070927))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 774704904525938716) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399305) (lf 1053954470105088076) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164155175485482) (lf 828753600833699860) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10403111059) (lf 864790088797028363) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 9150503889449974857772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 1117015860944175200) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 8781442906086034505770) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618172539877081226) (lf 116554944118795) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629402) (lf 837769593765707830) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120885321) (lf 134702523793446) (lf 8120885321) (lf 8120885321)) (lf 3293453))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 963880277192015896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042086981) (lf 1116998268758032448) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363))) (node (node (lf 7526974222789667537028) (lf 123154631229464) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 900805694092541980) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206375243971) (lf 9150566961834990714964) (lf 129206375243971) (lf 129206375243971)) (node (lf 925741) (lf 828759098526138390) (lf 925741) (lf 925741))) (node (node (lf 117110136283283) (lf 963870381587218443) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 1035922479141126188) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322191048) (lf 134702523547656) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2039929)) (node (node (lf 14832345237) (lf 123152013983755) (lf 14832345237) (lf 14832345237)) (node (lf 12685107373) (lf 8486466144289054965814) (lf 12685107373) (lf 12685107373)) (node (lf 12691900407449651839000) (lf 1103509463866605616) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3277079))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 1008922871206674456) (lf 11879637129) (lf 11879637129)) (node (lf 954873085387358340) (lf 9150548940839411433544) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 8781325796003048243212) (lf 16040927463) (lf 16040927463))) (node (node (lf 1302667) (lf 954848892238331932) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 981870487385358364) (lf 7449485359) (lf 7449485359)) (node (lf 5436448781) (lf 8634058128869695373398) (lf 5436448781) (lf 5436448781)) (node (lf 16040943791) (lf 7453250302382673575962) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279848181766) (lf 981886979388424203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578646) (lf 7822320306140008218676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698602707) (lf 1103489670241091596) (lf 14698602707) (lf 14698602707)) (lf 17248936127)) (node (node (lf 12819095707) (lf 136347495825415) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405495) (lf 1116992771199991862) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253801626) (lf 1103512764549021776) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162407))) (node (node (node (lf 79791760533807327459983364) (lf 3162479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044931881714614408) (lf 1117012562409111576) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 126458200178882) (lf 8265096220299510841420) (lf 126458200178882) (lf 126458200178882)) (node (lf 66527500755017) (lf 7453250294686092181516) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456909) (lf 954857684640038923) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 9150404810258172526636) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 8486511200076538052698) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 6494019617145101828134) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 50031738740763) (lf 105560632983563) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 981883681524891700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653250196) (lf 134702523662358) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17248821441)) (node (node (lf 123158188507280) (lf 1008900880973791256) (lf 123158188507280) (lf 123158188507280)) (node (lf 1581121) (lf 9150548933142830039098) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756520526) (lf 828744803935240200) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3326257)))) (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 10773348923200854310916) (lf 963872580610506776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713411) (lf 954868681635692608) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 7231916385199915925512) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 81000834017446539126980612) (lf 85771235328024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 810733701544968220) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128106595131529) (lf 9150621000632472748108) (lf 128106595131529) (lf 128106595131529)) (node (lf 129207851638955) (lf 6272586621870053474326) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161240211) (lf 954862086377865268) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 954857686519414828) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 1117021358502264932) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 909834889216999492) (lf 7986798647) (lf 7986798647))) (node (node (lf 156132597514252) (lf 1117009265149542484) (lf 156132597514252) (lf 156132597514252)) (node (lf 105016045559979) (lf 8633977046484216512566) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120967253) (lf 1103496269055787046) (lf 8120967253) (lf 8120967253)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 1053952271081603096) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115943859833552900) (lf 918844281857867848) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1053968771877191842) (lf 7231790286609372577804) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 139271) (lf 7516389387) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 918820092602056732) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314768067) (lf 1008922872280514644) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 936849887629803542) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 100064887078966) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 1035922479812231212) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322158224) (lf 1103496267042521096) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1153058410315284664)) (node (node (lf 1302559) (lf 126453166162020) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 981884781036519478) (lf 12953559197) (lf 12953559197)) (node (lf 1558297154224275482) (lf 134703731900490) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 116555749425176) (lf 12416589989) (lf 12416589989)) (node (lf 15503794371) (lf 8634085142770878251080) (lf 15503794371) (lf 15503794371)) (node (lf 16040911075) (lf 828747003226963980) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695903) (lf 85768618082315) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 85769423978524) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849541) (lf 8634085150467459645526) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856913489) (lf 8781442897289941483546) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100066162565266) (lf 102263910334522) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015777091735) (lf 9150485879449511854132) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 1103472078591655956) (lf 14698569875) (lf 14698569875)) (lf 16577716415)) (node (node (lf 14966841503) (lf 900805692213133336) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 9150485882748046737466) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853205) (lf 5534653800828964536328) (lf 14832853205) (lf 14832853205)) (lf 3309863))) (node (node (node (lf 13490004101) (lf 3309935) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 123152819290136) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 8265105227498765598796) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 882806691430170636) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940553) (lf 981879282806915083) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672337) (lf 864785693166534700) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449731147) (lf 1053962166686482522) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 7674638259462424887334) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 109960491728968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 9150593965840568942644) (lf 12416639157) (lf 12416639157)) (node (lf 14430134423) (lf 1103512760656707606) (lf 14430134423) (lf 14430134423)) (lf 3449251)) (node (node (lf 2885984291) (lf 1116987273641295896) (lf 2885984291) (lf 2885984291)) (node (lf 21475369008) (lf 1008908578629353530) (lf 21475369008) (lf 21475369008)) (node (lf 123710025195735) (lf 6125012661583527231496) (lf 123710025195735) (lf 123710025195735)) (lf 3522869)))) (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 900825483422728216) (lf 12148121765) (lf 12148121765)) (node (lf 1728707) (lf 963875880890449984) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 1044936277747367944) (lf 15101321425) (lf 15101321425))) (node (node (lf 95118293082253) (lf 102258473893899) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 819740900799725596) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979639883) (lf 8265105231896812109908) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207784521898) (lf 7674539171474529533974) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46731190542357) (lf 98963563118603) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 8634040091381441675308) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 1117021358502314090) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712130775) (lf 1044946176573243466) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361549) (lf 1117010364661170262) (lf 10537361549) (lf 10537361549)) (node (lf 102816351084699) (lf 8633995060882726027318) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120868889) (lf 134702523826218) (lf 8120868889) (lf 8120868889)) (lf 3178773))) (node (node (node (lf 872488965) (lf 3391829) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 963882476215304216) (lf 100617059360931) (lf 100617059360931)) (node (lf 117111747289283) (lf 8265096218100487585864) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258149) (lf 8559955859918876213260) (lf 7047258149) (lf 7047258149))) (node (node (lf 385055) (lf 810733698323546123) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 954848889621086236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058124478159274122) (lf 116555749556308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 6493992588950267789338) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087049461892) (lf 864793387331960843) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 1116987273641852972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 1103463281961631756) (lf 6107603027) (lf 6107603027)) (lf 2105565)) (node (node (lf 4228112407) (lf 9329049700) (lf 4228112407) (lf 4228112407)) (node (lf 7084401006900703232156) (lf 1008906378800791606) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610379350219) (lf 1103496270666399806) (lf 122610379350219) (lf 122610379350219)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3342687) (lf 11074183301) (lf 11074183301)) (node (lf 15637880997) (lf 117654455762968) (lf 15637880997) (lf 15637880997)) (node (lf 14430101699) (lf 1053952271081832520) (lf 14430101699) (lf 14430101699)) (node (lf 16577781927) (lf 7010501415318493364236) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957193) (lf 819749693805658123) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 1053928082228723740) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 1053959967663226966) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161841) (lf 6272640672762163413028) (lf 7584161841) (lf 7584161841))) (node (node (lf 963870386419851410) (lf 102263910432826) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015642841255) (lf 7896161325630509187124) (lf 105015642841255) (lf 105015642841255)) (node (lf 5704818709) (lf 1103486372243030036) (lf 5704818709) (lf 5704818709)) (lf 140753998954686)) (node (node (lf 12953297041) (lf 1053928081825431576) (lf 12953297041) (lf 12953297041)) (node (lf 105015911309487) (lf 9150503897146556252218) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 7674476113383164837896) (lf 15101305037) (lf 15101305037)) (lf 3244331))) (node (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 7517011992) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7047094345) (lf 8486484170782192386124) (lf 7047094345) (lf 7047094345)) (node (lf 13282196226605860028488) (lf 8560199054298754662412) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1204243) (lf 94567328940076) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333661712) (lf 900814490185564204) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14966989007) (lf 1035947768579670106) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 936849888703545382) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 112159514984524) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 1116991671688265780) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951382) (lf 1103475378200330276) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227913)) (node (node (lf 12013838499) (lf 1008905279020367896) (lf 12013838499) (lf 12013838499)) (node (lf 12953575609) (lf 1035930176393625658) (lf 12953575609) (lf 12953575609)) (node (lf 123710025162959) (lf 7231817306008113594376) (lf 123710025162959) (lf 123710025162959)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 105559827677208) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 1008911876358930496) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 5534689831825006821388) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479093893) (lf 116557561364504) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703013) (lf 837755300114546716) (lf 3288703013) (lf 3288703013)) (node (lf 99740291233317385788735498) (lf 963886876006727764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 876621) (lf 828753600967917590) (lf 876621) (lf 876621))) (node (node (lf 83418980732527781374738436) (lf 837769595577647158) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 981879284283686956) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 1103472077786349576) (lf 123709085556937) (lf 123709085556937)) (lf 2023607)) (node (node (lf 103914386186381) (lf 1035947770391609434) (lf 103914386186381) (lf 103914386186381)) (node (lf 846779546229620890) (lf 8634031089679745056822) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120770585) (lf 134702523875376) (lf 8120770585) (lf 8120770585)) (lf 3326229))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 1053954470104891416) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289221) (lf 8265105225299742343240) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 6272568601973985820684) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 837755301926486044) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 963856088875843612) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 1053958868554301524) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943847) (lf 6494001596149522546714) (lf 16040943847) (lf 16040943847))) (node (node (lf 47832447000599) (lf 954865381221548043) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 9150404814656219037748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 1103475376589717516) (lf 14430150867) (lf 14430150867)) (lf 1810621)) (node (node (lf 1302679) (lf 126453166243942) (lf 1302679) (lf 1302679)) (node (lf 35738356211759) (lf 100063075139638) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 1103509465208782916) (lf 122610245066907) (lf 122610245066907)) (lf 3490077))) (node (node (node (lf 188423) (lf 3228009) (lf 188423) (lf 188423)) (node (lf 15637815433) (lf 1117010363385823256) (lf 15637815433) (lf 15637815433)) (node (lf 117661570236610) (lf 9150620998433449492552) (lf 117661570236610) (lf 117661570236610)) (node (lf 66527500755045) (lf 828753600296828940) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957257) (lf 864785690750451723) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 810742498443296812) (lf 12819226795) (lf 12819226795)) (node (lf 990906280989769868) (lf 9150621006130030886998) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974899) (lf 7453250307880231714852) (lf 974899) (lf 974899))) (node (node (lf 1677893641) (lf 981890277923356683) (lf 1677893641) (lf 1677893641)) (node (lf 135802505322647) (lf 9150539922645040398388) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269653364932) (lf 1103509461987557396) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2105569)) (node (node (lf 105563720745104) (lf 900814488306286616) (lf 105563720745104) (lf 105563720745104)) (node (lf 12819325087) (lf 9150539925943575281722) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 6051207670890045292552) (lf 14832738461) (lf 14832738461)) (lf 3178801))) (node (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 128650377510936) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027399365) (lf 8634085144969901506636) (lf 14027399365) (lf 14027399365)) (node (lf 16712016073) (lf 6051225691885624573972) (lf 16712016073) (lf 16712016073))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 7896125292435443646508) (lf 12953460909) (lf 12953460909)) (node (lf 16040714443) (lf 1053965465221365856) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 7010555475006696325162) (lf 2040053) (lf 2040053))) (node (node (lf 6862900449933387776138) (lf 963886877818667092) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1116998273120780468) (lf 9150639001836842729524) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 5839167513) (lf 1103496268921569316) (lf 5839167513) (lf 5839167513)) (lf 3178765)) (node (node (lf 15235080355) (lf 954863182198259736) (lf 15235080355) (lf 15235080355)) (node (lf 12953559217) (lf 900825485301841984) (lf 12953559217) (lf 12953559217)) (node (lf 15101321375) (lf 6272631650169745866760) (lf 15101321375) (lf 15101321375)) (lf 3522875))))) (node (node (node (node (node (lf 90117) (lf 3309887) (lf 90117) (lf 90117)) (node (lf 55528894275619) (lf 100063074762776) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 7896161332227578953792) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 7231889363602151653384) (lf 14967070879) (lf 14967070879))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 774704905331245084) (lf 129205167022243) (lf 129205167022243)) (node (lf 15638012041) (lf 112157703045196) (lf 15638012041) (lf 15638012041)) (node (lf 131407411962059) (lf 7453250299084138692628) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013723795) (lf 918833285130780683) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 7896161321232462676012) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 126451354222692) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147479) (lf 1044936280029069354) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 116557561495636) (lf 1286173) (lf 1286173)) (node (lf 1414164371814563866) (lf 9150422830154240180278) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 5839069209) (lf 1103486373450989606) (lf 5839069209) (lf 5839069209)) (lf 3326221))) (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 981894675969933336) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926090784102505085681668) (lf 1035933474928508992) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 6493920523659648335884) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 6711083019) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 900805694897848348) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314784459) (lf 1008922871475208276) (lf 129207314784459) (lf 129207314784459)) (node (lf 827469) (lf 7453277321781414592534) (lf 827469) (lf 827469))) (node (node (lf 99516339626117) (lf 981884780365135883) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347856932) (lf 1053936877919043628) (lf 169328347856932) (lf 169328347856932)) (node (lf 8265082710607389065360) (lf 1103486371437723656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 206716307161192)) (node (node (lf 12684861581) (lf 123154631262304) (lf 12684861581) (lf 12684861581)) (node (lf 12685107357) (lf 8634040096878999814198) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 1103512762401538096) (lf 1794139) (lf 1794139)) (lf 3293463))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 15637815463) (lf 116554944118808) (lf 15637815463) (lf 15637815463)) (node (lf 954875284410613892) (lf 981894676641169480) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 6051225687487578062860) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433739) (lf 963856087935844363) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 981870488190664732) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 981902374027870294) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 7674611231267590848538) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546408279781031942) (lf 981886982677020730) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 8265042163909842763828) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134467) (lf 1103496267310956556) (lf 14430134467) (lf 14430134467)) (lf 17248805055)) (node (node (lf 14966579355) (lf 136347495825419) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405487) (lf 864793390553235514) (lf 106115691405487) (lf 106115691405487)) (node (lf 990912328639266970) (lf 1103509466953613406) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211559))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936279761125512) (lf 123152013983768) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 954875277900152908) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 8560054939110678544396) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14026940557) (lf 954857688331354156) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 837764095402262572) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376005711) (lf 8634085152666482901082) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 828755801064947750) (lf 2023669) (lf 2023669))) (node (node (lf 85231410240267290920763402) (lf 1116998270033264704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 981883682330198068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 1103489670912180246) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 123158188490896) (lf 94564711235608) (lf 123158188490896) (lf 123158188490896)) (node (lf 175926223028272) (lf 981886980059775034) (lf 175926223028272) (lf 175926223028272)) (node (lf 105784551419033653416149022) (lf 7231799291609604079624) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375413)))) (node (node (node (node (lf 548871) (lf 3408193) (lf 548871) (lf 548871)) (node (lf 10773348927598900822020) (lf 1008908577555300376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161584323) (lf 9150539929242110165056) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 8781442887394336833544) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017453136398098442) (lf 94560952975371) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8633913990596238000266) (lf 810733702350274588) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1044949476249731208) (lf 1053954470507790412) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130857656139978) (lf 6493947550754970746902) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7748434236364146507923) (lf 963869282075574283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 9150539918246993887276) (lf 12282405043) (lf 12282405043)) (node (lf 101553901283135817486237712) (lf 136347495825508) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986667575) (lf 936856486981271620) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279038238836817932) (lf 1008923973604081750) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276715) (lf 900819988549009462) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510256153) (lf 1103509463195516966) (lf 6510256153) (lf 6510256153)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 109958679560216) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115943860034904068) (lf 918844282663174216) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047258211) (lf 7453151215494289850380) (lf 7047258211) (lf 7047258211))) (node (node (lf 253969) (lf 136348770959384) (lf 253969) (lf 253969)) (node (lf 103915728511117) (lf 918820093407363100) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043708269824413548682) (lf 9150593983432754987092) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929871) (lf 1044936278686892054) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 810733704834072708) (lf 1053942375476805643) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 9150620983040286703660) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229187940496) (lf 1103503963624030216) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1121531563521933496)) (node (node (lf 2080595991) (lf 128649974808587) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 8486484158687564480566) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224209946) (lf 134704134553680) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244315))) (node (node (node (lf 10000375941) (lf 3244383) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 1117009263874179096) (lf 11879620745) (lf 11879620745)) (node (lf 14430101705) (lf 1008916275210747976) (lf 14430101705) (lf 14430101705)) (node (lf 15504007335) (lf 7453178237092054122508) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695919) (lf 1116978478823964700) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 1116978477548732444) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 1008923971792142422) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 909828290133966874) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117658348609682) (lf 1053944574500093963) (lf 117658348609682) (lf 117658348609682)) (node (lf 101717107859607) (lf 7822338320538517733428) (lf 101717107859607) (lf 101717107859607)) (node (lf 8043744303020015894674) (lf 1103473178103300116) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16040845503)) (node (node (lf 12953313437) (lf 954848888546885656) (lf 12953313437) (lf 12953313437)) (node (lf 12953575607) (lf 918836585276473402) (lf 12953575607) (lf 12953575607)) (node (lf 14832853197) (lf 5682227753418909384712) (lf 14832853197) (lf 14832853197)) (lf 3326247))) (node (node (node (lf 13490069641) (lf 3342703) (lf 13490069641) (lf 13490069641)) (node (lf 58827831877675) (lf 1117015860944044056) (lf 58827831877675) (lf 58827831877675)) (node (lf 7047028805) (lf 963882477154910284) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960349040712) (lf 909828289194442764) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1450129) (lf 981879286095626284) (lf 1450129) (lf 1450129)) (node (lf 11215908654132681342992) (lf 864785693971841068) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 119854284439642) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 855785095410728998) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 109960491827272) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526455) (lf 1035926877187637300) (lf 12953526455) (lf 12953526455)) (node (lf 16577716439) (lf 134702523695130) (lf 16577716439) (lf 16577716439)) (lf 3383707)) (node (node (lf 2886000675) (lf 900818886352863256) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421881) (lf 1035930175722520634) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195727) (lf 6272586614173472079880) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 954868679756480536) (lf 11611185285) (lf 11611185285)) (node (lf 1859779) (lf 9150548936441364922432) (lf 1859779) (lf 1859779)) (node (lf 17248821471) (lf 7674728314962298044424) (lf 17248821471) (lf 17248821471))) (node (node (lf 112710479126669) (lf 102263909990424) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 819740901605031964) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 963886875201421396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071985919098699946) (lf 8781343815899115896854) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46732801155093) (lf 98965375549492) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 963864885774172204) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 1103458883646619656) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130743) (lf 1044949475108126800) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684861595) (lf 1008926169741606923) (lf 12684861595) (lf 12684861595)) (node (lf 855787295844221098) (lf 918834387058524214) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120967241) (lf 1103489672254357546) (lf 8120967241) (lf 8120967241)) (lf 3195157))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 1008918473160097816) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747322053) (lf 954873078876897352) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139018789) (lf 8781316788803793485836) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647199) (lf 810733704162213916) (lf 647199) (lf 647199)) (node (lf 846773498580123788) (lf 8634031075386093895708) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1679437) (lf 1117009263874310228) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666798638) (lf 828752501724708890) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7822230220957683957892) (lf 900822184887795723) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 6863008549512073887796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 1103464381473275916) (lf 6107619411) (lf 6107619411)) (lf 2105533)) (node (node (lf 6375596055) (lf 136347495727115) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 1008906379606097974) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 1103509464806129726) (lf 122610379350171) (lf 122610379350171)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 15637717129) (lf 1035945568885194776) (lf 15637717129) (lf 15637717129)) (node (lf 15503843523) (lf 109958679789640) (lf 15503843523) (lf 15503843523)) (node (lf 9076870068535266394278) (lf 7453223273088327909388) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 819749699509993516) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 1116978477548830748) (lf 12819243183) (lf 12819243183)) (node (lf 121509793800333) (lf 117655261184086) (lf 121509793800333) (lf 121509793800333)) (node (lf 7583965233) (lf 828753601907441700) (lf 7583965233) (lf 7583965233))) (node (node (lf 13745439023113) (lf 1116994971498381370) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 8265096207105371308084) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531270608053633044) (lf 1103489670777962516) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 140753462083774)) (node (node (lf 15100780689) (lf 85769423388696) (lf 15100780689) (lf 15100780689)) (node (lf 105015911309471) (lf 7896161328929044070458) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101304989) (lf 8190984947447971807240) (lf 15101304989) (lf 15101304989)) (lf 3260715))) (node (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 136347495727128) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436416009) (lf 8634058123372137234508) (lf 5436416009) (lf 5436416009)) (node (lf 136904835915977) (lf 8781559983183671934988) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1543675923) (lf 1053936880133685292) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 900814490990870572) (lf 11879702701) (lf 11879702701)) (node (lf 16040730831) (lf 1053962167089184858) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 999900283486847014) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 112157702848523) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184565) (lf 1035926877858742324) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510272597) (lf 1103478676735262756) (lf 6510272597) (lf 6510272597)) (lf 3260681)) (node (node (lf 15235063971) (lf 98962757812248) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744825) (lf 1053944574903140410) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321431) (lf 7453178234893030866952) (lf 15101321431) (lf 15101321431)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1116998268757737496) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 1008911877164236864) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552835717) (lf 117657073008664) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702989) (lf 864776897073512476) (lf 3288702989) (lf 3288702989)) (node (lf 120410416455883) (lf 9150548947436481200212) (lf 120410416455883) (lf 120410416455883)) (node (lf 876589) (lf 7674593214670058078230) (lf 876589) (lf 876589))) (node (node (lf 83418980840614172431630340) (lf 864791188308672523) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824083) (lf 1008900881242652716) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 1103473177297993736) (lf 114912724066449) (lf 114912724066449)) (lf 16577781975)) (node (node (lf 121506572230797) (lf 1053962168901124186) (lf 121506572230797) (lf 121506572230797)) (node (lf 855786745484361882) (lf 954863184077553718) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691792315561036808216) (lf 1103489672657010736) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3162391))) (node (node (node (lf 2483134469) (lf 3342681) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 112157702848536) (lf 12416508069) (lf 12416508069)) (node (lf 954875284611965122) (lf 963880278131654728) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 61029942616103) (lf 6493929530858903093260) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302673) (lf 864776894657298443) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 8634040082585348653084) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 1117009263874408532) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 828753601236353050) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84022336846697872777953286) (lf 954865384912748602) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 837768494254080052) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 1103478675124649996) (lf 14698586323) (lf 14698586323)) (lf 140753864720572)) (node (node (lf 1564831) (lf 128650377510923) (lf 1564831) (lf 1564831)) (node (lf 34638576148527) (lf 1116992771199893558) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 1103512763743715396) (lf 122610245001371) (lf 122610245001371)) (lf 3522845))) (node (node (node (lf 319495) (lf 3309929) (lf 319495) (lf 319495)) (node (lf 15637880969) (lf 1008926169741606936) (lf 15637880969) (lf 15637880969)) (node (lf 126457663258818) (lf 1053952271484534856) (lf 126457663258818) (lf 126457663258818)) (node (lf 57731273498697) (lf 6494019602851450667020) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436219409) (lf 900814492802809900) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 9150395803058917769260) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 1053959968065929302) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 8560054952304818077732) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 1008911876090232843) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 963869283015376948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 1103512760522489876) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2105537)) (node (node (lf 123155906789520) (lf 918828887084204056) (lf 123155906789520) (lf 123155906789520)) (node (lf 12819292335) (lf 963872581550260282) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 6124994647185017716744) (lf 1826911) (lf 1826911)) (lf 3211569))) (node (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 136347495825432) (lf 129204227498147) (lf 129204227498147)) (node (lf 15638012101) (lf 1008918474234003532) (lf 15638012101) (lf 15638012101)) (node (lf 136355080093896) (lf 6272586620770541846548) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10403094675) (lf 819754091852234763) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 918828888695078956) (lf 11879686289) (lf 11879686289)) (node (lf 1827023) (lf 123152819322976) (lf 1827023) (lf 1827023)) (node (lf 2007253) (lf 7453277332776530870314) (lf 2007253) (lf 2007253))) (node (node (lf 8043492070650799079562) (lf 981901273039798283) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1116991671688364084) (lf 1531963) (lf 1531963)) (node (lf 6510272585) (lf 1103509463061299236) (lf 6510272585) (lf 6510272585)) (lf 3195149)) (node (node (lf 12013887651) (lf 963870381587218456) (lf 12013887651) (lf 12013887651)) (node (lf 12953526449) (lf 900825486107148352) (lf 12953526449) (lf 12953526449)) (node (lf 122610245099727) (lf 6493992579054663139336) (lf 122610245099727) (lf 122610245099727)) (lf 3162431))))) (node (node (node (node (node (lf 155653) (lf 3326271) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 1116992771199516696) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 954868680830386240) (lf 5033730115) (lf 5033730115)) (node (lf 14967038159) (lf 7453250292487068925960) (lf 14967038159) (lf 14967038159))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 9150359765465805717532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107132035269) (lf 1117004865827799116) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411962027) (lf 7674755343157132083220) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161207443) (lf 918833289358835764) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 8265096202707324796972) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 1117019159478976612) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 8781587024572645507120) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 1053958868151468043) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 864791191529979958) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120885273) (lf 1103489671985922086) (lf 8120885273) (lf 8120885273)) (lf 3162383))) (node (node (node (lf 1597579) (lf 3342667) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1008916274136809496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 1116998268758130752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442819) (lf 828743704692031500) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046286980976582794) (lf 9328951320) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 9150485866255372320796) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206509461699) (lf 8486511196778003169364) (lf 129206509461699) (lf 129206509461699)) (node (lf 827437) (lf 7674638250666331865110) (lf 827437) (lf 827437))) (node (node (lf 117108525670533) (lf 1008906378532012043) (lf 117108525670533) (lf 117108525670533)) (node (lf 169328347856916) (lf 94565517000748) (lf 169328347856916) (lf 169328347856916)) (node (lf 941365585509941392) (lf 1103489669972656136) (lf 941365585509941392) (lf 941365585509941392)) (lf 1153058410315284712)) (node (node (lf 14832345229) (lf 1117015862219309152) (lf 14832345229) (lf 14832345229)) (node (lf 12953559221) (lf 963870383332311094) (lf 12953559221) (lf 12953559221)) (node (lf 52232909840411) (lf 134702926594110) (lf 52232909840411) (lf 52232909840411)) (lf 3326231))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 1035944469373550616) (lf 12416508041) (lf 12416508041)) (node (lf 954875284611965060) (lf 981894677446475848) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577798375) (lf 6272586616372495335436) (lf 16577798375) (lf 16577798375))) (node (node (lf 1695883) (lf 981870486713761803) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 1008892085149630492) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301387) (lf 9150566962934502342742) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911023) (lf 8781415875692177211418) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 1008908580441292858) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 900818888232075316) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 1103509461450686476) (lf 14430134419) (lf 14430134419)) (lf 16577847519)) (node (node (lf 12819095703) (lf 136348770959472) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405471) (lf 900822186766958650) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 1103512766159634536) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227943))) (node (node (node (lf 9740205143286557491204) (lf 3260783) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936280432230536) (lf 1035951066443415576) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5436416069) (lf 954875278705459276) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 8781415867995595816972) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187977) (lf 963864884028997643) (lf 1187977) (lf 1187977)) (node (lf 1450033) (lf 837764096207568940) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 1008926170815397978) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 8781415882289246978086) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 963880280748900424) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 1008905279289163828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054807) (lf 1103496267982045206) (lf 6376054807) (lf 6376054807)) (lf 3195139)) (node (node (lf 1335331) (lf 1053936877918584856) (lf 1335331) (lf 1335331)) (node (lf 21475369022) (lf 981886980865081402) (lf 21475369022) (lf 21475369022)) (node (lf 12913153249393488019486) (lf 7453160220494521352200) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3391797)))) (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 102261292744728) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 963875880085143616) (lf 15235326147) (lf 15235326147)) (node (lf 6510338129) (lf 882806691161735176) (lf 6510338129) (lf 6510338129))) (node (node (lf 95117487743109) (lf 94567328481304) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633913991695749628042) (lf 9150395794262824747036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 9150639015030982262860) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 828747003898052630) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1220629) (lf 981883680853491723) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 8265105209906579554348) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298487312) (lf 1053968764158951526) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2040055) (lf 1044942878038360132) (lf 2040055) (lf 2040055))) (node (node (lf 156132597465100) (lf 117654455762955) (lf 156132597465100) (lf 156132597465100)) (node (lf 105015911276699) (lf 9150485880549023481910) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120868937) (lf 1103512761730449446) (lf 8120868937) (lf 8120868937)) (lf 3293455))) (node (node (node (lf 873787397950750852) (lf 3293521) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15503581351) (lf 1117002666804314136) (lf 15503581351) (lf 15503581351)) (node (lf 112713432342723) (lf 9150503904843137646664) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778806309) (lf 7674512144379207122956) (lf 6778806309) (lf 6778806309))) (node (node (lf 647185) (lf 774704900767711243) (lf 647185) (lf 647185)) (node (lf 103915460010125) (lf 7896161312436369653788) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634004080183119200394) (lf 1035944469373681748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833871) (lf 1071957876451164182) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 954848892909928580) (lf 100064887177270) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447573) (lf 1053936878321745964) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 1103509461182251016) (lf 1728595) (lf 1728595)) (lf 1153058410180968632)) (node (node (lf 4228112411) (lf 128652189450340) (lf 4228112411) (lf 4228112411)) (node (lf 12685058205) (lf 8634058111277509328950) (lf 12685058205) (lf 12685058205)) (node (lf 1558295504352788506) (lf 134705745166440) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3277151) (lf 11074117765) (lf 11074117765)) (node (lf 15637815461) (lf 981902372551442456) (lf 15637815461) (lf 15637815461)) (node (lf 15503843529) (lf 9150593976835685220424) (lf 15503843529) (lf 15503843529)) (node (lf 16577847527) (lf 8781343810401557757964) (lf 16577847527) (lf 16577847527))) (node (node (lf 927837191354318986) (lf 810742494416699403) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 7449600047) (lf 1035913683719208988) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849485) (lf 9150593984532266614870) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856716849) (lf 936849887898239002) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117659959222418) (lf 1053944576715079738) (lf 117659959222418) (lf 117659959222418)) (node (lf 135802102669479) (lf 918833286741590068) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 1103478675661520916) (lf 1744981) (lf 1744981)) (lf 140753999085790)) (node (node (lf 15100797085) (lf 1008892084880637976) (lf 15100797085) (lf 15100797085)) (node (lf 12953575599) (lf 8633995063081749282874) (lf 12953575599) (lf 12953575599)) (node (lf 14832853149) (lf 6272523563778688778248) (lf 14832853149) (lf 14832853149)) (lf 3162411))) (node (node (node (lf 109960827576452) (lf 3482023) (lf 109960827576452) (lf 109960827576452)) (node (lf 90067113590792198824411146) (lf 126450683117592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899512329) (lf 963882477960216652) (lf 4899512329) (lf 4899512329)) (node (lf 13282196222757368004680) (lf 936849886958714892) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1712273) (lf 1008900883859898412) (lf 1712273) (lf 1712273)) (node (lf 11216124826914795126800) (lf 7822320301741961707564) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448523) (lf 1117012562409193562) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 882806693175001126) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 954875276826345483) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184567) (lf 1053941275965554740) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967038103) (lf 1103489671180615706) (lf 14967038103) (lf 14967038103)) (lf 3178761)) (node (node (lf 11208532131) (lf 954862082686615576) (lf 11208532131) (lf 11208532131)) (node (lf 12953575613) (lf 102262098395194) (lf 12953575613) (lf 12953575613)) (node (lf 15101321435) (lf 6493947543058389352456) (lf 15101321435) (lf 15101321435)) (lf 3408183)))) (node (node (node (node (lf 548899) (lf 3178821) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 963875879145439256) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 981890278594658368) (lf 14161633475) (lf 14161633475)) (node (lf 15101305041) (lf 8560172030501967134728) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552868493) (lf 109960491499544) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 9150404801462079504412) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 8486466160781729382484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925803) (lf 6272631657866327261206) (lf 925803) (lf 925803))) (node (node (lf 29139004465157) (lf 1116991672963498036) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388643) (lf 9150548925446248644652) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 1103463281693196296) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023655) (lf 8560226106682844512324) (lf 2023655) (lf 2023655))) (node (node (lf 14832345243) (lf 119853479051275) (lf 14832345243) (lf 14832345243)) (node (lf 855787295844221082) (lf 7896161326730020814902) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510157849) (lf 1103496269324222506) (lf 6510157849) (lf 6510157849)) (lf 3227925))) (node (node (node (lf 2483101701) (lf 3178841) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 112156897542168) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 954873079682203720) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 5682272791614206427148) (lf 6778560549) (lf 6778560549))) (node (node (lf 647215) (lf 819740897712504843) (lf 647215) (lf 647215)) (node (lf 846771849111306380) (lf 954848890426392604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921925) (lf 1035944470044786772) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143398363182) (lf 7453223280784909303834) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 954862087519248516) (lf 918836583665713163) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002839869819446395028) (lf 819754094939258932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586627) (lf 1103472078054785036) (lf 6107586627) (lf 6107586627)) (lf 2007261)) (node (node (lf 6375858207) (lf 136348770959460) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 1035927976699265078) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733373595) (lf 1103492972534120516) (lf 121510733373595) (lf 121510733373595)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 1053959967663112216) (lf 12416589961) (lf 12416589961)) (node (lf 15503909059) (lf 1117002666804543560) (lf 15503909059) (lf 15503909059)) (node (lf 1908841) (lf 8781388846397831544844) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 837764092583575563) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 7822230229749414133804) (lf 16040468655) (lf 16040468655)) (node (lf 990906280989769924) (lf 1117010363385938006) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129454063665) (lf 6494019616045590200356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910037) (lf 954868679756480523) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 954862083760619572) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 1103496267847827476) (lf 117112149942421) (lf 117112149942421)) (lf 135255903944894)) (node (node (lf 15101075613) (lf 1116978477548142616) (lf 15101075613) (lf 15101075613)) (node (lf 12819325111) (lf 954865382295502906) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 8781280757807751200776) (lf 14832804045) (lf 14832804045)) (lf 3309867))) (node (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 126451354222616) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874249) (lf 981896876469731404) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 5682272796012252938260) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812111379) (lf 94565516541963) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 9150485875051465343020) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695947) (lf 1117012562409291866) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 1044936279760633894) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 112159515082828) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 9150620987438333214772) (lf 16711622837) (lf 16711622837)) (node (lf 5839167561) (lf 134702523777060) (lf 5839167561) (lf 5839167561)) (lf 3293449)) (node (node (lf 11476983971) (lf 98963563118616) (lf 11476983971) (lf 11476983971)) (node (lf 12953575601) (lf 1116994970223247418) (lf 12953575601) (lf 12953575601)) (node (lf 123710025162911) (lf 7674539163777948139528) (lf 123710025162911) (lf 123710025162911)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 918844280247222296) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530505183301) (lf 1035933474257403968) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 6051198665889813790732) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 119852807421963) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020201997) (lf 864776897878818844) (lf 3020201997) (lf 3020201997)) (node (lf 129206509478091) (lf 981901273710936148) (lf 129206509478091) (lf 129206509478091)) (node (lf 925797) (lf 6494019608349008805910) (lf 925797) (lf 925797))) (node (node (lf 99516339626131) (lf 918834384642424843) (lf 99516339626131) (lf 99516339626131)) (node (lf 6863008549520194945170) (lf 1008900882047959084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556881) (lf 1103475376321282056) (lf 123709085556881) (lf 123709085556881)) (lf 16577781943)) (node (node (lf 10537312397) (lf 119856096477274) (lf 10537312397) (lf 10537312397)) (node (lf 12953559227) (lf 9150539923744552026166) (lf 12953559227) (lf 12953559227)) (node (lf 12691900401952093700120) (lf 1103492971191943216) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3211543))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 15637733541) (lf 1117004865827602456) (lf 15637733541) (lf 15637733541)) (node (lf 7822338331541218279556) (lf 8634040106774604464200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 7453160222693544607756) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433745) (lf 918820090991050763) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 963856089681149980) (lf 3288719399) (lf 3288719399)) (node (lf 5167996941) (lf 981902373222563926) (lf 5167996941) (lf 5167996941)) (node (lf 131407411994799) (lf 6494019610548032061466) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517438318590189256710) (lf 963872580610506763) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 864790091213045812) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 134702523580428) (lf 14295916739) (lf 14295916739)) (lf 17249001711)) (node (node (lf 1826975) (lf 128652189499498) (lf 1826975) (lf 1826975)) (node (lf 11732417495893935505438) (lf 1035927977370370102) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999920078253867210) (lf 1103509465611436106) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 119853479051288) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 126458200129730) (lf 9150639012831959007304) (lf 126458200129730) (lf 126458200129730)) (node (lf 66528037642343) (lf 828755799320117260) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940489) (lf 918828887084204043) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 819749696892747820) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989720716) (lf 1117010363386036310) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 811059) (lf 8781415881189735350308) (lf 811059) (lf 811059))) (node (node (lf 32437673631771) (lf 105559827677195) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925158) (lf 963869283820683316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 1103473178237517846) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249018081)) (node (node (lf 123158188507292) (lf 954857684640038936) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819292319) (lf 8634040099078023069754) (lf 12819292319) (lf 12819292319)) (node (lf 53332690034775) (lf 6272568599774962565128) (lf 53332690034775) (lf 53332690034775)) (lf 3244337))) (node (node (node (lf 1400971) (lf 3539321) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 6641602571436743295004) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 9150593979034708475980) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 6493947549655459119124) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 837768490630152203) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 8633995055385167888428) (lf 106114751766673) (lf 106114751766673)) (node (lf 1958095) (lf 1117015860944076896) (lf 1958095) (lf 1958095)) (node (lf 2007221) (lf 7674638261661448142890) (lf 2007221) (lf 2007221))) (node (node (lf 8043618172539944263818) (lf 1008922871206674439) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 7822257256844736544822) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967255) (lf 1103512761596231716) (lf 8120967255) (lf 8120967255)) (lf 3244301)) (node (node (lf 15235113123) (lf 1008906378532012056) (lf 15235113123) (lf 15235113123)) (node (lf 17248559289) (lf 9150485886046581620800) (lf 17248559289) (lf 17248559289)) (node (lf 14967070935) (lf 6494001586253917896712) (lf 14967070935) (lf 14967070935)) (lf 3211583))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 10773132750418740527108) (lf 954865381221548056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 8634031095177303195712) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 7674611221371986198536) (lf 14967038111) (lf 14967038111))) (node (node (lf 81000833945388945089052676) (lf 85763786211339) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 7379508363183486566428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 1035940071998275660) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411765419) (lf 6051225692985136201750) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013756563) (lf 954862082686615563) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 954857685714108460) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 128650377511012) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798679) (lf 1044939579503476798) (lf 7986798679) (lf 7986798679))) (node (node (lf 156132597514260) (lf 116557561593940) (lf 156132597514260) (lf 156132597514260)) (node (lf 105016045559987) (lf 900819987743703094) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510256201) (lf 1103492970520854566) (lf 6510256201) (lf 6510256201)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 109957874253848) (lf 12282290339) (lf 12282290339)) (node (lf 97926681115941660810297348) (lf 8265060189303468556360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772442787) (lf 7010429357724455305228) (lf 15772442787) (lf 15772442787))) (node (node (lf 139275) (lf 128652189450264) (lf 139275) (lf 139275)) (node (lf 103915460059277) (lf 7822338307344378200092) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314800843) (lf 8634085149367948017748) (lf 129207314800843) (lf 129207314800843)) (node (lf 630829) (lf 8781442895090918227990) (lf 630829) (lf 630829))) (node (node (lf 117110136348821) (lf 100062269456395) (lf 117110136348821) (lf 117110136348821)) (node (lf 169328347742228) (lf 1116987273641754668) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322190992) (lf 1103492968507588616) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 9445854497302812360888)) (node (node (lf 8117414155484147122316) (lf 126450683117579) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 9150548930943806783542) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154224275530) (lf 134703329247300) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162395))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (node (lf 15637880999) (lf 1053958868151468056) (lf 15637880999) (lf 15637880999)) (node (lf 14430052547) (lf 1008916274405441608) (lf 14430052547) (lf 14430052547)) (node (lf 15638257831) (lf 6493947545257412608012) (lf 15638257831) (lf 15638257831))) (node (node (lf 1433759) (lf 1008892084880637963) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1035913683048103964) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082829) (lf 1008923970986836054) (lf 114912724082829) (lf 114912724082829)) (node (lf 1076488969238724782) (lf 7453277323980437848090) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118209782210711) (lf 102261292744715) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 900818889037381684) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 1103464382010146836) (lf 14698569923) (lf 14698569923)) (lf 16577847487)) (node (node (lf 14966579351) (lf 774704900767711256) (lf 14966579351) (lf 14966579351)) (node (lf 12953575611) (lf 900822187572265018) (lf 12953575611) (lf 12953575611)) (node (lf 15101305051) (lf 5460866824533992112136) (lf 15101305051) (lf 15101305051)) (lf 3260711))) (node (node (node (lf 9740205143287027277830) (lf 3285391) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1044936280432214152) (lf 1053965465221333016) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874309) (lf 9150539935839179931724) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 7010555458514021908492) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456905) (lf 963864887586111532) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 9150422824656682041388) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 1035947767908565082) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 828759099599880230) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957988797898440714) (lf 1008916277022687304) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115288719541) (lf 1008905280094470196) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038163) (lf 1103509462121775126) (lf 14967038163) (lf 14967038163)) (lf 3318163)) (node (node (lf 2617548835) (lf 94565516541976) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028272) (lf 1008908577824047162) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913148743045081579550) (lf 6051225685288554807304) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3424565)))) (node (node (node (node (lf 286731) (lf 3506497) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 102262098051096) (lf 12148056227) (lf 12148056227)) (node (lf 1663171) (lf 8634040102376557953088) (lf 1663171) (lf 1663171)) (node (lf 15101321437) (lf 936849886690279432) (lf 15101321437) (lf 15101321437))) (node (node (lf 112709673787525) (lf 98965375057944) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417261) (lf 6863008536317934354460) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 1117004865827897420) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 7453178242589612261398) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 29139004497941) (lf 98962757812235) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 963864884968865836) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 1117019159479058534) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130791) (lf 936859785516154954) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361557) (lf 117657073221718) (lf 10537361557) (lf 10537361557)) (node (lf 105015911211163) (lf 918834386253217846) (lf 105015911211163) (lf 105015911211163)) (node (lf 5704851481) (lf 1103478677137915946) (lf 5704851481) (lf 5704851481)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 954875276826345496) (lf 15503646887) (lf 15503646887)) (node (lf 117111478853827) (lf 7896161336625625464904) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047258181) (lf 8191020978444014092300) (lf 7047258181) (lf 7047258181))) (node (node (lf 253963) (lf 774704907143184412) (lf 253963) (lf 253963)) (node (lf 846773498580123812) (lf 8265096193911231774748) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8634058124478226456714) (lf 1053958868151599188) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503521126143666995246) (lf 6272631660065350516762) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 954862087519248530) (lf 1116992772475125814) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973625493) (lf 9150638997438796218412) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1103512759717183496) (lf 5839167571) (lf 5839167571)) (lf 2105589)) (node (node (lf 6375596059) (lf 7517011979) (lf 6375596059) (lf 6375596059)) (node (lf 12684992669) (lf 981884781841825846) (lf 12684992669) (lf 12684992669)) (node (lf 12765570287405265141786) (lf 134706147819630) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293467))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 1008923970718318616) (lf 12416491657) (lf 12416491657)) (node (lf 15503909065) (lf 1035937872303915080) (lf 15503909065) (lf 15503909065)) (node (lf 16040911015) (lf 6272631652368769122316) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 810742500255236140) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 9150620974244193681436) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301381) (lf 1035945568885309526) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584161873) (lf 1044936278955327514) (lf 7584161873) (lf 7584161873))) (node (node (lf 117659959279767) (lf 102262098051083) (lf 117659959279767) (lf 117659959279767)) (node (lf 135802102669463) (lf 918833287546896436) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704933397) (lf 134702523645972) (lf 5704933397) (lf 5704933397)) (lf 140753999085758)) (node (node (lf 15101075615) (lf 85768618082328) (lf 15101075615) (lf 15101075615)) (node (lf 12953575583) (lf 918836586081779770) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 6493884492663606050824) (lf 15101305045) (lf 15101305045)) (lf 3195179))) (node (node (node (lf 1138699) (lf 3359091) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 128649974808600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 981896875664425036) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 1044936278015803404) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14027202705) (lf 94564711235595) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333678096) (lf 8265042159511796252716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1712335) (lf 8634112174264247173210) (lf 1712335) (lf 1712335)) (node (lf 2023603) (lf 909828290939273254) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 981896874993221643) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 98963563511860) (lf 16711622839) (lf 16711622839)) (node (lf 16577650839) (lf 1103509462390210586) (lf 16577650839) (lf 16577650839)) (lf 3211529)) (node (node (lf 11476967587) (lf 963869282075574296) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 1116994970223149114) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195679) (lf 828747002958528520) (lf 123710025195679) (lf 123710025195679)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1008911876090232856) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235375299) (lf 981890279399964736) (lf 15235375299) (lf 15235375299)) (node (lf 17248821457) (lf 8560226073697495678984) (lf 17248821457) (lf 17248821457))) (node (node (lf 95118293049477) (lf 112155286503435) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 837755299309240348) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385855918090) (lf 8634040113371674230868) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 876645) (lf 7453223278585886048278) (lf 876645) (lf 876645))) (node (node (lf 46732801187861) (lf 837769590141796363) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 981879283478380588) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 1103464381204840456) (lf 123709085573321) (lf 123709085573321)) (lf 2023639)) (node (node (lf 86322065875085) (lf 119856096378970) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844155546) (lf 954863183272247350) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120967193) (lf 1103509463463952426) (lf 8120967193) (lf 8120967193)) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3227993) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 1035940071326973976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111478853765) (lf 9150539933640156676168) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134550210374361710628) (lf 6124994649384040972300) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 81605370723245044590002182) (lf 837755296490422283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580074636) (lf 9150539909450900865052) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448843) (lf 9150621005030519259220) (lf 5436448843) (lf 5436448843)) (node (lf 13503516619794991923246) (lf 6272640667264605274138) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 30238650343447) (lf 918836587893719098) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 819754095744565300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107586579) (lf 1103473177566429196) (lf 6107586579) (lf 6107586579)) (lf 2007229)) (node (node (lf 1302683) (lf 126451354222603) (lf 1302683) (lf 1302683)) (node (lf 35738356244511) (lf 1053942375477182518) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066955) (lf 1103496271069052996) (lf 122610245066955) (lf 122610245066955)) (lf 3473693))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (node (lf 15637881009) (lf 117655261069336) (lf 15637881009) (lf 15637881009)) (node (lf 15503909071) (lf 1035937872975020104) (lf 15503909071) (lf 15503909071)) (node (lf 62129454243941) (lf 6272640659568023879692) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473609) (lf 837764098019508268) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 810742497637990444) (lf 11745452199) (lf 11745452199)) (node (lf 936861435992506508) (lf 1035945569556414550) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974931) (lf 7010528450110397169700) (lf 974931) (lf 974931))) (node (node (lf 1677910025) (lf 963875879145439243) (lf 1677910025) (lf 1677910025)) (node (lf 135802505322663) (lf 954862084565925940) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 1103503964429336596) (lf 121510330671253) (lf 121510330671253)) (lf 2105593)) (node (node (lf 15101075601) (lf 810742494416699416) (lf 15101075601) (lf 15101075601)) (node (lf 12819325103) (lf 954865383100809274) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 828743704423596040) (lf 14832803997) (lf 14832803997)) (lf 3326251))) (node (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 1117019159478976536) (lf 129204361732267) (lf 129204361732267)) (node (lf 7047028745) (lf 1008918473428697164) (lf 7047028745) (lf 7047028745)) (node (lf 15638257865) (lf 828744804740546580) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812127763) (lf 94567329038380) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 7822338316140471222316) (lf 12953460911) (lf 12953460911)) (node (lf 14966972619) (lf 1035951066443448416) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 1071957877524906022) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073868947) (lf 963886874261880843) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711688377) (lf 1053941276368257076) (lf 16711688377) (lf 16711688377)) (node (lf 8120885333) (lf 1103489671851704356) (lf 8120885333) (lf 8120885333)) (lf 3326217)) (node (node (lf 12013854883) (lf 1116991671687872536) (lf 12013854883) (lf 12013854883)) (node (lf 17248559295) (lf 7822320312737077985344) (lf 17248559295) (lf 17248559295)) (node (lf 15101321423) (lf 8781343808202534502408) (lf 15101321423) (lf 15101321423)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 954873077803057176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042054213) (lf 105560633278528) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 6124985642184786214924) (lf 15772475619) (lf 15772475619))) (node (node (lf 6346382602072256233604) (lf 123151744958475) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 7822320292945868685340) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 981901274516242516) (lf 120410282221763) (lf 120410282221763)) (node (lf 925773) (lf 7674611229068567592982) (lf 925773) (lf 925773))) (node (node (lf 117108525670547) (lf 954863182198259723) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 9150593961442522431532) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 1103478674856214536) (lf 123709085524113) (lf 123709085524113)) (lf 16577650871)) (node (node (lf 12684861589) (lf 1117012563684425818) (lf 12684861589) (lf 12684861589)) (node (lf 12685107381) (lf 963870382527004726) (lf 12685107381) (lf 12685107381)) (node (lf 12691900407449786056728) (lf 1103496269726875696) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3227927))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 963886874261880856) (lf 12416589991) (lf 12416589991)) (node (lf 918844288368394372) (lf 963880278936961096) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257891) (lf 7674521151578461880332) (lf 15638257891) (lf 15638257891))) (node (node (lf 1695889) (lf 954848888546885643) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 9150548916650155622428) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 8486484176279750525014) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 7010528444612839030810) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517546404981246148614) (lf 963872584167505978) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503578662) (lf 864790092018352180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 1103486371706159116) (lf 14295916691) (lf 14295916691)) (lf 17248936159)) (node (node (lf 10671579287) (lf 1117021359777448042) (lf 10671579287) (lf 10671579287)) (node (lf 11732412989545260630046) (lf 1053942375879884854) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867162) (lf 1103509466014089296) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227941))) (node (node (node (lf 9739988966106397196292) (lf 3457387) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432230564) (lf 119854284357656) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 126458200178888) (lf 1117002666804641864) (lf 126458200178888) (lf 126458200178888)) (node (lf 62129454243913) (lf 7010528436916257636364) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187981) (lf 918828891312324652) (lf 1187981) (lf 1187981)) (node (lf 16040452263) (lf 819749697698054188) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 1008926170010091610) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 7010555471708161441828) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 1053947873035026443) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925142) (lf 9150548929844295155764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1103478675795738646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249018049)) (node (node (lf 1008911880251736208) (lf 963864884028997656) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 7084410014100092207262) (lf 963872582355566650) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 52232909938767) (lf 6493929528659879837704) (lf 52232909938767) (lf 52232909938767)) (lf 3309873))) (node (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 7822194192156302082076) (lf 102816082649251) (lf 102816082649251)) (node (lf 15638077641) (lf 1035940071327170636) (lf 15638077641) (lf 15638077641)) (node (lf 61030076604459) (lf 7453178241490100633620) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161191059) (lf 837768496066019380) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 918828889500385324) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 1035951067114553440) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 8560081977201117233194) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 1008922874092453972) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814629418) (lf 837769592960401462) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510272537) (lf 1103475378334548006) (lf 6510272537) (lf 6510272537)) (lf 3260685)) (node (node (lf 8338730055520019054755) (lf 100062269456408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17248559281) (lf 918839883811356736) (lf 17248559281) (lf 17248559281)) (node (lf 122610245099679) (lf 828753600028393480) (lf 122610245099679) (lf 122610245099679)) (lf 3244351))))))
set_option maxRecDepth 524288 in
private def p36356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xefa81cc1ad00b60cf481c4f618c223d8283fc02b043140d681a8143208f1e8c40183bea06b177c82383be8f5b40d43d6507d81da1492401c84f10053f66398873908011f1616481ad06fa3f641df87c510e61ffa412c80710491e9e43f87a6a0f701c406982970076021283cc029088541de07d802ca0eb06e4839c34b029141c60dc80cc9fd700ac2214f3f9fd609ca795c07d1e551e2e0248f3e8443016c11040b78f1602da837c0ef09de0332836c0ef20d713c4066506985ee03323cbc8670f2d419e366850a8f0f02dc41087868fbf1f7c05b506585863f62410c8811041418e03e82cf019912be03f84ae8f0b015c05b878510fe1db403180071fb9418607581da9fef02dc7fb813c896301fc258505f85a2033282ec4690a11416e19e87c8a0b300c40445057a0421f4282ac8270a151e3e3c780b6a0a702dc3c2887f0eda018a828c67f0931413e810882aa09b1e1405b4fdd9fba0882823d047016d21c644188710dc1412602b9048a09740843ee406780ae019a824c03500bd400e02b8fd49fcf015c01b846f00c11f2602b9003109e1f2410f8011000e3f9a801c0570eea1e8c80147df8fbe088a823c78b1003219c40050458f3e1eaa3eac84f0fa920664398818a08707bc159504181f2409281fc787016d3fb61be80b71fda058a81ec05701a20214030903ba0421df281cc0f7027509b61be826c8bbb14cc2ee85a8a06f01d413647f391061fca81ac8670fa540ce41788070f0540c63ea884f0f01404603c80e105524042559c879101927464e8810f02262aca4e8ca47022e274241fc883107d3ee63cf87d08fe33ee43f8487990f621e23c6c78d016d20c64418830a05f0c1c192502d87c61dae3b587f0a05708e41ae4fc59f8a0c8a814c30706453fd606f8ff48f271e4c440876ea04f13cc066500981ba40227e9c0bb01823f4a812c1c50692052280dc30720353fae05b8feb0f9d1f3643f87cca04721cc3e2502190e61dc280fc059016e3fdc0a1501d8fb20bba80dc3231f6a0e0280cc8850fe1405e7e28722a02b1f3c7fe82ec9eff01147bf5013860e3f1e7e387228ef722043bd4fd79fae0bb2808c04d013d401603a805b03d6401413787c3201f22043e747df8fbe1f12806c05b2009402e069829705d9402603c8043013d401e0218045034d1e263c480b6a00b07ac110500380be001409d5001810a0bac7ffc77b1ffb22043ed4ffb80fe3fe627680cc8f3f21cc3cf4ff78f3e1f7e43987888ecf1d9c3ef4ff580f206747e9479b90fe1e6a7eac05f016e3f543b64fe390ce1eb23e0cfe30f813fce0d5813a9fe321fc3e047a991021ea27f7c0b71fdb1ea47f5c8810f0d05f603d817c9fd303e40a447a18f42219c3e34fe78276017c7f2c79b1fc721fc3b64fe191021e4a7edc07d1fb53db603f8f6c9fbf1d9c3e44fdd8f9202dc3b3878c9fb70b64144418180f606027ecc1eb043d060608081809faf02dc3ec8fd590fe1e127e9c04b013d3f4634a8b309f9f01ec0c04fcd8df610cc2ea85589f6b3ed43f841f98df61ca20fbc1f703f21bda339c6f90ce61c927e5c09309b93f260af81869f8f0c947e2c8770fcb220c3f24fbf8dfa3efa3b4c8790ed220341f14fc385ca0f8a7e0c3ad0e753efe18583329f7b04341924fbb8dbe0c92404c1f300591dae3b588089f731dac40483e486830f941a08fb790121fae44287ea8fcf1f9c1f2876910193ed644287e29f670c141924fb18b961cea7d7c139068120f641e88850f613eb6386874e9f57221441e4fa99f461bda7d3c7b51f4b21ec3f34fa3804e00a43144fa183fa0b6c1434f2f8dca3cba3b1c3a90e7514de16c82848a5714c429b8423002e205443f87628a43148405f852a9f3f0e541cc807d03de0b6414342a383de0a8c1424f9d878e0e527cdc56d0ace042a7ccc7310e7217440ee81db037610027cbc32b01fa04aa7a7c40f1e9d3e5603f84f5081e12c27c9c6fd06e20e941984f9181f204aa7c7cf8f19133e4432b866319113e466478659190d3e3e6428c830cba31fa5e8cbcb17a2198c5e7472d8eba1cb2000c00700020af41108f8d85da1f0443f87d89f170e841cc4f898e1a1caa3fdc87f0ff53e1e3ad8f85874e1cea7c1c0bf0192076a7c0c45b0e3611627bfc0e500d93df643387a09ef7116c7bcc63f0c8a1bda7bbc39f061a0cc27bac7171ebd3dce062802c83e707c40f986f69ee31c6c27a845a9edf13d422c4f6d89ee12c27b5c0e5037207627b4c4ff01993d9e07f854a9ecb174426c4f638dd61bc42b84f6189e23d7e0de86089ebb1d7c396450d89c214327adc0e50372076a423c87f108d3d6607c812c83c7174426e41dd83c602ec0ee4f578df21c343944f558c223d4e27885289ea303ac1804f4f80fe13d42554f4d8c2e185439d4f4b837a07640ed87611e93183c39d4f478ae21c6c7a24f3d80fe102479e4f4589de11e47a1c40708b53ce62778f389e8313bc240845a9e7f03a4243806c9e7b130c27684aa9e7713bc24084589e7312042944f378dce3cd62ec8f33875e1cea798c6e71e5f0ea4796c5d90e753cae16d82889e5307d4142485591062152793c6e70ba21cea792c64f1e313c8e28b851f01993c86084817a9e3f3c7c654857719953c7e2be858919313c7629e853f00593c6e18483b506fd3c660fa82d7046d3c5e2ee85330b4d) (ReplayFast.packedGroup 6 0xe528b9c07300e206228b8c5310b5945be38b8754a2db01dc2748852a2d701e406f80cca2d31ce426a51678b96170a8b2c04f0141458e25784b10812078a87fc0ed21fd453e27d81b70ace453c2dc81d30c1141ae0de80ed20d545863cd8778a2bf00dc06b846f00c5457630f868aa2b7034c25d803d0111456602180a0a2af0404843515580f617dc06645fb8bf6454e2a085bca2a306fc0808178a29f16e4790514d9eba1cb40ef514b83620cf409d51498a82171c2f485bca28f03ec0db818f02f14396203856d21c9451606a803d097e02228a1c17902fa04242de5015852207a480a514183720fd40f043f987f23fd40ce804b05560aa40ee90f50df63d3289fc1a30e7544168828f6aa27b15940a1513b806a018a844c627211144e601480fd01fe118489bc6490c9a1bda89ac6290ded0fe61fc83fb01d63fd40ce804b0552028487a85d50df6449a899c5d70e7544c61698300a25f17cc30c512d868a0d3c209c41308221bda7f6c075058a3fb2895c3ad06613cfe03a82c506fa3cfa894c7c1044140e619e90390f42087a893c3ff07f21cea892c4ef08b5448e29c8558a24306740ec4fb99f7209ca2d3c5310b4d447e1858330a23b13ec230511b88f6116a739c4e51ce544660e280cca22f18440f051158e2e1d642f98750a22700c423484bf22230184887d03b010d44360e38148a2170154221510985aa0c02883c6bf0e99441617c9008a2070344018805ea2030b1c3c450ff8c22077a87ec75b0e9d43ee2728852a1f3175439d50f786fa0b143d387cd21ee004413950f786fa06b40b143c5878a0332836c2d3039241b2874c1c921d143d6096813501fa0cc2879c61f0d2143c629c8fcca1df052c0148458a1db4144220435986b20d4c37b50eb857a18ec36586b0a1d30b847b450e780ce413c28450e589f61162871c7a702c941fe14a907ea1c340a47da837ea1bf12fc04350dd86760f7a86dc5d50ab543662778458a1af13bc2914f7181be3dc286ac7f71086169a156c2ad0e750fce1f9873aa1a7101c21e50d1805610fa867c47300cd433623b8066a1971be439d4f8d857a18ec3658f8d044143263cd8790a0ab214c82a50c78aa20462862c7430e75429e85383dea1871a443138218a183101c23050bf83d63fc43e6821f04e60cec1bd83dea17b094439250bb8ac618e423047ad82c61eb413950b986f6058a85bc1f3043142d63e09064a167408403150b189fa3d0a81ec0d708e640f282bc0d705760a4482b50af8dfa1be41bc50ad8dc21f8a855c70d0e4942a61ef8717214f0b843a650a5855e028a800c3492001428e2778460a1431c5c3a6509f838a3fa284ec69d13c5426e170909989fa033284bc0ff1f99405615d901504dd4256013810306660862849c37b07c20f7a848c4070881423e0138218a0af07a401a826f20ae017a83fc03b03d20214818826ea0bb415c0315059810a1df4810815700bd4146206840b0ded413602f8fe51fe540f636684e50a1540d63ab8f56a00b184c39d5001a04a053c081839907be0b847fec7590e2e17cc3a64fdd81a600ec14b88809f3303b42914f8986c6052a7b8cf4d0a510d8e38f835c86b70d6c3778362910b06d481a4883803e41fa440c07120011f7e02d8fdc8a6b016c3ef452b8a6a14aa43fcf710ae11f1602d87c484db01d4136487b81b24172439c07720a121be27585e690db01c481e486b8df23e22434c5d91f31219e038905890c30b0c802406380ae018a02fc05700bd019602b806480c3015c030416380e6058a10fc05b043d0226038808884df01d4137416580e605920b4c07302d102160388084892b01dc24a422580b60892111c05b0445050e02c8142827b016409e413f80b204fa0a0c059028104ee02c813a892701dc249449780ee125a043c071010d022e038808a84e701d4139449980ee1262138c07504e1059e039816690bf1be47fe47ef90f61fba3d9c8830f6521664398858906f21cc41b47bf90e61efa3cac8730f29214e43f904c903f21fc430481390fe207a408c81310211fe640987f88fd3204c3f447bb90261eea421c85310851ee642987b890bb21b442f46e1910a1b8242bc88510ad201e403886a90b7201c42e4851900e214241dc807107520be403882e903b201c40e484f909e21a2426c84f10b520e6433884c902f219c41c40179102005a3dec881102d1d9644087bc8dc321bc37040178eca005a832c05b20c93fce07b80591fe507e638881f89f4301f47d0453780fa14da396c6f90e593e5e0288f96854701f41514f5d8df23d7279cc0e91e713d560768f54895701fc25540a380f2028a19ac6fd06690cde37e8336895b01fc256428d80fa0a32142c07d05090a1e03e8286851301f41444f2980fa3ca2145c07d05151c9637c87248ab71bec2ad40a180f2028204fc079013d029603c80a48ac31bec2b0455d8df615722acc6fb0ab1157e37d855e86671bf419943398dfa0ce2198c6fd06611c9e37c87268e571be439547298df21ca2790c07b1e4105ee03d817a82f301ec0bc417f80f605fa7bbc6fd1eed3dbe2078f6ea11b1d6439d508b83723fa2844c62500591dc63b888730fba0bac35082eea10f06e40a4508587560aba841c3fd0e753ff638887248f9f3ff43e75081851e3fd23fec073035a0df416481eb067a09cc3e788810ffa)) (q (ReplayFast.packedGroup 6 0x198c62b4de38cba198432c8c529bbf1d6430c49b78a8226da6ecd1ef019a01ec1cc4dd1897212d47144dc99b920de40dd81d9075a1bf40f08dcf8ba642326e4c1bb03b207842e986f90e221d746e483a30e75372e0ab8e188a0713f43a6427181da037c716408b87e206ec19d86f50dde372418d9087011609c42818dce8faf0a4481b47ad8d9a1ab633f90148a0701cc02b83f10dea1bbc6e4830d06f20c6c8438dd107160dec37980cf01da037c6e585030ae21d2c2f985fd03ba060c3eb8ea51dd23c1477e81ab01ee37ac16181eb0f563f8c05b87ad20461ab480647d78ac61f5c6ec4ddb806212e40434dd99d3a38ec7538031001647b47514dd58b4a124a6e5c7570dde091c392450387e20de43ab80df01da033c8438dc906f637543a585f30bfa07740c185031bb23a6c71f8e9f057a372a3bcc2930ef137662b187d781ee055c8224503830601cc02b87d7006237640d58deb0f563f8c3d490210efe018c04380850a060a4c81f82bd05823b926ecc03123da1c94128847300c61dbc3bd8087010a12e414b8e968faf060c02b8dd903561f5a6eccdd91bb601cc81f87a91bd61f5e8f687d69bb347b46ec4ddb85760af472b4dd989c239ca3ebce391c6e390471e82bb03d61394366867f04e61acc40387d69bab421c2b8438780a204c2138c08b06760fc437a86ef1b920c341bc831b210e37441c6838b0de606ec13881e103ba033c07680df03060e1c2b84dcb80620a4c0f58779810a40c481b43878eae1d2c2fe872523da09441238779070e391c7638ebd1d723b2475882c30cfe41fa1c3c38705760af475b43879b9639147628ec31d5e3b0401883869b9737540188dca9bab39347258e430cfe055c82b4dcb852641623bcce351d1e3a4c7448e8b1d223a1c01882c7070f1b348e8427186760fc437a86ef1b920c6c843827081170cec1f886f50dde372418683790636421c6e8838d070e476437481bb01161de46e580df03b207842e98dd38eba1cea6e8c1bb01d6373e13881e09b9306ec1ef91dd017a07823bcc07323b21bbc37a83f103760dec1c5827103c2077406780ed01be060c6e48dcf1b9a374402c81ab1bd60aec7f180b709c613946e9874b1ba909c62f9857082cf19fc24a408b8dde1ba437a83f103760cec6f3815b011647741c58387061a40041bc875d1e9215c2045c33b1bce476437783f1037607840ee80bd019e03b4075818307be0dec1c58387061a0c6c18c8379210e059c1388de90116377c7048deb007a3f8c3bf80868117033c14982bb0116378c81b91df0ef207ac3d38deb1bb208ec6ed4de9819e060c19d80bd07be0dec1bc816704e237a40178055010e1de43e687a71bd6377c6ec82bb23bd37ae0d580f702c537a605c8ddd880e00b2138cddd1c0206ac07b81631fc61dfc0458087051e0a5c01782191bf1059e0c180bf0172056c04084b302ce381c25c84bf1c0a380c204802d0956014c8f541678eae02f4138816705760b0c1638dfd1c163796327823684e30a4c14a90bd1bf5059e25980cf017e378c81b82710022001c33e80850ef21e9c0b381630b46123c0d584af1bc9378e06780b90fa61f547f18781010a00bc002803d005a058c0d584071bc5379e8ec83f1037637dc6f381e103ba02e405e80cf01da03ac0c183df06f60e2c1c6831b063237ac6fa8ded097212fc14982bb1be637c46f484090faa00b43c0802f0109379e8ec8de69bef379c1f881bb03c2077405e80cf01d6060c1ef837b07160e346f58ded05260aec04590311bd1379e37986ef0dea0fc40dd91dd07160e1c186838d1bd640041bc875d0ae21c943a585e90c22095c1288df723da37d46f68de7058e37cc06a86cd00764742005c4e90cfe0b1c06a84b9010e1de43e68813092a125c005801522da058413951f5a07602128f9c01b0431431e01f90c6a3e319fc35951ef80fa0b6406651ed8d1a3e528f5c5cd034d1e4e23685510f2601828f4c107071a17f47e751e781e603dc70d47938f2604628f2c60f034a077a8f1c1071f9d37a68ef90371bce07ac11d8de89fef01647fb50458356058c822813ca3c3015401651df83d20a5481b51d98dde0fc40dd80e503c2476418691dd87be0b842f991db8eb21d328ecc3790e221d7412d8724a3af188438e86f6a3ab0bf41d3809505651f3e15d82eb0f9e40da8e9c2bb03d20a4413751d189720a5c0448fff05d9473e0df810102a1473627d845ea35b13d48d651cb86160eb419951c983820e3c16c83dea38f0e3c29b51c581c2028a8e1cfa5101947060d0873aa37f0ddc7ae51bd84220cc28ddc75f0e7546e62e7873aa36f173c2ac51b58a8216fa09ac0fb02f104be09a801b025d46ce29d8fcca36314ec2ac51af81c6149a8d6c40f08b5111604e82b6887710ec00f8444a357038c05151a98b9214ec2ad51a7861a0e628d2c53b0abd468e29c855ca3431d8430c519f8a72156a8cec3a50e750cd61858334a3371fd47d2902ea33309f47c551978b96128c2de51958b9a26de0b985be934f26dc4d35193824a157a8c8c53b0b79463e1d0873aa31b2acc1f2518b83a607340665189824e0cda8c3c5330b5d461617086c68317045c0c5518387660f928c0c4a30dca1a2a8bfd0190f6145f613e868c936f1a744db517b84fa0e4a8bcc307070945de0f78286a2eb0be420047498e92) (q (ReplayFast.packedGroup 6 0x44547fe82e10e021c144c38bbd125a1b0c0dd83df1d3b075c0664987930e174474ac6990d2e320a4c3c0931ffa17cc3ac898709e618624c3c6ff01260dfc2f987591d2a261c34c89750c3214642c6896a9d2b1d6404991150be60f7430c8093222a3ff417080ed01993a2e34c8a3a919f0dec0498ffd0be61bfc2e38e8b0a8246d48a484f9119d2ac65de86b9177d263e64386a31a05252627c8683082e12b2467d1151ffa0b842f98571231645421bfc5f31ffa44543ac88b3119e186484583530a721bec2ac8f450c921bda049c7590e021c0c38286ff174a263c66b8093198617b43a8874d07b60f7436186b9019a336c2e387030d3231b428e861881271c043818cd70e0a2e9436c86d715620ecc1ed83dd07aa2f7c4a485db0bee1d2c049861f0db21b5c1bf4093931e03340498bde9293263c3ac86ff0e9a1b0c4a4437fa2ba1a34246826921aa0dfa049ccdb0d3231b404983811d2a1fda558c7030dfe1c0466b898f0eb21d443a785f90bee1b144a4c6b9019a336c34c8c6d0a3a336c2d1869b162602548b18f64812714742d1815f157a024c8b1894895132a2474e89cf02262ac274ec10f022e290a544c9f3151204445aa4e95908616a241ec83d03113a3e1ce873a9d1b1c543a64e898a7239d638f86f69ccb1d847c24e5fa146122a72dc71306de1ca272bc71f0ae1391e38c83cb1d7138e62a091ad0b79380629d86110b7e451c8d44def837647ba6e6c31102420cda4d1c3af013a0aca4a4c5d10a3a024c26c4945803641e249fc07f00fa43ca494cee31dde19fc77b49198e1e1c9e3af872691ff0fec03c807d05f223ae10882b091b7084419c48d7a252018a1fdc8d707f6236c473cea511f1238e1d2833091bf01fc03d85cd0b81236e3af83bb1ead234e06280b900fe01e474748cf8a7217cc38b8570918301fc03c8025003223fa457c6a5134522ae3ad873a911b176426c43fb9d460fec47144878b8e23021fdc8d307763b1444788eb00fe01e403d888d07f622bc0af8e491d963a3409c88e70a7222ac8db859902ae236c6f78fcd090e237c25c8ecc9157030405c81da87f707542cb88ec87773b141bb88ab07760fec75388d31232238c2eb88ce91c7238c4464919911a2464471c59111c5246637d88cf0752420a467c88f11d60dc4467888d00f622bc494810f02be39d409c88e70b2e22cc47648ff89b6136428c8440917310cc2944893874e3b221fdc37711562464382895107f621dc391866312910fee1bb88ab12320fec45c87e506e2224c47f893b860a043c1924929804200641b8812a87770ddc45583bb004200641b8889307f604ac2cb89450b2224ec4598585127d22ce2e7919e87f7224c0ea859712890eee1bb88ab1d8a01e403e807b06e20fec1f88e4712523a241b883fb07e2391c061807f00f201bc03e8023116637341dd8e01052e38e419e8e569c033a7419e8ee08777091c11b82450775373603c807d1df20a5c72f43bb8c7206b41dd8e011cc238e472d8e631b9a016406b864f1cca1b2c73c4e018c720a5c01d8e9d1c023bfc77d805901a2193c780916d1cf21db433480629cf313a4733c6b5109e1e32459c37107f60fc472383e1018601fc03c807d0046399c76b88b31d2a393c76c8ed5035a0eec123823700b2034c76d864f1dba1b2c8b6901c9ccf0a3c00c80230431391e14780790032008c723837d1cce086473c4e47851e00640118e4704323ac2744ce451d123af475f833d052e3adc11d8eae9ccf0a541488e669c8f01e403d82950522391a73cce5105263b7a460c07f00f617b42e048b39dae3a5419e8ed0911f01fc03d85c91d85222644488b3111e045c44c48b38222043c4844889911222cc08988c0922b1c2c7d748ab92a6245445588cb02be267c73c85c70b9226944c485731c82264273cc953122a22ac465815f133e01fc03d8e8b0b82170c4c8853b131215cc2f689a491570ea403c8021003201ec1b888ab07fa07544d28e79034e04c473ec6fb0e7539e62eb858b131120ce3f48832922b39e44658371122a3b9473e88f907f63ac410289b49d6301e403e807b1c863abc1498eb09dcb0dc400c8023049208641d48ec980f201f41594ec38a76170a73ec3a91cf701e403e82b49cf33b0c73e818300f2008400c807d00f60dc4455812b122a043c70d8e79052a39ea73ec18300f2008400c807d00f609241b888ab025624540878e1b1cfa0a4c73d4ec391f201e403e8ec311f20e9c03c807d1d8f09241594ec5818200840a44ec385f20ac275cc75b0ea13a5e1d58e969d4f0e9c03c807d1d353a9635089c49d471a8435289b09d3f1a7c34e89709c8301fc03d8e409d370be415949ad935a1a7434b89bc935b26b434a89b09d2f084415a4e938fe61fb2748c6fd233924a635289289d1f14a426c4e8b80fe01ec2a085c29d0f00c4030903b10cd0d063828309076a0d02739c7110e51235e46b86a112a13936388875f0e5120363f7880d07c939062a085fd0b8938fe3f2829d064d38f60fd81fd0ded38ee03a82bb0f1938de07785269c6b101c88d4e0b81ee3fda704c4ad0962381e2e591b49c0b079c10345e58c1a1792701c1c1071e05e26fec0eb1bf706ec0664df981d637de0de80cc9beb13f422f4df389de14926f8c2cf053e07bc1424ded83760b4c1fa83de9bd3011c0364de78cce) (ReplayFast.packedGroup 6 0x4af60df810102f54aee0768528a51b0f1c94652b99ece1bda95bc02d06364ad62a286f6a567470c1f452b181b64152559c3e915661c8a957c697183121067d28840a55b1b8c39d52ab8d2e2d92954c2fd056d4a363ad928ca3771be48dd52a7a2f23ed481452a58d2a3022951c2f9056d4a8628c8618a5271a5c949529f8a364a7621a84dc99b71a7466d529b836e033294ccfa51f654a5e089811713994a563f98f1a954b161c2c48aa4a5271a5468552918b0e162462a528f83ea0b5c146528d8ea61d4438a924ca51702f405d828d004e05e2944c70d0ea14a1e07d8132a50b15f451f528399ba1a7466a528194a21a7452b527f836e077a93ec2fb056d49ee6518697194d49e634a8697196149de688869d1a112de65b8869716f12dde2c3858916912db65bb8b6d0d2a2dba5bbc69d0d2e2dda76fc0d91dbd058e15f81629fdb06b47f64f3f835a3cfa84ac0f9212922060698880a4ab00fc92a523589f248d2768c4051da1179627185e4a4eb07248f451558386455281cc2c9207144e627e9138a28303ac8a0520781ea481a900c03b2401482602d92089d7b06bc75e4e018b9e3802744c6fb1d1144f60d9913c9bcf19646f350df81aa437a939c0ef1be547960de91e49bfb0b4c6fe511381aa444a136c2c504d921ce274887290df06d4437486d806221b2934c5cd24d1124e27084928713070c1c450b38bb242ca460c5d1118149c60dc814a86ff1c5c1bf4de585be37924dbc5cd136d43fe0de90fe90cf03444334f9d873a3e7292cc75b24b1495e18692568b73070c2dc42a385b20a8a855c757215549be3ae8e729f431a147d04fad8eae3eb2794c2d71e5149b60268218a4d7499c4a3526982e61702933c07300ea45e2932c0bd017e0a1c01584aca4c713fc930c2db0199497e3778392a4bb0c4c1ae525b8cea21aa8dfc679237d49661e58778a4af0e7c1c952558aa2046a87ec71721f9494e20991249b930fc46e45251861a0e7c1ca524f81c60292926c4f905b61a1c3634ab183d62ac2925c5fd23693a563ac875099173a54645869f0d3a3202645ce951a0e1a8c6454e958d2a3a52924c5cf0ab5197e332865f0cd234126f1cb451866045c5504c598cae19943318c58989f31546f18c4ea46700c491945b9821216e2923c7a1028149160f382c9043d456606e9158a48701147ac52418a7616fa91fc1c3026948f637b90512477188c0165239880e4362249c405096a124a91bc6411d8948d63438e08a46703448fa805ea24306e406f9120a46301042338633084948be0809024a45b1894250868a9d47007c2048ea306163b92915c1ed046d48a613e82aea44f1a9c2855225809e027a911c5790afe1614655522180921224036521f83b639940ec521d8c36458e32c91630e45486e3be87bf041148662ea855ea42f064405052158f8608821c4c5bb02f50a8e1c482a2a4270cec8e452118dda1bd41b2520f87c20762906d1a90879381614b81e7057a3f7490683e10efa1efc8118e05043e0c7c19d8378a41b0a5c042520b85ce0fa2904c07503d6005a903c039030a0462902c7950f55480e2ea85390abd480614b8088a3ff178c42887a4a3fb079c10f51fb9f9e0e8c0bd51f9916614a28fbc0d7057a214c7fb876d000a017a8f5c1eb0fbd4036161900ca3bf1ae48ae51dd8eca1f6a8ecd02304414746382919da02e3eca8b1c6e110e93c0637e8f00a2530b2482d511b8fca0c9a86ac5d5233d42f6251868aa167027426e50a383ce3bf2705c1ab1c15420e3f28322a0ff1f9c817507986de21aa82cc03700c2415e21290458f7a1dba1b6c71306da1c9a10ed0490eda0874429501da15a0c8a800d04b05d93ebe3de84229e930ddc81a4f2d844a1e840a14f0583c20ea40ed4f01875a3cb277fc5cd0e753bf615e87de9df71bc437a81fe9df30e841ca4ee983ce0b2c1104ee5826204ac770c5d70ab13b7e2848edda16620aa76dc04301ba01b276bc01f004a00ac76acf1d0ab93b4627084b50926108c40c88229d9b3dcc22d4ec589fa116a761c4cb0f5f1024255477f81ea06140b247798e321d3a2dcc5b91f9d058e1be82930efe058c00280110ef11dfe3d78fe30faa1dfc136800701093afe1d18f2c9d7b16940b44eb9836a0b341df477985761de275bc1ab01ee050a758c05903661e32757c0df0322027a751c5431a1b105c37b4c878b763d3a558c2c30449261e16882a103ea0a1a496c1050ad20542430c1b1028512f62e5849b0bf50ba603b867f03d61f7c11088610f960ba440386b081271c0438286ff0eb2024c88a8ffd0be60b8425e898706fe24b44a88b8117ae0f74467858d178d24b637f80930e0a1c0488a8ffd097a17cc4c3837f07aa2e6c3ac82e1125a0f64467858d1715261e2e8898707aa2ac4568c6991725261e5f88bcf0d721a645f948cf9e46186225ec093222a3ff41708701130e2b444dc8d0d0d7e12f48c58acc897b024c88a8ffd05c21c0456889b90e0a261c55883dd1a1a1afc06688cf19e20ecc36c86d702be0e043fb87b9108616b424684bd1d5e321a568c093222a1c143808ffd130e2ac41ee88cf07661b6436b86c30d7233cc7518ad102be0e043fb87b9108616b424691151ffa0b844de80cd097a322c757c51d1d4b45ac7b244bd897a0622751d1151ffa0b8436186b9137a462a4c3c37b0126)))) (q (q (ReplayFast.packedGroup 6 0x33169de8cc5194105b60b685bea81b1c749b786f6a817101c766535b880e500261cd35b187150261b09407820a1bdaa02c71f2569500e08e802ca8030c3c188802ca6df0c549b74af595ea2c7c2c38b0aa7ff032422d538b8a824fb29b7c3170059148e278852298634dbc50f859718614dbe2c8858914490ba616582e8a3ef016c8fb4f47837a4d42655cf4726de4e2c65553fd9b9a0cdc187802c9807049c19c4a1b9806286a9fdc5d71e3a00b408f855aa7f3027444653f78dea0d729fac0fd01fe1bda9f9c0bf019207829f8c31706b94fbe2ec84daa7db17342de53eb83d63cfa605c5490b7d0f1629985ac87870f0c1e24a1b9436302a601cc030aee300c2c88a14a7d32d742c08b46a7cb4f942bb859114a94f862c28a489807300c2c28a128aeb4f842ba858f0af23102609ccbb14f615e466e4a1b982615e450d4aed95da16342c889d895db2bb42cc89dc947f16342cc8a3ea79b00849e653e7a7ce15dc2c889dea7cf2c0c2c289dca7cb325c2c28a46a7c71c6c32953e19936292c2c18c368aeb28b42ba8a58a7bf2c2c58a857913d12dce32c866316e54f762e984330a3215840ce84dca7b705cc2e153d9852e48ca9ebc6ed0ab1396e3ae8e5aa7ab18642fb918aa7a7101c22e53d184ca37a412f465b8cb6343a748c7611d214f3e9d68330985b108461653cd803204c49a953cb878e4452897c759225d4f26598820516f54f1e1b7926ea78b0dd493753c3847a0d82339c70f0eba19ca9e0c3a307b205ac1ca4c2d883e30b29dfc5d31ba54ef6298853319354d3e1eb934f07254eee28e851501994b8e9dd8cc721e24b8a9ddc58514c54ee62eb855aa76f298c2c28cc6a76b15f42cb8a50a76715f464953b18e361bdc91dc62124754ebe218855ea75b083c10a802ca757150c310932ca753150c8eb53a7a06614223b4c6630ed12cb6352869d0d2e2cb29d2c6050e994e8e3318a48a743036c36682c11fad20ce2c88577149d154e4198552a6f74dec3f1539f83a203329cec421083e30aa9cdc0b71072178a80ec30520394e6618281130649423e028908e92330ddc48c53978bae448a591cb230d2a1a6c34b8b24a3870f948e1832490d70dd433c886aa72b1d5c7d684ff25114e4e27b8608a59f144c967536782e64d9a9c8c67921554e3e33c885ea71b104c230538b8b2a30da9c4c0cb05b64e129c3c4ff0c114e163ad90fd0c121d4a9c1c10502994e0638a874ea6ff150c975537d8a861bda9bdcfab0b514de602781a6a6ef13dc25653758bb61d429b9c717269926de2fe89b68ed30b9c3b44f479e8e4dba9b8c5890b1a16445124f478b16163c6264b77860a1c1419f4b69a1163d1a5a1cb4316922da42c38b5896872d0c5bb859316812d0e5a1858d16a54dbe5358a2d0b0e292a671c69519c54db69aa83929f3f05bc7cf536b895e4da627b84f926254d9e1d1935103760e529b2c5d70ac14d8e1ca839700fa4d529b0c9e90afe2c529afc07b00fa0e5a9aec4ff1ebd4d6e2cb857d0b2628829acc53925d54d5e05c80c103c130e69ab85850b3230e29abca250b02293a9aac319063600b29a9c07b00f2069a97dd2fb26994d460d380df03c14b9e97384daa69f0b6c3a7534d8eb60f1c3a8534b881212b27e8c5970b2628a2597cb2f0d363f427dec52d0dbe3ef29a4c653268f13f422c4fbd9f7a157a48cc67512314d1618983d507294d0e18983d507254c6640583e8a47b1c5491e51b18b9246c2597cd110d422cba989c7572625341e68386630cd23142683cd070cce316a946c39d251a1d6c98c4b23a6861a743508b22a687341c3528b2ca683063c0bd533f8096027a99ec71d2677188c37b53398096038404f53378baa026421c84dca66b0e641ca82d9050d4cce1898e88a6631bcc1c9532f80a610fa996c71b0ded4cae38e923ca653172429d932780aa01442af53258df20c4c38986f68ed31da4391532386260e6a990c2e507d133162978cc49f9717647e5531f80aa1102640c22f19014c762c48bb0a637037c04f5319878e497a42bc85710e91c2618287090dc13f0e1d98fc2a62f1c741b05315818e07624e4c11313914c4e386874ca6234c3c58552f98e024be2987c205261b0c141914d0d882a3432985c5770b12331a984c6e70e75497627c80cc95fb4c2457e4c818e3a497257ecc810d4a1a8c57e4c8196461a9c64053098d321a5c34d8afaa60f013405053058d321a5c631530385ca0aba1f3c7bb10220e847c5839302b60ecc0c483e701020b941594c7999f21a8c63c53018d321a5c63b52ff8d321a5c64252fd84ce456415b52fb8dde3e7297cc6590e454bde1ea87190ea13eee7dd8552a5eb103c27a84aca5e71a5c663525fa4be1d42978c69716a94bbe0c5917f24cd4bb634a89aea5d71c5c37b52e9a05e0c941828b7ea5470e9c95152e7896213b426e52e5a5c24b8e623859914c54b862c98597144d41de03f85590ab6102483b4c5d8cc6199462e52df8baa10e48c952dd86d60d6a949c3a7237549de9499276a5b71d5c94452c3818e032496152d982b645e296bc029003e04c296ac0271f9d4b4e34b8ceaa5a31b7c2d652cf8a3603326e9c6f91ba54b362a1802ca58f0f5496352cb8eb23a32964c75b0e994b1e38c8754a58b13e416d92c3851a00ac25852c18b12163462550ad860a42b47d952bf86be) (ReplayFast.packedGroup 6 0x6f42b84acf959e195c56955458d3a2deaaa1c6f92506550c2c88a510cc6295aaa1c6fb1926198c64c55418b222942a9fc11314f529de37c86fd14ee044c5ba553d8e6a1b9c06294470c1154ee38e8364aa73187c346544d837a06dc97d5395878e4e5496d8fad073a1d6ca2655378c3e4c0e35c868c87c70ed478d83e304d24c0a899c6fb075e44ca870c30721c154d620a85b7096154ce9fa802caa631bec1ae8361038a5024744814aaa5f1d6c1d383cb22e948fe1e38400a2cf459c91f85bcaa5b19d485550d1803a4342a95c0d7209154a6531869d14d1549e35c9258aa4b03940ed5523821a467aa1fd43f0059512e27f944aa4d3128c93455218e2e181c3a8551f86f2097aa15c1c32855547638a86b90ca5546e2a09416aa33015c06b82bb016d412e8259048958f198c56354698df651a2a8bc5c70ba605eaa55c5d72955259e0218966aa2b22cc2e7951380a61562a88c27d072e0e4c379810707121a42a87c5d70abd447e1b4911eaa1b01f416d945699b3336453b8579196d542e1648222a7ef1bb49fb5057806e101425d90572a13034403155078d8e13fc3a8550585b60a32a81c4ef08bd40b678d83b5205954063ad92ff0ea153fe2ea8560a9fb03b430c521b80760a5c90d80d2a9f7009421f54f980620212a7bc0f7027939f62e78e7ca9eb38f414254f383820e3c8a154f189ee1ebaa77ce3d0a6d412e82582eaa9db13b429254eb88f248e2a74c03100c12bc6350869d15e1539e05d80c90a494d2e276934aa9c7006ca71438186120e02a72c07500e639123e7c1e905221f3a904c2c32411538e014843e8ffb389c70c8e1b1c3e1ff471054e1805600a418e9050a9bf130c29254dd903a1e0aa6dc0e5037207829a8c1b926a1508e0809422a9b3011409854d799ee32b42c48d04a42b13d420784609dd318ec77487cb10b619aa35bc4eb0d6d48269049214a9ab3b6c12e54d38946459aa68c5c70bda16faa67c0f9029953360e2814ea9970e741e1925720c61002a64cfa71f91531e2e4924aa003035c80080629fd701547f58218a98b52f45808aff0cc62beaa61c4e10a15530602a8218a97f1d7442f54bd8caa42aaa5dc7110e5552e61cf8336a96f049c8e544178de216fc2e1841726ed52d638b874d0bfa52ce27b84aaa9631bd43778570960b2c144f0858913b92c7e5858b1f0b1627a2582c5970b222c129efd3e727bd52be2f181650f522122a56c5d509b952ae78e8558a94b0e94a5254a9895216f2a53c3671f7d52961b3911ea9470154a0e51af898e46ba392c75d0e4952869b181010059306660c858918093fe60db807b01da3fe2a4fc1b702f144fe0d2913ea0cf036c833549d832e05ea829c05720a5526e3968528a933191c71a549781b60bb42859495905e1f82a49c4b5246152460d985652835523e2078f9523da187c230548d80fa0b5c066548b88f24392888c46d097644423c9c10107110fde019879287db0fdc1f6873aa913038c27684c70142007c25552418b924902a43c75b290b0ea4a41c6fb22654dd61d99374a903035c031547f8cf241e2a3ec28f010951ee3b98060a8f3206421254778c3e45f28cacfa7030d1d2637786ed02e646541d18748a6cf17349b3439587460e52a3ac687095917760af85dca8e7045c7d954718dc63bfaa37c307070151b633e86c6a8d717542ac46e1860e1b82a34c5c90e75519e18483b5067d45ee1d0917aa7df45f413e9330a543174495053db813a4fba962c5cd27b548a634392c4a4030e8491440d381a64802939c47f24e5479606f91e4a5131d5c944542f8b8e50ba0b8c5cd02e150861cf9420a4e303e4938437f8b9e0dfa751c4151d4538160688e04843b016c10e488580b2221273cc0771cf147061d491c0a17f0b0c85f531988d200dc03052b38f8e1dcc02f80070441382e0398e0a9c7f4acc817429b853638fc98c42f585fa0bd406654658eb239f2944c70d0e9a0b849445463875e4efaa30c04500d946f61d591bca8bf1c54362874ea8bb08b4329545b87561ceaa2cc1bb05c21864a2bc0ed204d51567e494539f4e40ba5dfc74f05b64d3c1cb810702f52ede5df869d176d51460eb92fea31b46343914b9197221a7c5df449b893616f2a27c75923715136200944b85aa37e297fc3cf079a0332646d2ff1a221a7c64652a981224aa2a24c07900fe136aa23c07b00fe170aa22c145282615c2a21c14506c151061af823b06c950fe9b7940492cf0374051416381a6058a2fdc5cd0bf5228645085930b2e2252450c8a10b32259aa1ec6f30dd60d7aa1dc22703fd25962c2859912c917ee9f685c30bf6070c066543981fe069aa1bc1b71f9d50d60298130a86700b40b79362a6fb1c7c9be4c618b2e3182a18c193285f17a48da5361a6c22c7a95ac71b256950b603d807d07314b5696a8284a83b01fca0e542b83920e52a14c3ad02de04740d34e75876a0e02605d36f1ce905c60b88c0a9ceb150473a5427859e0b543465425859e0a12a11c1bf0295437e01e90dea8430c34199541f83823f3aa0ec4090059201635988071009506e079813ca8330b641465417882a12aaa0ac36106ba07140a547e78fce0c8aa09c4fb08b550461858f88893f127c26a4f899f120d6a9dec5cd2779503e2a2810aa77b15240b893bd26ee170a9dec5cd27da16fc25681711ee5)) (q (ReplayFast.packedGroup 6 0x389221ac003001e235a045c639037a13ec32786411c3e38c415e894d0d8a41ac0668e2d01ca371c23a892d1c5610d4045492d80ee13843c244358c8238c471680e51b8e11d43278e1f0c7206f4698874b1c4e24b470c8435067a38a4a8587c122bd24b6224844f129a192431c892d0676542c7f8876d00c600bc0a581052819022e27d81bd0c8238c44a686c5019a03946e3864f1c3e0af46988f6f0ada159c70c905b1b9644dc3e48e2701163892991c1b11c3215b4a114435880e193c70c843526ee321c33e86870e961ff221ac64f1c3e1904718894d2896388c15e84b3098638b406d86d50e96389c0d8807f0c9e387c20481bd09ee34c471393231c3616ec64384b1086a1af482d80cd01ca371a991ce270c9e387c20481bd1a62056caee856d086a24b49bb86871c424c8c1be8bceabbb416c6e395db80920394aecc47d00d910d68728649081201fc21a8433089e24b4a0681050b6e152a496c151125a040c89b505b9c32372c82d55d7837a16ec1c48fcf0e863afaaeac60d0a1d574e11d8e24aba3091c71255cf8352421c0818101029e386c0d78f9b1c5d57363a58e32ab97096c7124865859a139422c845b0ac615b431c8e2f036a1ad42f2883910c957264a686c90d9638b471182d320dd571e8cd946ea6e311ec91b4cab995630c661893711f7f16642c98a40939b272c4e6858913a93e2e1988fbf00a204b24edc9db13c61a9c51a49db8d4a1a8c4ed49c79f16271aae2c5390ae1570e2c8859719453e2e3528a88963f159c2b581f6960b48ac1334b0187423e2a56ac6a3160129fe5828b1e94fb15bc37b49d7828e395a4e3c9c713ae29fc0898a7c93af043c0888ad4938f27744e3811713ad05b62e6816c9d0b570c74284bb1c59570e25f84b51c553b7606c8edd298557060ce95be9d0f034474355bf809604caab2c04f0df65592abbc053026555962049576a98712d4a6154f185961e12a5ec0d908e6143c8278060a06740cc2855461898e4bd28f8c04f2ac90b1e16391f0a03b05d49284f8b9f1607041c94e97820e05e24dcc0e928c126a626485b129e1262e29c932c92ff1c1480e4975824e25d24bcc22f04c925d61d685d726a5170e2e185770b12262a2e1c9790afa25fa1cdc07f00fa01ec1cb839b0e721bd42e1494dab7252f44a689b10cba26a24a6c9b92979250e03c807d1d2d22964528591130524de74f8974891f250c49b848f129926e632c8663137156f603f807909b156ee1ce942c91ff26f447f55b9927e26b2a5ed4bd136956de1d3839d07f52716adb8e9a936b26d434e89c4ab6f0f1c17c83faab6b030c06083fb07bd56ce1488e22ab6338743198e28ab5f01fc03e8690ab5b1cc442f4e9b80f201f4ad583fb074e3a6aad5c07d00f6469a8bac3a722e956a603e807b07420e5a8d3c39d072d26f603e807b073e469a47bc8f7137a09ac4a845c58a821712ad3d1ad224a136218ec02b00520c7299dc715267556961d082a105a60e640e080cca6c70e849b1827926d94d8e016817726c5568e13e83a12402568615a80e10141567e1d58211055d56762fe90a0a07740ec433553f8df21bec37e8b7b2a7e32eaacdc0e51bd15636234958cab331274345556d8dd21cdc03e8079285a0acc1fd55459fca04fa940cb7316d619745b7508390aa420c36e8636a02f036406b8d9e94ef1c1480b930c8a9f29dc39a872f2ada1544aa281132b3616342c492810a9e289c53195730c31153eab68a770aa2153caa281132b361634acc869d14ae29d42278a2aa50355b4aa281132b36162494085f32a51566e37c959594e61a7453d5591898e038ca76558f81b60baaaa2c6f90dfa563caa28b70ab1f1bf42c8959513e555b6ab686f90df656442cb958eab231becac88a42aadb55b437d959b19261a7464c559baaaa44ba467d55f03a6233a897c735222a3ff489782e12abe515aaccc61b0e021c8c90e88770642215431b48cf8e6a1cbc46780ccab2f44547fe912f079a0f3ca2b55958dfa564e34e89f4ab231a74524558f99661a7465d558d9b720154ab2558b88da11cc6db558983ce561e15e8220ab0b30d434e8c32ab0734b4ac0c2511a4155fe67e869d1a0155f6abc957b98ee1a7c67d55798d461a7463d55778996110aabac4d122c955ce23c847f1b7155c63bd8086aadf06c4a0d556d8df655ae654869d1945463606c931896871c148c64af58dfa1be437d8b4315ea0814948ccb3252233f2ab4c58d2ad1550e6239291186529de53b9542aad3164c651556780924242ab2c6fb2121558e34e8c5eaaa31be437d9562aa87550caa8858d0b2228ac3318a26aaa31becaa885990cce290aaa8c6fb1866198c61a55438df21becaa895432ac732cc65d8665186d550e0899542aaa31be45398a7b0cca28b2aa1c6f90dfa27dc2c78b4894ef550c37c86fd089e5564ab0955114ed558637c86fb196d557e37186e7037a06e42b848cf8be2233aaacd54b0b225564536955d8cba29c2652cca50b2e2912aa8d55116e2195c5bd555b93ee08145394a658b1216445324a8d956e044c5465559aa96555e33186592a9d555608687350e6e1bec37e93531111554e2c4859114d132de6598cbb0cae32daaa8c6f914ee044c53d865714e5553e2c88a749a0b1a74682554b8df6552caa6c65d0cc632b2aa5c6fb2a9332c432c8cb4aa8f) (q (ReplayFast.packedGroup 6 0x235e27c86831c11212602b84e30bb640e41dc8dcb11ae389470d834907e24094039814f005203c42b18dc9017a03ac1ef8e2306f6179442488390f5202dca8c8ebd0582388471592351c6558be231860d09c640e441788510a1212cc7a785a32c5a178a2f0cdc708e6183481c806709c640e43b68777108e20bc2f08508ac5b06cc0d781b51c32386c46b8e268bc312cc7a785a30bc158561dc814aa48f015c30684e320720ee4698878910a64084413931910f6491c6e584b300fe103c27a8f4f0b464e6c2b184612c2a053c31f801b0a925032b0ac0570c1a40e41dc939b0aca052c70c48078c760b2c11087cb100e5852b10c47f21b1587e01383b9212618e4b0f82291c3d587eb0f80230772588403a80771c4238ac16784f52c5703ac06656218596139481c81e50fbd587e01181b3036238bc71384fb1bf9586627284e91c5a38ac03f906eaa1713941668788a48f40e42808e2b1d0a1384284502785aa409a922c74b1c4d477619e92472a1540e606c8eb087730ee475845df867a49121dcd6210bbe58641dc8e1f067a47743d18fdf0772387c19e90391c6206a4894924501ae38741268e22a0730ee470f81b9036e06ec70c8e1b1c4e0cf4b0c91dd20721e8c7be80071fbe1dccb0f86392a1558a67f28066ac4f0b2ca7856259c7a0a32b11c61f0d0e194ab10c1bb1c4d586e6e58dc6ac1f11d4b0d43b9ac2e586487583b9209b035c758c2c31b8d0ee61dc85df837238621dcce25048a177c71382bf1b8e58843ba8767037a38bc8108057209a08ec70e96230f4e1e6c7588e3307720bac1488f251c41177eb11879b209a06a40e281c11c32479c758813d1c66583c6f243b9835206e40db81bb23ba386470d91e71c4e0ee41da813d00e605a42ef8788ac471db4b1096169dfb0b0477e5621ac4238c4121823d1c4654ac70e5621a1d6035c866504daba64132b0fc05f00ca03642378e2d2bc33d14714504d9c3a413487551dd837206dc70c8ff31c3541368ee8dc7006a0cec06b8e250696386482695e0ac3b5794713561b89c6414ab0cc1b91b953ac60dd8eb0ac2f47746e34eb1a3ba3ac403995e1836e386a758cdc71c4e0b340d48e25047e091c11d81bd1c4638c470e8e2f01ae1b2c01a84eb1d62414c427846f08ea1ad47148e2d0c723d12875ce23213708fc7124efd8d960bba357c94d019a47bc15c82dd05a6388470f8e2300ea07ac84d822101ae3bf43e586af100e11d48758e2d0cfe578471556158596137c35a561381b2414ab08c68d2a69583e3278563005657be27e8460abbb07140a855db81d641c2ae5c4e1080a1252ad9c2df09fa1b1aad8c4831c610b0e16191dd848a389289ec6d529850b0e1618e2d090256ca161d5db2bde387cae58e31129a039427e913d1c420b0c0669071037606dc70c8e271c360cf43e242c3abde387cae58e3105aa388c06d86d52bba07ac1618e291c3a56c402082912bd6477410455b39c3e57bc89e8e2103d6572c71895db01ca37a40368e1d2b62007c0178ec50c7240343e187651c4a082412a95b2abdf576cae58e311c3e38cc71495ef08d65774b0755efab9638c436595eeac1f3874ad88ee8ac1b095c712560b88c611bc22d84071c51524e2029492a27b13f4072807d1bde0b6c71380cd20e20b240de81b71c3238bc19e91e7227a1e8c7ef91fd2bfd426e4a6863b213638ca733c2d71c4201d41688e2305be38cc02c82b901b613943668e6690cb38cc36684e501b618e415c80cb0ac6113c4328e1900b206c47968e1f05ae388471d884f0d693cb60d88059067a3cb43c4901f204600441124f2d801a003c796486588aa2192958c6cd25613d4e71980bd09ca13ac2748e2d1c5e38aca9c844f1f2a17a47a942e989d20ba2b04ce1906aa389aa03c103280d1f063e08062ac0f34c427084e31c5638bc58f9214a127052470c504b85760a448259093206d58162b68e2eac071b3417656019c4a08ec70e55ffabba3872afec075058a1e22afdc7c1044557e62098f3aabef02b4059827101d6138427184e51c4638ac7178e3301164852afac40f1e75478682891e0838f071c0a555f3806a57c606c8062abdf388c12a8e24abdb036c36a850eabd70a4417655e986963892af3c4f72a6957961a38e24853f02fc16c829f060147ae03a91eaabc7472470d534b89864d2a8e3c5bb1f291abe055863b201a1f2c40386af0cfe578c7154f8d8d9618ec15e81e5001e001c0f58e2105b20a1c146828f071e0bb470d87dd2042018c6e38f8d1c5e13ac0d782a29f1b13ec0e480e523dd1abe365863b057a1aba144c6cb0c760af4151807500e6003c7108e1b1f1a08841c782d9051e1f2c14488070cfa1ac2151c2bd00b61f7c3c690a31fae07940f5884f1c3a0a3c71086b10546471c29b867d07164cd2a78c63b086a53c2af1c1a9016616c428082712bc313d4365863b057a47bc71081eb201a3e343e58ff10522201c3b68e1d0d6219f497a84c31c52457c6e395dd849e38922d8c0b31c5a5774aef85b11c4d577e0da81ad1c5e16ec70d55dd881e13d43658f4f096212cc33e850b21d6213c41645b19c5a103c31d80b30352253415e8d312bba386c0d581af1c3238bc2b685b70b6248540a5814f00360ceca0682230c3e1f2c20b882f0966419aaeec5bb1c5e06cc46b8e18a45f201c35a48d7a45e) (ReplayFast.packedGroup 6 0xc5ca0784608d0b137c71984eb09d238bc715948f23da1bcc7cd44b180b638640d8826900ea016487580290f563f8c810879f016e137c2588e1f0d0a0b7c71984e51c5a1f3c22d8f451e8211fc7148dc722be38c23e7c2df1c66139471684df00b600a47a98f3b08b2371c2318dcb00cd1a1626f805b1c3200a40108027077203342d8864f1c66139413845b1846e118419d85631d6d12c63d5902303d6126619e821e80b743ac07880291a62040408181051c3601cc24c85b1096238cc16a82e105b60b7c7118e271c42387c826837d00b61a14b1d8e2f11ae38ac75e84e71fdd1a162588e33020a040c6989136896312643428e23059e0b447108e1f09621f0c3e7863920191f3e24c86851c46040416981030d52032c01484611f3645ba258c1011c3612643428e2305a6389c1678e2106fa0b4470f81eb0b62032c87580f10052403c3d4827302d219f433f85a3096238aa342c6851c3e0b0c6e380570202386c24c82dd1c4e0b5c710837d209a16c405e807321d603c41dc822d2c661e347f687670306483c82687cf1dfa5462342d04d0b62126406581011c3601cc01486851c5e13ac4248dc714fa18e431d95b108b529f682690a32bfd21262d881011c3601cc87584990196041408180291a621f4c412c4631ef61f5623b8e308fa71e1482996270c7200dc7188e351c511a16875802907721a1427284e92c6638b471586390ada522cafa96211c52371c718915f0eda3fc4111833b029d1a168268eb10b62040470d807321d6126406580290ada118422c86390bcf118c3c245b18932032c05e81011c3604140818029004202cc0d781ad1c5e389c87482c31c66371c1dc8d310d5e15b47188f7908c112660808e1b020a040c0148021077234c4af48e1f0932033406787d31c66179c71580ed2bb6388c34281af1c5e15b4230845908c616c47bc8e308d0b00841dc8499019a09c43e98e332bb6388c36684e5019e1a1471395e91c3e040470d80730546179c71587d31c661264af48e1f0202386c039810321d600a431c863b242a116c7188f9b08c638d423f84831c5e38a471692471b8d179e3e98e3309d200841dc8499019a033c3428e272bd2387c082810321d600a469885e708c2116431c871508c61bdc30f863f1c62572435a88632046576c1108f8d1c45179e3e98e3309d200841dc8499019a033caf48e1f00b6040470d8073020643ac2b18f9b1c5e06bc2d280b71072179a3e9c0210772126406680cf0d0a389caf48e1f00b6040470d8073020a040c87580f10052009c69887470e961bdc71781af0fa638ac27385a5016e3f8c41c8ebd0bce0dec2b187d5051a38848f586390d8d1f5630f95ee8fa71a0cb1f4499abd2387c3ea87d31c42137c3428e2700b6040470d807321d613ec27a84fd1c5e38ac71981af0b4a45b433f878f0eda209424c47d5a07240fa3e9c6851c4e1f4c71283492b9d1f4e27a81011c3601cc87584df2bd2387c02d80b71fc61a1471380f1004e38ac3ea828d06f63af43e947d59c56137c03990eb00b61e3c4128789204219f424c85a50fa713ec717449989be00a400d8499092e10142598e2909f613bc21f8e2f1c5a118c23e8dc71092019a342c7d309fa1f4c08281031a6244dc01487d32c7258dc0808e1b00e643ac0d695e91c3e016c081810514fa1e343ea83b3004e1a14b188e2103d609b434d8f3e8d0b016c698867d0e8a1bdc34293eaac731f4cb1b81011c3657a470f80290206041453e96391fc60ecc07880271a6238bcb1e8e2b1d7a0df471096310d0a1bdc2b795eeac7b386cb1e963f896212b42e585beac7b016c33e868727d74fac7104a7d9a6258ec71784e71c56235eaf788d714f958ee2b695eeac731f4cb1b81011c3606b4af48e1f00b601cc082810321d600841dc8d31016e137c06696391c5e58ec2708e2b0ada44dc90a563b8fa6040470d81ad00e643acaf48e1f00b658dc05b80210772137c13880ccac73138c138563780420ee40679039019a13cc71647d380420ee43e99635819e40e4066903f89de38b23e9ce330202386c0d695e91c3e016c03990eb207e58cc05b88390fa6158c0808e1b035a00a401083b90ada38bc43785e50b4616947168e2b224a4b3c7a747d38202386c03990eb035a57a470f805b2c661e3c412878d109e00a4b1a8e2f0fa618ec718921508ba5884715847b1c5a16942498e288fa743ac35b867d0fa558d6014911cac67040c08084eb09d238bc7158f9b242940fe38a903e8fa7040470d81ad076657a470f805b020643ac01387d2a07f18e471981011c3606b41d995e91c3e016c082810321d6009c69886f70c3e1f4eb188e2103d60df43e982730cfe38ac8f58103020200a401083b909be13ac27284ad1c5e38b49678f9b21b11f4e03990eb01e21f4c8078fe3207e05a427485a31f2a38aab18c28d1df20a1aaf4d5e9020a040c0138d31046e587632586510ded5466718823d1c3943aeb1895191a625874715940521d638caa02c029004e37943278683062e5012875d0eb2a315876a8c96332c3a0c5cb189519005234c416682c51c6638843278685280b5014af75633891a58c4a8c82b9004e08dc6f2915cac635464b188e3321d70b04875563189fa546415c864f0d8d54660108e1f05920af47138e231bfa387c16584fd1c6538263a386850ded))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc19e8e2721d604fc31c808b0586371c0a1833b077238941128e2307de0f7c9aa906f1c5a40e48f58e212392386c08580730a8a1f7c3c281e708c6387414f8458844b016c70c80b71c4a0cf471383f1027e0894324864d09fa43ac826808b0c720b0c6e391eb1c42016c70c80b7067a389c0a1833b0052006c0108027077234c41ef91c9256e386c22c80730bcd0896875904d011604fc31c91eb1c42016c70c80b7067a389c0a1833b1c660a2471884b10546089403983e12bc512c609f86450c7e38cc05b833b0052006c0108027077234c43668e2d08fe58842a292b707be53bc1468ffd1f0e1484262915c844b413415182ef001e47643ee414385a60b647118e21209a47aa045ceb100b6372c04580ad0166137c09f863900b6386487580f10052019c23184590ac604f47be92b31c3e191c3ea408b89be02dc02d8e19011638b427084e509c638ac7198e2f0962387c19e9244811700a426f80f10166016c70c876d0f3604f42b18459016e11fc71885651c5e050c71195f70eea1d9c3b68ff1015a137c09f80b700420ee406682251c3e193c16e948d1c66389c7108efd076a022a112c13f0c7202dc02d8e1907720cf480681699c4e47bc710414380b6386401083b9044904fe02d8e1901e200a409f846108b6158c0b48e2d0902371c6e58143016602b409e8fe50d09050e014813f08b605a471684811b8e11e4714803700b6372c23184610ac6386407881431c5e06cc09e8f7d0ee601920a1c1691c5a04fc05b805b1c3200841dc81431c46089683680ef1c4e417c19e8e1e828700a409f845b02d238b42408dc708fe38c402d8e1900420ee482681430362389c13890e90d5e38ca0b4c029027e116c231805b1c3243ac0108501207205a471782c31b8e372c11280b3036206ac7138e1b1bfa388c3d1847b1c524c643bb882f0f9e142c2598c871d091f3e36695cc8f9700dc81c8edd0a1638ac2598c868f47371c81c84631c62019c36a87750eee1d9c417922705d90896014813f08c2016c1618dc71b9640e422d84630ac638640788223ac5204f20b4d03900b638640d984e31d62050e014813f08b6118c230856300b6386487580f1028604f47fb8f7d000651ea0a1c05b1b9504fe02d8e1921d603c426f84fb09ea13bc7178e2b1c5a06cc03b9039027e0efc7fb413f80b6386427d85651c5d02de02d8e1921d603c405b84df09f613d42778e2f1c5638b40d980772072159480f40b79d62050c711904d005202dc22d863908b2016c8758dcb027e3df43b992b31c3e191c8668e30828705a47168029016e116c22c80210772050c077906f204e418c7a94169805202dc22d863908b2016c87590390586371c111813f1b9611cc71187a31efa05a47ef87731c3e01840038224844700a405b845900b604fc7be8dcb08e61dcc3d040b780b6118c05b8f7d0ee60b0c6e382231c3e05a47118dcb0f43413403346b1a93238c2342c47f08f2372c7188fe71c5112c602d80271a6213942718e331c5e3794a028317238e54d4085416980420ee4698814305a241bcb0c81691c59088e1618dc7016e3df43b987a31fbe118c87584910446388c05681428447118c875822300c51246a408223800e087a05bc05b1c3200a41dc8d310962389c24880b30356386c16181070212371c05b8e1f027e118411191371c5a09c4719847f0d5e38c209fc05b1c3203c42b18dcb027d088e0a18e2321d600a469884610c7244dc1118e330f961b3491740b781560b7405b449180b6386407884908963016c70c80f10362124609d83bf8586586a0a1c05b1c32016487580f100520efc16a82d105a60b3c7198e1f1c4e38840d8807502861e2481c8e2d092211fc718863b15623f7c24087a31b8e372c8a5449188b2116c2b1863910c21e8455843bf80420ee4b1540b780420ee4066805b1c3203c40148d31036606ac7178e1b0586453c0838dc72c3a118422d856308c6372caa280668117022c71180b705d3426c70f416989c238cc715864f280a1b1a05bc05b1c3206c403a805921d60cf417484df09f613f405b8e2f1c66200475c408b80b638640d8805921d603c4014808b1c3e0cf40b484df09f613f471d8e2f092238ca045c08b1c360424083805b1c3206c402c80271a6258741df80cb09be13ec27e82371c7638bc719833b0923200c75c43bf9a62022c70d8107021258741df8e2b00ea00a401384611092158c27484911c660cec6f243bf8116386c084810700ea00a40138d3109ea0efc70f961d08c221242b18491067637947128e33048e08ec2758e311c3a38bc36591c70cfa4052248c05b1c3206c487580f1208e21821dfc4f505d3016c70c81b121d603c4014833d02d3050c3ff83be82871e7c811814321762ac2045c05b1c3206c41d9826901e2056c25881690b461ac4342808b1c563e5433e87fc811703c402d8e19036212c40b490eb00ea168c35886851c3e0cf44428e2f03d600a404584610ac6407c75b84911f71022e31c82e9011638ca358c4fb09ea38bc2d28e2a8d0b01d4875805b1c3206c402c826902b61a1405b8f7d1c76213c01480270f9e38cc42486390c96191c8f68e311c561b2c33f86b09093016c70c81b100b243ac3c490210052116c2318e25048a08ec6e3913b1c391f3e16f864f0b611a1602d8029004e137c3428de50c9e) (ReplayFast.packedGroup 6 0x8d43c68dcb1c4e47bc71082891c5a02dc1638e331e8a13a47148e2b006e46b402f847f0eda38c47f8863b20190a261448e2f000a050c70f82bd209a0b0c6e382350f1a389c27284e11c6638ac03f90e8858f0ee405b8e3309d238ac7fd84df000a050c70f82bd209a0b0c6e382350f1a389c8f78e210c723d4c8068f6f1fe21db434240b7851238bc00281431c3e0af482682c31b8e08d43c68e27016e43a2144c0050286387c15e904d0586371c11a878d1c4e0ee427184eb09ce38b47198e2b05c23fea11ac2c31b8e00140a18e1f00b60ee4698814902960cec2b4856d1c5e138c27584e71c5a38cc715834f016e103c7fd847705b638848328ff10eda52048af802f1c524dbc9958f44826f0cec02d83b9026e424a0a1d5d1046a0a2416f8e33000a0ba471682dd1c4e0b5c71082b9209a0b0c6e38e3108ea0edc1168e1d235a050a11ac28905be38cc00282e91c5a1b3427282d71c4201d416e8e270572030c82682c31b8e016c1dc8463076e38740f682c71c620fbc71781410c72113c11a81511c3206c473343ef8586371c02b805b036a583c429802f104e1ab2163c2c31b8e191c16381411c5d0ede03a8057006a0a440f480630eda1dd43e6876723a640dc1f782eb076e1aac42942e985120b5c71082df1c66001482682c31b8e574471886cb2ba6387480a83ef0cfa19fc3ee8e2b20424d2c8af8e28828707b400282c31b8e0a2406580c300b638ac0a1915f1c5201546ee4289851238b41dc84ef019a00944a68e310c8e11fc8924289800a0b941dc95d11c62253406685b10586371c7188005209a016c1dc864f09f613d422b8e331c5e38ac117822902a20ba414443ef857657aa174c1b31c3100160028e2285971214a6f4005800a0fba163c47b1c52118c1618dc72c5a491a002c2e9000a25341dc863b0f4238ca14fc0350f8100163ff8e33129a0b0c6e383b90596387c1639063019a388400282d3201a389c3e38ff1100220e43b6829f058611dc6e342cb85961ffc719894d0772417c26f82d1129a016c1dc906f09f6114c7168e2f100600bc7b982332c3d200e1618dc705a225341dc906f1c5a11d436490392be21ddc41795d485970ba43ff8e33129a0b0c1dc82c720c60334710800505a6403471387c71fe2200441c876d0586371cb0582c31b8e0a7e033829f1b950b1e165894d0586371c1dc80cb058e41bc27d84f51c5a38bc71586c908ea24b440381af036a07ac70d8e271c420e3c6f881e71c390b1e16182c71b8d1ffe4a683b90f430b5484c4785ac0a3862356c02d080e103c7148e2b08ce530a2d8ce230daa413427e84f51c6638ac2d881ed03ea38743568e208b6313d471584fb1c5e13f4719904d00b608dc2d89617051311d414445b1836606d4b04428980ae01dc16084df2562414c6e8802f080e3dca0a0d09b08e613ec02b83b91a62388c14484610ada2c7c70c8dcb0f421db4810879b0f0a16c470d807b028203323c2d03905ba0b5c16f8e271c4238cc0d880752a150a262038e29006e103c715847309f640e40318edd0daa1b347188e3305be1e120a0c7ff00b60ee47118e25028241cc6e5414180b6050483a8e1882831db43e688031c4e1e6c05f8d3103620a2419d834d068605042b1938c8513033c05e8289046e581c1384803817a08ec70e80cf07720d1c11b8f1903ca412c71047ffac0200d406780628ffb016c6e590251c491f7e15e904d00b60ee4810902300ce12446e5833b02911f56203904d2bda143c71886cd26e238ca3e2ce29006e11cc280805d0f9e3b7471587a3091646b23d1c777105e1db43cd8473057a413402d8d3109ea46b490a8e350ac638a4b178e2f0ada38646e5878d1c4e1f3c3d1813d23ce575c64347a3816606ac3e58e1a8f1b38640d8905a8f0b1ddc417876d1026138471a8e291ba21014833849528da38ca321c46d1c5213bc71a45e78c8219ea1a7ce3107de388c71280ed209a13cc321834f1c421db43e687851c3e0b7c2f3434f8586371c07684f300b60ee4698878d00ce018c6e5802f006e421c0a58e29069e0d1424291f921d91e362368e290c8238d23c2c05b07723fc480690650c720cec8438e19067a389c17083f10d8e19f485f4643877254322f3c3b90c86523411e86c71c42387433e91d28963101c9b843efac1a38c2163c94d209a388c81c8e2d0772017483780059b8e413471182d11c3e0b54719863b059e388480687c7107220041698e27000a0a7e02d83b9029605242b1856d067638bc75c886f0f8a0dec2d18224800b38646e5904d1c460b4470f82d31c4e0cf416a8e330c760b3c710900d1fe21db43e38f7d207238b405591dd0276158c002806508c611bc91c8e288513015c78c922b1c42387403a82c5006a3f52112cfcf1c35050e1dc948d1c421db440f894d019a417c16f8e231c661b2c27482c6827f03bc81340b780b6008c00c8025129a38c4320847f1d99022e8e4875b1d19016e02d8e1900b243ac698813f0c72022c05b8e1f0c9e191c7198e310286386c03981ab044a1e34427909b1c461b2c35a4225827e02dc70f822d00420ee4b1a4143820e0424b0e40b78586371c09f8639016e0cec02d8e19005234c419e81431c4e389405581b3035604dc7178e1b09f60fc40838109239238848068ff10eda209403341438052008400d805b1c32)) (q (ReplayFast.packedGroup 6 0x371a0fac00504e2033c16190cf1b8d05a60a18e2302a2386400280cf017e0b0c6e3805710a61e247ea91f70eda408c003856300ce0884231863908bd02de0a88e19000a033c1618dc700ea01cc0578e211c36484c3e44011800a02dc00280cf0586371c02b81511c32389c0d881690f12408c3cf88530eda02fc0fa8e290512387c19e8535093218e400888610ac64302144c1511c32389c0d882c31b8e015c00280cf02d2214c3b681f51c520a240178035054738740f680050172016c6ee428982a2386471381b10586371c02b8005019e05a4429876d03ea38a4163827083eb00141618dc702c209c20b4c1511c4e001406782c31b8e05a43c68e1e82d300140b482710586371c03a8e210006033c78c86391c4a091c71886d508ea018c3b6881f0c9e1ad471941699c4e0a2470f8169054638a402d80751c4207d403b8e2b000a528c70e800d0676054470c81b1019e0b0c6e38dcb05950b1e1618dc7000a033c05f82c700c50b2e09d8fe520910a8e00280b702d201dc71580751c4200141388005019e02fc1618dc71a6211a47128343069a0a8c3ba87770ece20bc1238e310daa57b4177850b05da182c1f084b3051e07749328f2926ce1a24a0b86f685470b0c0b08dc682d3054470c81b1000a033c1618dc700ae214c3b681690546058471442a382a238640d882c31b8e001406780bf0172016c6988e2506860d341518e1d006a414c163c4750d610a8e0f691e08513054470c8e270362001406782c31b8e44a4112c3bf02a3001407582c31b8e0544239816982d238b20a8c2a30ada38bc1618dc71c46054470f8005019e1f7c41581691c5a138c30685090a1e1f54af68dd10d9a38a47188e2b1c66058432087a282d303b4002415180b641d4712414381d6001205bc0eb1c4500160b4800509f658b471740058586371c1128dcb0586371c00281431c3e05a41128e190362389c05b83b90356386c03d81b31c5e43a471986af1c62054471686cd23de388415e904d05121dd43b395eb1c4a094470e4225844a0a8e02d9614851308940a88e2d0586371c002904d02c2019c7148463046b101c22c422582a238b41618dc7000a050c70f904d0772089471391ef1c4208d431c900d1fe21db43fe90ce846b0894713816902a238b405b82c31b8e00140a18e1f209a0ee411a8e19035606cc70d8e2f00f643a46e58e3308e61abc0338e311c6a1f1211ac2251c4e158c0a88e2d016e050c70f8005209a0b0c6e3856d1c5e1ff4239860d0bc21f7c715882b0a121f546e8422582d206c40da878482d3054471680b7000a050c70f82bd0586371c826805b0772089471081691c5200dc234816120a61db403b800f1fe238ac10f84f5067647bc713833d210e38620b4c2251c4201f40a88e2d016e00140a18e1f057a0b0c6e3904d00ae0ee420381690f1201dc71584f523de033471382db1c6608d431c8865086a118c7b7423580ee38ac27a81431c3e38d44d3863b1c6105a61128e2100fa05447168005077205a411a845b23de033422c8e2705b6219211ac16902a238b405b80050286387c82684fd09ea38cc71586cd00ee08d422e863905960a8c71342358ac600140a18e1f057a41341618dc700ae02dc27a8e2b00ee1e3c42884fb1c5e05442f28e2c844b054471680b7000a050c70f82bd0586371c826805700ea47ac71d87890c72213c81081611c52101c0b491ad1d8a38ac719867f0d9a1aca0b4c2c31b8e00140a18e1f08c61f7a0b0c03708d257c20a8c0b7000a050c70f82bd0586371c8268057077213bc0a8834f129a033416d8e2100ea05843c491eb204218e48af95e082c3054427783b9069e253406682e11c4e06d40d68e2f2646386a0a8c4ef0586371c00281431c3e41341dc823502d20a248f78e2102c218e47a28e29006e054441190212046017c09b906482a308d427781610c72116c20181511c5638cc1dc8169051247bc710867f016e016c6988873092a168c25990d70c2238bc0d78e1b23f63d320b0c1511c5638cc27783b9046a05a414491ef1c4219fc0a18e1f03d602dc00282bd00b640343e1900f104209cc1bd85250966125c2d18161044905a60a88e2b00ee13bc05b80050286387c15e904d07720b1c8f582cb02d10b1e00281431c3e0af482681511c5601dc1618dc7016e38cc27787d3058e38c431c8642859702dc00281431c3e0af4826805b077214d419d833d21250b1e11a81511c5638cc27780b7000a050c70f82bd0586371c826805707721b2c31d86af1cf20a2671381b51eaa38ba11ace33016e00140a18e1f057a0b0c6e3846308fe1f7c71888630d9618ec35a41519c6602dc00281431c3e0af41618dc7209a08d47138151242a46b4231847f1c621e34a78856d036a38ba0a8c14307723fec00282e51c6608d41718e2709de02dc70f82bd0586371c826805b0c720a24231844f08fe10d43c681510fa61c74aef96231f290a260a180051c6608d471380b71c3e0af41618dc7209a3dbc2b18f2d1c3215b471781b5051238c423b94f0851308d47138f6f016e001482681431c3e0af42b18f2d1c3215a420784ef1a623dec02d83b902920d14712423589de02dc1618dc7000a050c70f83b923de1abc7108e3108fe46b431c82cb201a38a47f880370eda11b4a4040b7800a050c70f82bd0586371c82683b909be) (q (ReplayFast.packedGroup 6 0x6fc0c04e2181c655d270fc5cf0ac1387638f8ea2977f0f5c5df4e1b874650ca70cc3172811380e27293a09bf71c0490e4df780364ef26f8c3cd271124b600d9094893f172c24f4575925a15d26f3c3152679023e047929e9bc3101c208855e9bbb47fca0d4dd79ede48e426c4dd58d161a4427e9260960b2c141324dd181be45923bfc77f240a481a6e5c0df242d0b0e2dd82c2901301444044dc7825604bc02991b09a6306aca7b4cef852653e2671c3a3075e5092670c04f0812132c21f4cc189da537a65fc5bb1ed9329616d868722ed3246092811f247521263af884898e717548c74c7186d61f263ad87c898b307bca824c4fa182122a119c23303fd30be1848914820b052c07c810524912eb62e8908c97571c649a2831307aa4afa5b4c22f25b92c7e2e8918e90bf19d442f4ab18b9e186254ec4f300b52a6e88a805b1ff9221644291b6830f045c0c34a7d89e614a2532c7c320461dec3ee80d30d3e402a520cf89029128862518a20947f2a6c34e8a9c94431cc4348868f0de21cfc2de499b8c021afc96445fb8bf6129c06685ff8bfe05b24ccc719282924b64968581147d24b649685850b2230ba496ca1f0aee288246bc369025d21fe29d888f0df622cc2f4942f2292545407d840910fe422c8a88313265646b2442cb690c3121ce07581e090df0c742094865ab3a12c48d84863850607fa430c25d05bb0b7411b41eb83d64822424c3a506e62122427c15f076a3f248bf838090930cc4377872886cf0f2c1b347c98f921d4241cc539233e15640298407087d0cfe7db833e90670f1c3e4934c904b1d6c1ce923e900f17f42a09196900718b44384801807a108ca6e80868fff050c37894d28ffb00ac9a447dfa73a30d420e8c648fab0fbc3148fa3003a04aa3e9c53b0946459c2af47cf8946459a3e5c7150bee1b0e361874c8f931d6c200944b0e9d05fe0bc817f038616f2007c4e9001d1f1e20984588f8b0074013812c8f8302f498a47a38246047491d478d865e0e1a3c4c7611d1d1e1638a87508ee3429c3a844278c66019482284268d8b13b425543f781ea0fda35ac4e71ba91ace07f92cc8d6303ec0bd46af81f606dc0bd46ad81be197e02580a08cb71a4415a84f91d850016002865f0cb6199c3308d028cb7197c32d8d0a8d5717bc0b6465b8cbe196a145c02b050a0a2c16d922c8d0b0e3c2dc464384fa0e8415a463baa2e423210bc123042d1796091800c8bc30eaca0083368b6310e490c456b8e62137229ac3a5294a0144a5344538d3a337a21ac453086a337a229c70308a63ff465e84358d3a10d224bcf071e060df476744958756084488f4453892a10d4229849719c50d9e1d2830b294a0d9c8158400842f085c00644a98796445224bc4970ba21a5434f8c72892f1d6436186c50e061c1434a899b19822eb42f9911507ba53f4066449588a61c0467786950869114e38187010e0a1ae436086bf133233c45d58ce1197e17cc3ac911507ba0334229869f18e2174430c44538e02147434f8c70886b024c67243ef8052007c09543bf877e04440898a8a877f2ad40878b568687488c1a185910b2e32421dcc07f05be49721dbc4ed098e12ba1a8ca6519490d3e03f84f71bed0d36569810f16f50d0e91183431999078e28c81e28687488c2c58c9a85d331d43518cea85c71a7c34e8c6e85c306dca9242cb94ba1a7452f42c78d3e3e3a144c28914d6292c2b98a588587070c9c942a3854639dc0ac8de08547055c0aa8dd685130a244198a40851316249424271945e28cc2c48a3c844b0b047ee422187520e740bc421f8dfa516a10ec43329fd07d61d6918882d312a4345416784fa1a420a8c02d0c4e0a0c0a1c4a30d21050639884d509b604ee071809e826f06dc96a942101f64d0205bc3a3290502be27181b510a5016e1708dfa805f03eca4e4011874a529a007c40502cd00166278de718b2317a001c00501d6388c00182bf1c4e0aec71082c11c660af470f95e51e49000e0a88005019e0b0c6e3800304e2138c272800f1c5e38cc70f878d2489003e1618dc709c613947178e330c9e0502006c30d2971000e11280030022003c70f800d06a2001413881511c3206cc71781ab1c360b0c6e38d310282453cb0e400d800a000c0fa876d0f9a054470c81ab1c3600440078e1f0286388c06780bd0586371c02d83b9005e38840069600805f380c0e891c8801b07a482540038022003c70f8003000a033c1618dc700ae3f540178037006a0a8c714400382a2386400280cf017a0b0c6e3805b077234c403a807700e602bc001800d1c4238ac70d805f071e1db47e7879b0b6a04ec1f690dc801f004471283f10586371c1dc81691c3a079c00280cf017a0044144876d1fe2087c19d800f0f9a050c711904b1c4208840a88e19016e472410e81ab1c35003e0b48e1d03ce0a243b68ff1043e38940088005019e0b0c6e38057026e214c1f8800e851305a470e82c31b8e00d40a88005019e372c02f416982a20b0c6e38dcb02d1003e03a8073001e388470d9213043d05a600280cf0286388c0b483e10ee207d20b4c1431c46004405b816903ea1db43bb8ff1105e00140a88e1904e206cc71781ab1c36004405f80b90586371c02d8d31229e0a241638e290f9e1f2a163c055080e00b40f281f3044215ac31c90c08513001413882c308e6) (ReplayFast.packedGroup 6 0x2e2c6fd8c5723be1ae4a9c849d04ee12545a38307258225ac0498fc7022e462c5514dfb8d3a1a9457985311bf62d1c37e83ab175a4b026fdc3071bf50c26184870518ae1c8c35c953910ee09a494a5403845e38ea8b1cc550b22289a184c7010c360c248b153eba9661a2a9f0d3a117894ef67a791dea20f1bb4a0b9239220d4ebe34e8c2aa7431a745e3539d86ea40d29cdd2051ff94e4e621938d8d3a31129c4d38118561a7461453818d3e1a8c62952a987424aa2998c27d2662059a9bed37d071e534a9bec4a30e961a3a934d19724d21bc49bdc5cb0946050ca7985c0985b30dc6168c548a8f151ca54802c8d07171c2f686f10dd616f43418c4082a310fca69817702a14de684486f6a5f717b424392051881476e35c9476988317b48ed4a2d87ae1b043a7463b945a31020bad34d0dc60e7497d817702ea18ea798c6b91d1915262e584a3232e1704798854902f110562fe8570881709e42ec809d26f2102c20a84daa6f30e8c70d802d071e50e284bc0792b7e00b4818cf1d04db10c4a3540858d5a06740959097025d00ee01d829503d20214818826ca6e315bc38e8460a6cf048ca01534b81f2052a9a4d40702953a462e88e90a6334c6419b41f5824e07d437a950ea683043c7e3533d8df6513a995c30d235d46962e491a4a6473fc43b69480a6331bd42af5315842207d296ec12726c911161d78444a5ab1d649c052d387664452966c19f21194afe09383ad2a1e1bd419952b78dea151c959c28307314ac60299378a55309f48cc83970dd21bcc39d92a18e8245f294fc6f7072253d2419c39d078e4d7c419529b964a1a9c64145378a6e1a3294cd2ff0f914a1664592658d161a4416d94f4a4c70b6479f47ef8fde519a683c4b910cd31766838d0918ba3442930c07b2535497639787350c31491e27a951b1edd49167ef82b6a47f4b241ef4e4b80e201dc72552398b6e13dca0b522f9e3a157a1a1d37d287d0a261a18288a4571a546845217a42e1822913c75928bd489637b85478a92151c016521d978230941da8bf49f6f1bc47db52178eb21d3a909c4e50d9a143a907c0eb07ea0c025bec5c70eba150438885e916fa15c2904c1bd0c3148163ac94591d2947fe0b384f922f947ee2cc858114ad47e678f8d0119ba15cc65d51f78c4e09ec346422382ae088a8f6c3a104fa0aca46dc3ab11b547ae2bb93e0a3cf13e4a3a513d81b6119c89e51dd80fa498a8ecc5651a613a5e0e0838d1d2d470e37d90f8a35f0f1c8cac39d07254646a098f62a3130114a99435586aa0b728bfc5410ae12e9e593869d16612e561df89d3022e27d2502cb95174e28142bb89fa974f15e42c88ba6972b27e45ca858517392cae5958b310cae2c9a8b6c74f28961d428b3d1ad0e3615c2626c0ef0a5128b62b18c39189a15fc516514f8dea14f429f93ad03e9310661c8a591882165466644d989b2489426a514b813a4b9a56acad5190a1a9c5934ad58d4a2b5289bc6a50d465312894c27b0c4e50ea85dc3af2175445e8db856121db14fc09550eb84f6437631381fea1af548ca2a50cf99da1a7467a433f867e0f92866c69d14853f7e1d78fdf074e0772860c15f0fe142fe0e1817c9f6b3ecc7da83808fe30ed43f88380a1772b2c34e8ad2a14f1c5c203850308b5402e5fc869d17f53ffe0698fff20152f9e5f4869d17cd428e2039412a13743c46455099a0722fb25b2cb670d3a2d9284ac69d1515424e34e8b36a0eb4dbc01686271d1141ce34c8b4ca0cf0064a7d5065980a1a74604505b89f212aa826c3b50612470a825c7170be61d440dd87708beb17d44eb5049825e388c0954bf397e61a645e750478052007c0995045828a042a81fcbcf0d462fb281cc69d0d3e2f2a815c5f31fc5409e1d787390e6e039490f501597fe403e34f8c1ea01b10d47e34b7d83723f8a0c3c15f022e061a599c15f26f640ba547cb33151e045c5be4fef8be642a27f6c0730b4a139c9cd4fe7841a084c0164fe58a7246da4fbc15f021e27da7f1d4fd03b13f7e1d783a70e721ccc2f994fd03b22a360dd952093ef465481749d593aa2a34088810f16b1275652589d5022e27da7dbc10b24750d361a68a7a87030ed41c046498e721ccc2fe924b0e2e1d443248fb69f533a5c7d481789fbb1a745a74c618b2231827b6c36f1ce5192638f85410e721cdc39985fd2b3a1d447b683db0b7a13e43418648830f514c0c34fd597ae2a6408b8b3a9f934a643da4f538a8217f47a9924a952f2f54a398a968c9319243634f9b9f3629c434b8a789f73026c0954fb783821dc27cdc69d0d2a29ba164ca350d3a28ea162c2c9058a3b8a7c6c9490b793db62a085fd24961c5c3a892eb03823a5a7a9c71722a215c279fc6ef0dd21bd4b1245038c0a140a796c1032bb93c9637986ef0dea38f494795050ca53c1e9698cf2953b03b454e4499859212624c5c6fb13153c0e1d095109dfb035c0334edd837a445a767c4e520cd37de0138df69d7b0ea49544eb78ba650c26f8c0c71be1058e0d681629d6312d4ae54ea388ea57ca742c0ef14f939e632795b29cef17549d74e6786d654ba71dc61f2a3938d6aa595609c670344a744e31818254f2717c0312a1138b627691ae9c570554a484e298eba4a823e5c7590f95389e2e491908d5b067435646af831e1aba712c07129c9388e29c95148303)))) (q (q (ReplayFast.packedGroup 6 0x2bbe577809d1e1d2df61b888da95e3045c7e34aa386e2236c10882f90246099c75e806c8d7b174410f46bb8d761af406648658d7613d48ae483d9ede457234dc83d0b59050e0a1869b281e0e9c432496baa0e1d3a09bc96b026d050e0a18c5295431c5441941438d36050c37d938915e228ae2ea8f8690cb1a6c3ad814323864e2234dc1430d3628ac9d78a2b02861d5c432869a945728ac5c68c4b1457050c34d8759274221966398c528d371a6c80547cf8a724ec234dc69b02862a844328bc718a628ac5518b4713ee311429d85c92352316c3e7914290cb501481a836f0d3a2192550d39d28092196a0290ab0eae1a6c0a18b7d10ca2f145508c4321822e1aa18cf1d0ab5505e2e48f52a40b48143a65405a80a505c5c6cb8d18bd505e625940582860dfca028c5f281330fc2c28a2aa80b050c1bf869d0aa54f1629d91a9228e53429d7c7572743503c8a183a1238531ce37d938918e62bc29cad34906b54d7617982fb01994cae38a86b90ea94c0e0dc814ea44f02fc06481d885eb05ac17a50698c0a0332787c5d72352156c29f8c2e9e1313cc26b4e698eb60fd48b648ab91563c2425c84b51cd13c2678484bf1cd522ae7368f0f09763c2a34dc69b0752050c2eb86fb115531561e595b525fd1b0e38b86050d8530bea1b81a697f30ea46384aef8bae46a42ad85610a7e14f4a1b8aee96931d449ae874e8d371a6c0a18b490eae02da513d3bb12d1154e62a8553144d2d2634d8143185e317c5158b4907462fe27e8d30d1bcf08049904c2f985e312e34e92e0985f1a6c1d1906897f3175ca32469b97f21a6c3ab932b02852ff6a70843e97f31a6c3ab8c53028644cc5784bc987b6489a5becbc517f22e1c61d8a27101b0ed44068c2e8d372df49ab869a971b28ac5a4c59718952bbe958843e93b3128c8ef469b96fa050ca02869b0e32050ca0493b9024a047c2eb86fb0ab2450c2188809005a503c71e8bfa8d37050c9ca93b9021a1a6c5e48bfd169241345c6469b96fa4e549e281431bce50249dc8125023e175c37d863b0ab21814a70845b101200b421f8c911c7a2fec9818aef0b2e3f4434d89d895df1a945774de7a75e2df438c81430bae1bec31d919f0a72395c08f81250ab2101c9fd88091bce07dc33d8ec522de41049d0540996fa4b8662a92e1188d4c869908444a80f08a477d4bfb875e2fea9d7cb7d02864f149d794058a7218ea9e2c7170c754ebe0a193af024a047c9ca837916fa1bec9e28809005a07dca0293e10c7615c47f481c50eaa19049d054059dc2050a9f0c67b27ab098c9cd825ea78b1beca708ee0a75f4ee40a153a184c6097c024939b81ce01b29cad38702854d468ab9350a70f175c9c0c127229e156a995d133281d2df65be9069075e503a834c7592906050a7e0c0c90d8d2df662a8a2702860dfc2a9c58518750dde3ac85d70df63f020a1c1430aa60f1cad58b7d06ee4e524e4c9eb13913cde3e2833696fb2df46554c29878e1d6c9a693870e9d04de1e38371026e209480e82ff03b52e2e17f906896fb050c2a993cb0ae925ae09b81758bda05d209bc3c724a24cac1868371104a46f417b813692d3174c79b464987aa44522a9d5850aa6501434e93a10aa71924614896b0aa617449bf939b187d154e4b48c291546050c3249381168e045c62987570fbe4e6c61f85f325ee2df45c58c4528e614c42a9539b8af228aa9c0ca2b0af24f1461f49eb822e04444f5537f8e1a4b062f9939a9853192434e87570df2050c9c08af1231e174461449698c921d5c37c81431d7e450c4b451638c4a4dfa4b4c6f902861d5c75f93e08c93458cab1864925821a748b14649a71219242f98ffd0e2e17444b4869d12d648124b4c5d112d14a4e844917c92d325a49024a2184fa28828a1c6a3275d19268a1864898b71a5c34e8c5aa287315c34e857718bd41fe2f691969e6f1d649ea4c578d3a30fa579c39f2119192662a85771875050e0a195848613043c83f414386124e242e581430c924a4c579830902864e2432485cb25262bc2324d38902861d5c37c830918ae3cdc8a18c4b0b961cec3248573187d450e34e8c57188e3cdc18493890b96050c3ab86f90e7619242b98c3a9e6f4e240a187570df23cd457981430eae1be49c48f3515e1315e9c481430612172c38692fa986b0d24a664c2ba28617020a1c1432ac6315c6158309186a4b042e5857725f61c5c61f4c718e3231c2615cc57270230aa62bc69d028731546198c5706124f840a18c5298a30ed45a141438eb217b42e5869515e231442518683232e17040a186ed1e6e53cc74a53e1a70230a29c9c28d2a0a0b643a74dfb86e640d2184d58506124e249f08dfb28112bce5798c529bf74e4c3ab86f91e6a501c6fd8b47030e2a8a6fdc6f90eae501c79a869d1bf62d12a03d40728135024a07c69d15e71a94579540995e2314aa03c6f907562eb49d0869d280b312c2c58a2aa743311c2c58a26a71b0dbc81a43098612561294ac75b1e0131c61e58c709bf7061c5504309a2c6558c9c4830922c61a7496085d112d615dcacb8c3e86cf1c641b34c578b12311a184c3092b092fee04e82b486130c245fd8c570d2e316a62bc3090d3a2fee629869518a10c268b1938d2712458c9d0869d18be2fec184800523be1ae47b78ffd0b12312a184c69d18be1a9457985310612) (ReplayFast.packedGroup 6 0x48ec3e787fd043d48f61d58dcd0dfa10c421c9401247a15542f04f2584224a3c11f9084843f1c54a3641f596463c9459182111916175410f84330eb207d40ee55d18e42573e74b86a514fd51b691d946c98070eb460155cd86161c741b4822f06c21bf40a293a92759572610a8053067156ce37a95b19cee565a9c0c9752701567661f93ad0671565e1878c3f0b625002ac2c5930b3254a2aa9c3d907ae37623c2c3d928561e12aa7c371074a1bd429f853d279d533e21b842f187e3c7492453b785f2099a9dad0fd0c0a4bfa98ac3c712d533e6114955294af4c540fa8dcd061e10dc52b4cafa76a4eda623ccaf188e426ca678cf92a9d533e62394cf195f553c3318695195e1644537557584222c8aab1c699180155860d393f324c1471615491c4aaaf0dc493c554f96ae311ca67954e9847307c32c8c22a99f173c6458519086646ccaab414d829a533c29f9248aa9f2d5c623909b1995552e669865919ad53ee3ad94fa9e4b0dc41d286fd04220be462991bd1e4a0abaa7dd1c3191549e638a87cb29f52d5e7cd859116ad32e6aa78b9a96af49e465c49f596ae16444fa4ac7aa96197456355579f2a1352aa9c27903fd501ea038f1caa9f164450152fb8e2a4beaaa5cacd0cb22b22aa3cbb30b122e6aa66c659299955165cf858513fd33e6331869519f215f46685185a22a46147fe5541996254f62bb8cd2aa6b2d9ca97c58916ad4e1e9c38cfa9f7310cc2ea8fcd043a46cc29e853f1f724b9aa03c279280d547615e9000aa3710cc26e53d78ca653ac9eb4ee98c663ba2a8cc43700a215820e2c1c50ea1428630390a0976b1c143808bb4aa2b40a49868b7ea94f213433551198e2e033488c9546a61719645284ca3a616328a5d0c70117413a5eae194a6826b3a5c0e081350665544e21b842f28015446a898215041e5442a89c3ad22560ce40919400aa230eb49b3940106653cde1878f3698b70e7462d5439889a18225d0c7030e0a2e827c6c5c70dd63e32623c1432872199c3348c470b020dfc669550b8bda3a5c74a4c478cce164c62347cf8df61f3aa84d451222953eea2887c8a9f316042c68c92a873050c3338669287153de20d8c82a9e702f411693d0a80b16642c68a429f1b1bc42f68f8d188147ae8f59404a9e31c8414454e985aa0992a72d3f502590d461a8865d19515386133834704c138e62fe85c91c71537e2a29444a2a717f48a947638ba61d843b154dda5ea4522a66d54f196932a6aa98ca90b2e2922a1ac0ff286933fe67f858919690fce05e80cb0a4d0fae1f583f2a98b03b429354458e3e5112a61cfa327e950fe38c83dd0bf21d4264ad43f2a82324a4e7cb070d4e318a041c9cf146a020c4f14a45a98632542c28a44a98716442bb8a528a5f14bc37054b9a1e24c02a54c6a718d5529e53185891485526621793faa91f3d1489145ff8a8217faa41d43529b2122aa36cf1d0ded514e37885bca82b1bec29d86f6a7672af401653b18df63c74a065077886e122c022856099474ecc6514fc587b603321e9c04b056d0f461e883d301993be61ae836107a244626e3cfdf0569326655e9076987f04a4a364c33987615dc6194abdaa26156a4e9c9d313da16145a849d38aee16444f742c7860e08047e241058e420b1c08289d3000a196433187212aae32d4878949894af10bc01649d3858e199c0a1844f020b0b1c33181051017196466b858514e9041616386631016520c405822f0e3a523c32a89d3294e0c2c1b4835d06c2071408249d3901608bc38e82c70cc651ec37e830b06d212541ae8361038a4d2430f8b2290170b1c331948f1016514ca0286fb0b9e1a947328b129017274c18f8183045e1c74a4782c70cc6199ca298c3f1822295c08785911932371c661945517be1a945898ef907660f9440586312235274ea4782c70cc625344e993b11579274e1638663282a16144e954a7a8062db2a0ad415291d52762969248a9331a8c64444ff9c8e13fc92c549189fe0b54066548f858e522e3318ccaa9072d7424a86a5162551ee2bb8b56a327175c37a936f086e464aa02cc990b22295a665d4051996161453454058b2e15f452b51b58d4a2a0a163d1b5280a0b1c1bf94779962164453854398b1a32c2163d4050e4251dc00282c70cba50e453654778cd2050c2279405a80a51d6a198cd2a8db048401654058cba5014a32cccf0b0a29b2a2dc5f91d39501632a9403280a514e32a94030b0a3e6a97dc5c725f550fe2c2857714853be6189836528463be26e3c5c70df646cc8d48dc701f64fd430f8416a877164465852058eb24812a1cc591195950ce2c28a70a82b25349d8c7cb1792462a970c5f91e4546d69708cfb236a4ec29f7c4ff273d4b869c4865d27de19a4970540f823e48baa02c69519a10b1e87882c6a5c31c8497085970afa113c52853ef8b2e29b2640c3c106d632029d8c69519f1386670c9414988f311c3348cfaa75f1a8458753a18d422c1a9c5ccfb0d422c6a9c4c59714e14e1e2c48cb0a65b38ec794cf292a6d46d632a8cfb0cba500c67b51678b1233ea8a7c3a127dd450e359932ca017150c9d84f0f81f604b275ec4a1028131ce086950e98b70f0c9b64c53861a0dc48de48858a72173c44288b2989746d42a08c43271531164ba914e9887455c8b34bc78b9e39925e2c975270d2e3617c94d52545)) (q (ReplayFast.packedGroup 6 0x38325a5ce1108d23c325a2cde900da04a419c43d788620f5a5a1cb430b2a15ec52c4b4394d6160c6664af38baa0e94aa7946b0ab610c40909319279d29960f38a652b0d188637986210c462bc661f833295a347346fa9312957737ec2ba4aaf86620ccc44dc0511eb104e609c889a92cb3c4c707846f1e151b0e361833891373ab475486cd1d4122564b2889b0b02225242bc8570e452a9e5538c0490ff53748d9887e94a316642c08a50955b19dc90a487f91663f94a17818f10fd2a9e2bb8c0c950f327496085771979299e564815f19d529568eb923b28190b3e2228bfb059e5892523c2df0e9d28e698e8b969403171c84644158a821c5c20a49ff8b26050a4f8c30515e1274e34b86952a811c262998708939b53e461948a7843a229a484c8a7198e164c61d48a78b02050a444d2510ded154e18c827907322c0435843d7a6320cca0a6c553029a28042c285990b222e8c5c48b9921e22e420a6c553029a0f5c4448a470b12299c45392c10ba228e2444c3d70aa605341bf8a670b2628a48788a3887af154c0a68a5527ca0f5c2be8a2914ce28e4151c759086650fc8e1414d8aa6311c2c88597029a0a8c6038ca725a62d0a151c14d0b2e16642a9837f189243c463c414d8b2e16442cc85850aa61c146238721181e332464b8c3d18a2173c0a686fb0e462f7443b87e505462aec49d8af316d90a8e5e2837916da3ecc086815526ca0a8c2448eaa8aa7154c4ff855311121a5465c48898b32154c4448a8721e22b42444c6972a89154e5918f9b188e24242a9888916860ecc34b9115192924262a985912549154e44493310aa5222693d85970b3216140a194b925e5154e4e98c47111224242a994a10e0a1c8c43b87e51f661a5c5444553a9421c14623872310ee0c147e3810d11661a5c3f2872126da160434c85531f7228d2484c8890e42274c3828c470e4621dc3f28909139a532ca3989f0921350d42ea8e8a9113274c3828c470b222abc5a2872310ee1f9444485d10d322a9c49d8b4a911316142c88aad1112242496048898b0a16445568705060a3f1c44492c0955b1c145a892af15592d1655785990b0a274c3828c470e4621dc3f28b531166043434b8fb3168a3ee48394b538e0a1c8c43b87e50d2e4db2557c5970b22274c3828c4725562abc9578b52a557311c2cb92ab0baa4c02957c3052681274e1d789d30dfa373c4e98bc50d2e3a5a4e9c3af188e4abc97894af2b2e174c9e695a52582274aad2cc47255e4bc4382872310ee1f9443e88111fa23a2e34a8e8aab2f565c4f689f18b1227c2acbc7050e4621f440888770fca1c847e8869904e152be62383af0df6175c6e79435a86a528634b89f2a86b1c1439188770fca3ecc086919f260b1a5c65752f1988e4abca1a859125e21644382872310fa204443b87e51fa24c1293dc5970b2249eaa1acc470bae4aac2cc943502854aae2cb87050e4621dc3f294a1233e04347d992aaa943165c2c292f2a55f52bc2c892a50b2e1664957814327ba5282ac6c6ed1d29530e859941d27f12e56a61812c877f2e541df8a48aac7174c96054d5a58203148c2516f8d8e45ba834c4472801181e3039068970f1d941044a878d2e2e1a4f5cf1904b927264f589c9150d2b4634a8ad085a30b4411b54cb8d2a2922a57c6971431528634a9562a87f14648db873322d2579c5585435a7ba322a9b6cb5b157224ec5284a79855e0adc78c94d4947328e434f8a7893ff1a5c4ff53638d2e2eda998c3ab26792f4e0688bd2a6331bd4acb52c18e2e4b0262ac3c718a9484e06d9212a14f429c9e94cef81a233ba931c4f72c2129162318a44a4a31bbc98c520f8aaa50d28a1c3a1266144463ad83669f170b4c90745038e2e140a76ec0ed1db937de0148df69ec71d64a1f4e4b80e6392a796c38b24c539de1a98f2c9c3b14f473b4a65857a299232dc65b0d1938160148e1c99b300c47024427806a109a629c30b1f15310e03c95a497ef26f4a654bbf818e2efa5e9c03d22212df60d794ae8bf715042fd43f782b20fda3e9c5cb0fa5124615e8490948b11d4ac64a13948a3362508d35f29412826ad493628ffb4d7c9b6478587424cf2361c05321e9181662987fc8bcb17942c8858d14211796509859917ed102e20585770b222822205ca070b0a2f4a1ebc5990b0229520facb2304221bf40fa89bd061a003464583d70bca2fec3d1840b0e2a1bda1ebcb23075608445be8f371916574c0fa800d061a125437e8bad29e24eac62183d70136014c15b82b525ce1cc4361878520c50f5e18689bd0dfa04b48a180fb01f249447b183d907ae18146ec55d3812a49f2621c5cb0a8217f422791531886492aad8c01f280f026c02992e69b9b455c7b14b7d9646322c10881f5001a0c344de83ab1b9a04a4a03923b19f209b461f47fd85f22df41b881290ff9542e22a9400a10b0adc84282b4a51f2fec222908585e60a323fec211210a4a3c3fe41f599162c8c0fa867702860eac37e8bad2b0923ae37a83292b611ff68de821104ba3b6c03688eb017a3cfa0fac7fd089e2c8c64581f507561bf4390946d975a0a2298cc6f52a16534291ec05308853c9611f959e8ffb07d45918c8b07561bf45d68c3083eb2c8c0fa8c8b12861ff446d91bd02521bd413694008ffb250c2ea83ab0422373437e8f250e2a48f498c81290652) (q (ReplayFast.packedGroup 6 0x4dc1b883a511fe0bfc0eb95570eb61bf419c8f930dde1bcc18792992312218417c942506e521ae1b883a511fe0bfc0eb802b0052007c557812d11b60ccc37789e316450bfe17f821110d62c8a4f1c6252532129635f84a490d7278c008886b15f60a2229bc7470a6d2bee17f8211074a1d6c8e1888495e71c5c35f93a495db1afc91f49e386e200441d288ff05fe083c10a899104220f5e1eb86a10d3a278c583858b16350f5e57683d70a052bb64f38b090b162c724d2c6f3131650024c8c6fd15e241a48b1498998f6162463245c38b8626244d2857313210bde0eb876108020bdc0e780cc955f00442e794cf2a9e156244cc5970b122262551cca90d3a3a5a1b6c67906d9262e250869092f343c44424965833a136a48ccc8f0d46342a471c4211975221644286a10d3e1a7457d4885a5361a8c3528afe8e4f32ec53d858b1a011a4e5d3864d8d420cae3528d0a85ff0dc41d2833911c61bbca5288ff05fe0044035875b25320cac7c146219a161a5c68842ff80220dc447194a5061e0e9419c82ff04ce097433b8f19187a08dc157812305be0c446028b2285ff0dc447186ef294a0bdc1d288ff1eee0c3c17c828505fe4a641b9c3731645140e35086a514e10f5e35086a519f6162c65843738de61bbc35f92c909ee1a4a1abcde900da011419c401186e200441d283728023444400881d511fe0d5c0088371074a544410882f9154600ac310435780220e941b883d70666048c09383570286140c29ac4ef2575140e848872886af00441d2837107ae0ccc091811d16860d5c28181a12375140e37e867b201654421ebc37106ae0f5c29a8b4300220dc41ab83a52a2219340e8875f0dde140c94c464d88aa19ea310c91904ba191c33d43d7861e0c3437986ef0dea00441b883a50dfa4afc32683d7250914d665587110e4d1146a7b8cb086571bf48e04011865652941ab871f06e20c2c310845106c207b41d280110a6a08bc4428c53125b00a4a6f48858dfa3f9409090511d9911461d28357294a1c7c18586fd028a2abc29c8fe503e647847489066865724b4108892d0c420dc41d28b4308a20cac1998311061e1d841b8835724de0e949d6845511090cae3108451168624b41d283710ec20d5c937820f0656221633d8b4a88a32d0c442835706e218841d2833303ae0bdc4968311275a073c22880cc910b24b45a1824d05ee18841b881d700a21d841ab81cf019a17c4442812d005211040a1906f12c924b6310837106ae24b417c8978925b23fc1d283390ec20cac496497985ee0dc41d2833926723ddc471830f284a18840eb88ff0de60d5c0e780cd08ae41bc8d68451178a3b1434984d715f918861b883571c9a1882325c93f15751886888862086571bf44c580510656083c4bc863f0c9609924c5c2670c8e0972496c3a517451886655862106e223fc579462186e20d5c1d28621294a0c2c38f892d0ebe07e41b68aaf278524b6310837106160d5c38f86fd082614d4a5283a5092a083c4c58ecd282615144968e5693170e94a52830b06ae08bcae69317155e21240fa89b48c430dc43108e4d06ad18862908b0505ee1884607898b042a093457681428c0b18142b84c0f960a23fc1d28371181e083c10a8af1080e09342908ca6981f188458282f713170dc433d88e304c60c3c11b462186e20e941ab88ff08aa32ac310898b06220c3cace4bdd8e52050a582ccab06e20d5c1d28bdd0672083c58283a50672085447f950b06652f761b88bdd061e0cac12e8c0f187b2d4c11b4c0f97ba04a447f940108aa0d5a5eec121025223fc1b88357074a0cc43e7820f160b19ec5824bc5ab924d6a5a2c8eb066d2bb686987298e5211dc23584711c252aee30f8979a56a402c01648498c3e262a394c72908da119470b47299c2a11cc78a465195da2c2c2c789e88c0b03247f44373ab362f721abc6050ebe0dcc3948f5d109209341d286ef06660d5c0d086fd07da10021ebc975024e0f5a302c357252a19441ab8605270210ea328c35725ba15d2302c5d70bb210ea1abc37115760e941ab80e516890d5e1d283572b921814a5288e311fe4d6a326d5c900fe1024578460595760d5c88888ff074a083cae4840715e10d5e61e8cb90c0a0d5ca5288e304ce098c37a830f05ee194411b4357987a181455d83a50dfa0854107864d04ca25e4582801106162f14090807f2112553c37b83571fb21562582cb4b160a1d845a94bc584ca2f14012845c978b00440909089178a1a2a4bccc3d0c9a09943028cb9157625e4a7988ff2a9e19467b7861f0dfa58743288bc5061a53d4349464d9ede083c10a8c3d1972181455d83a5222223fc57886250c9a303c09b94248c9b189437e915d0d2219341869424997308449db4c3d8c0a40d433d8f6f1879303e7b78c0e968726f41fd466594f6199453946058c0a2c8a31dcb430c7518163028aba95e350045784ca792ca050a5a1cc39168531e62ea84da9893055c74c4c3d8c824572619d61320a6034473649198ebe24644304c0f9bea1a4a326c64d1be91296252868a980f0b6c1424c058d1a1a3c03f908897bb3dfc19c4bc58c9e37d2326d3470c9a104a5d1c8e3061e21825ccced31cb20a547714b918052007c0964b89a1ea0ce25a9c0bd018e076a5a8c4ef18992d2e13282dd08012186430840092cb25945a5847508ce) (ReplayFast.packedGroup 6 0xa22188c13702761254108814d12860a2c18882f305f60cb41b983ab06620c3c11b8aa302760eac1088331061e236c09b8495029a250c390812913224f821b9c3ab06621bd41b9432d99f21bf409d8137092a0eaca2782110516236c18882fb0cbe0ad413482e51eee1c842054311851604ec24a83ab04220adc48c959e851704dc09d8495029a08441458311061a00348cc81970c850c46145813b026e12540a6894304221bf419683110652048c08e916321124d9c975827b1e4a3bea188c32d051604ec24a8137029a0eac4a18211066e1bcc188844705e60bec2fd899905423d3c3484999985e1cc45798a8d26b9111e09d8211075612544a18721056e567c04880971e3217844cc8261088e01b24ccc4470cf50cb609d86fd07560a2c6e78721065a0a220b6c60302d9228635f868a865b04ec1d589430422295c0938aee851704ec09b8495029a0844145832d112b568c0258642865b0cb4551813b026e12540a687590e8a3ff488a86c1151a0f7a3a2c35f065b0a2c09d8137092a05344a183ab0dfa2a04a278cf885170a2c09d821107560cdc188832d0e8a2a8a3b4c7312a411d1688a85f3204a52c2196c72105160cb21b9c759222a2bcc88c432d96361a7464a428b82760a2c10883ab066e1bd42ae42d999f61a8c63d428b826e04ec108849507560cdc0a689432a261bcc58242158e8a4faa0fac129206230fa0b4cc0500fa42240b4802c82770cb416c830b03ea26640fa82150276083c1458c1311090a2e1bf828a827707d416c82150e420dfc196828b02762212145c97911410856591813705b20cb40fa94b70516083c10a83d706161bf46038f1d005204842ad873915e10a2e16c832d03ea0c2c37e833502520484603807d00fe225434886f106e507d616c830b065a1bf4145871d045e4c5c0fa861f0dee15a470c43438e320f6c115835c85172c8c16c830b065a1bf4145839f1eee083c10a834286bf325434e91ea86871c641ea944108262842145c2d906160cb437e835f199a458c145813706860f5e05c80c103b10d0e16c820f042a1c6418586fd06864eb437881450ae217cc1eb435f85b20c2c1968137066a447c89587330e720d7c1eb8f6320550d7e38c87210512325450d93df23d6284c7b1870126960d7c1d9876886c30d84921825c93331c7411781f50c3e54c209dc335024204a488f8719296e0c2c37e813b187e089c4cc90f127c104ee2188d0d18f204ec8b44c5d8e061c046674c078e32422437b9531044e3c72447c88f18b90a2e44283ad0dfa2eb4145480b8d761a3216cccc705b1140e90a84d485b304dc0a68c0705b2140c1bf8885101629440a18433043a3fd40f1480b90161a9457487710d3a314456f4503826e140a16cc7150d72187c96592d51e523ff42fc865307be19dc7b782d921e50a2e09b93570515308e58386a11961307634e87df0d4a162458447718ee21a743528ae495c70e046428f1a8ee32b8c3508bec838b17f438b8f53082a1cc40e2877095bb308c331865d18390cb619688849017198c4054a818a721bf4194812102522b72196ca81026e0da40a6832d199233e6657869d199533262ea86fd21e214e486a88a1157a0ca40908adda1124baa196ca810dfa0dfc5d6832d043a0cce199814295030da409b8cc70a072a8c66488850eb2053478086830a0628342c88bd48a072ba4430943b0d42140c5408add109e2c5a664c75920963322341c5ed0d0641fc9bd958c999b3254664c6a527cd331e37e839f180e2eb44424cb98e2a1ae430f8ffd25711d263a48173256e1bda17bc39f137a04a417b8c3e980f218460385970fbd301e2cb938a95d7094411d8e3a95d32ba43508c0695d32bac34e8ae8994f29cc5dd8bef101a3352642c26902b61ffa609c53904da30fc86a41fd98a607f4358d33518261ac262ed0892829314e1cc8b4b0d6130f621994ac9827031c1438b4a981f1a749154c078d4a307a5e2cd051a1d2ca634e86a50cb22ca2590cb210d42340a281c6a1160e140c350811115012e9e029804b03c52e8e3118cf886030c041304b4b872607041cc4afd937a4d9c30f8afc9687325433191ea963747ac6094b05a35a42c43454aff87560ada57bcaf7164d2bf6114886295f70c344de861f042248048be827d05f62c0435d4af78d42342a576c2110d252abe9c587df8d4a1a7458e4301a84e0c02281c50321390d5e34e91b485ff0b449ea82ff06ad11463ef8450940b0844947486b80fe103ca88440d805600a4206842d10d60844a618e8508890a2ea8886250516262a4f1d5432ad24a424e7c9cf0d461a9457b441dab420aba20dc41d083632ca48cd15913d523fe642869f1a1523e6aa48cba85a3099c168826290d71a44603868a8837106c20f8c84883b107420f8c6684d723e413589528817286c502902d08152186281909d13cd199634e8ca88a6f195c53d43a592321a7c34e8c8486e73f34442436786ce19921b8c67f18b90b26164869f0d4629c21b3c6690cce29c219cc6a30d3a2e4a199d1fb0d3a294217fc0bd046d039e07382b685ef10c475e91c2826f1d6c1b382ff03aa04dcaba8338826f1bf41b883a511fe0bfc0eb9557026e0ce410a886b275a083c557940106660dcc37582110a6e1d6c17b85f70d7e1d4a1b9c7c9253253941e683cf0bee2bb47d1433990d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2c1b4822f262e051c8e583352b9a07d605c81d8838b0bcc09b827903ea0714720821708aa54420fac28b12a609e48de830f03ea022c393869d09790c3e09b8217061e0eac10882f30dfa3ff488a875905a254147f786bd0176373c19841f5826e0a2c086808b024e07d434e8768851709e446d895284f30bcc13c85fd042e0a2c2e6844f18950a2e13c82f3026e071213cc21705e609e419b832905160dca1bac5d922950a2e08682f3042e022c09b86fd0a720484094812726760a2c10f4337842e0bcc13c833706e7113c65543378116254c93b821107560cdc10b93bd127e56ca198c65f05690bce10b82f305ef0dd492d42f3842e1c5404589630dfa0bdc24a830b045e0bca17bc08b026e0cc2179ce190c3e2cba168c7590d7254e479892d504ee17e213cc08b06e61d6435e8692842f4e74168830d137a102c37e82f70e2e0bcc2ec93c112a6084410b809d088a2feca14935d04f2104c7b942f385ee1c5c168830d073e26f420586fd12a60844ae9800d075a103479b8b91172a18a404d805325d60adc15a854105e6501c303873112d61d341ec8dd9249a3c22206c3ad0e2e43c429c8e3925d6154c2098628875b201c188c27d18a50bfe2a092ea85ef022c17b927684eb26f492b8a09203a09d4967849e85ef0b4420582f712a6084404e864285ef0b44186840b05ee254c10886432332003404d8f0e85ef1bf420582d1073e2eb418690f90c760bfc17b827d1442314a17fc9bd001a387490c853f27590bde37e839f21f20c3409482f702820a0c2518c5285a30bfc20582d10bb20eb409b86fd0e2e0c44206849504222814ae98bfb059e111c0158541229607849618f4527f110360458b2f0623102c16883ad01161bf45d683110d250bfe17f82d1075a102c37e946c862304dc1d693570422574c04e8445081a2fea17fc08b08160b444ba8127188a16c41d68e1d15da4ff2168c31112a60eac205848905fe46f418788db042212545c486c30136011415a82d10cf611fc26b84dd249a192a17fd41705fd122609b849509111f162e888c1258118ee219863a8c971f1438b81370e621ce440690a10e9e2e241ef82d3008a097225ec74514e50c4620586fd12c61c5c18888070b9612f42a0924b0bfa3ea40e080c722dd0c4609b86fd12a60eac2058bad06d2022c18887270d3a192a188c963026e254c1d5840b128608441b4808b11d60c4419b810d181e07d24b1c13706d21226045833186621a74244495381161a4a497c4fb189d246605c806c91c72fa460d8e75176517d62fa8f228837106c61642ff91b604348de83ab042212540458137206a04a4145906905fd232e66a8cb30ae633f2435c8e3191d213e27c874c8d631bc4312843f0abd102e205903506e50bfe185830f0cf60bfa223c759088d07f60fe93590f8a1ac2406c23705ba291a3b4cacb18422eec676884f17dd192e3258c208e8b32cc2c58cfc8bf317e41ef4135a21a04d2394d0d120a218a2359cf2b1fb61d3a325cced15962fbc8608bba8bc30f7c4b54489994e3082223d185222a17cc06490a888170dd41b9c08b07490cc65fa8a7b184a2f044068cdc83eb2b4c5fa81f518490a2e4658953125e258c427899e83eb2f044278cf482771a343478625095504d68128750811b05f40e081c30ea1022e09b86fd0e4204ec24a8211075605344a181f50d721c5430f953923be47dc13b808b0662236c04695d3175a48b424e9319019a50048c4809b00a604d4145844f05110a2e0a185290e5104d68ef849d0d7219dc294883d09ba1cc4850408d82760eac108808b06621bd409b8495029a07d48ef86b923b6250c0468e3b10ca4ef443592fd05f6417c301932b1d1a04d41b9408d8276022c09b8495029a07d48ef86b923b619dc41e8f4f10d60712045c13b026e12540a681f50d7247dc30f871512860eac10886fd011648b40468e3b047e0adc04d95330bc10236045813b026e12540a681f50d7247dc4a183ab04221bf433b8257107a0adc04d950b0c95022e09d8137092a05340fa91df0d7254e44a18211051638ec43293bd081e022c11f8afe81171ae48fb861f0e2a1bf4045832900964892045c6b92a720eac19b85e10dea0234a46860326563a3404583738e6216fa145d1df0d7219dc41e84551e9e491ca5a85fd0e624cac04585be83eb04ec1d5821108160cc418786f30dde236c1458137092a05344a186fd0d660dcc0fa82d1008a46244d290f5094210c41508c7883eb04ec1b982f305161acc1d5821108160cc437786f511b61bf424a8bad2ba6250c390867b03ea2e24361809b29e2181c2b8847f1fd2427c3b484dc83eb0a2c09d83ab0422102c198830f11b6250c0fa437385161acc09d83ab0422102c19886f511b6125415b8a7906e6111c04d848928d643d2359c6fd027604dc24a814d07562eb410895d3128602742228bfb0c861036179827b0d66048c9b3922d094210349ed46b38bb25582205c6fd027604dc24a814d07560a2c5d6821112861d141888aa2865b00b435980f90ae10c465408b44851704ec24a83ab04220a2c19889430622236c091830f065a102c83482fe888f04ec24a821104be3c64acf440b865a04ec1d583110e42084414583311286236c09190690cf50dce09d8495042227acacf432d82761bf41d583111b9e1c84108828b1806) (ReplayFast.packedGroup 6 0xed4184811482bb322c34f815d1401079e1898a8082bb0574082869f038a2bbc508888519622a3408b903f060e024c7e3415d95d61a7c35385eb140104568268115060a1c141da87f106820cfc3f3815d2836079c5c3879c940307149c345eb838a2bbc5788fdf142232c45dc8117209a2fb42f58aed0dd22802578c1c516492bbe0e28ac895db17acad186f3003e236a575c3ab038a403a55ec7590ef12aae7ef83b08f9308bc31447799ec61c6410b874d0ef217dc7e241c5801a322c3e48ab1038920f635c94030cee20f20e2c69d0d462af43e48a11155607142e4812305d227dc16441c58d3a1f2435181c502460b6486b82e8838b071434e86a30f921b0c16cc2d90afa31b255ecc8b0f922ac40e2869d14220414049872310ee21d43f2812315072a0c8174ab184f22212541d029021a18b4a4e86e08f9300343e48a8319152a3618985ea95071a8c0e28a8312a70c4c44285eb8c86568c8cc917b2402254c00d81c102f6545c8ff85eb094e514a541c1050d3a2aac5088c65179e024c08b9012950345ec7e19200948f045c19386351f75222637d853b1f1a222250dc61f281927c633b940285a3476c16841c593e200341d5814d0e421a8c0e2866318f630045c98b4f0b12319418291370c6209e43f383b517a1071635189f1075605340e283390e0a1c8c43e88110d3a22143e4827907ca0ed45e741c58756071460049f194361a8c4f886630756053453c8a4718c929e62bb8a5718d927c650d89f1148f291c44249f1801a1a8c4f84a478756053413c813694371c843518f8f001a286c509872310ee284c3908f8f0d3a0ce43b4898f060a467430d810d293a21c250dc7210d463e3c00689f18d3a0ce43b48093155627c463243ab948e0eac50d957a823b1a9408e4a47875655e450dc597059128463b48a108a97176c55843ab8756286c2a54a218d9a525a1a1c3cb0e32391c0e3925906d61b0411583432729071e1b5822f16d24fc40e34a1b94420b2434e86a30b2231921d5ca2107562d0c50d43ab948e0eaca3b4a578d723ff2523ca1b0cce050c22786632999286e50d8a218f46221250dca1b14420eae164869f0755288634e8a1b812600341df888519160be4900845513e9284e1bf8ba094232dbc504c69f1699218e31388628467188c1194a058df64d62252c625094927ae3789262931718944c5426d8a7a09b24efc5cf222d26f69f193d6934b0034a8f499f875e2bba4ccc00d216d26460259096931306bc7f64975889e523a042c04b0109151e2e0854692c74df4934442788de109a4a9c0e11885250e37693ec91d71a7c63f454b9916152c74f89b091cf09f4781925e912b1ae496a43ab8b22318a13cc27d2b460eac44a801b003e469446d86f304f2466246dc16723fe12aa3e4c6a30d3a26223d1c6fb178d0bd613e9143234e453c27c82f48ed31a8c7ee45c180f601fc2e0474987464d0a362c16f26891b0e2e494170bfa454c9998949258d127e24f8bf28cb7089c431464b8bae006c0928c2e84670c5411945f98a72467c55e85f88c7722cc71185390bf30fbca22812a87830f04a0c45c5a7e2071c1ad45538bfa391a1a1c36b0dd61bcc1e5834312d5152e92c8f6303ae085a2a0c3cb0e321f2224fc6950d3e2f3224ac5fd26e512265849473150511567e3919d060e2e02223c10d235110b65b38593168d10868fd9408881b057c5b1440b874209f432d43ada076440a1d5d5a3009e190a13fc27f18b50e7e2e385be87331084587412182422c3a1b4c1b31bb90d863518af8866f09ec32d4335a0a2087a198d5cf0d250ca639c873329f907fe0ff86f6861f008c012862883ff07fc78e430d823a4d8217bd1ad1d8a1a3a179cf21257a15c213aca09085a09d2145c0950996085c3474279960205ea10fc1f32269085e36086bf0199084602691c4841f1c54746844f0e9e0724a1c41fd8eb60f34a2f41f598fa319c2c58a3c838b1a7c34e8bfe826f0b440a641298de63eda093c4a30b96534c2e086f10e7e42f2091c6a30d3a2f3a090c6a52951047608e85970afa277a08ec9e10b0a2c32045c5190d8900360458217001a12541b4925b0d25003610b82f7026e0c344de82170dfa04749d581230242049c1088ba326ce0032093c6fd042e04dc186811d2756048c0908127001a2bf45914127826e26f4a88830d073e085c9d68aeb1f3d048e37e8217026e0c3408e93ab073e17f409183992496171491a8e070e6252d2091c11d0dfa04dc186854125d617f46e64121842e04dc08e808b038a04a409b830d073e1bf410b93ab03fa212465c8372823b085c38a8137061a0e7c4de86fd038a04843d18123023a1d24912820f17462c8a08ec6fd026e085c38a830d038a26f409087a30dee047409384130a95048610b8121011604dc094cafb24ed04860458b2f0116085c090861f0d7242f456a4121838a085c38a8137061a022c37e812117223d9c37b861f24ed048604586fd042e04dc4de839f061a07140948121043e083c5d18c5305062cba0e2c137001a08440459421042e2bac5974137842e0bdc10b81c506161bf4179836927521254045813711ce544209bc1c506d20c2c10b822f262e09e41798147026e07d410b830b026e0da41179317028a1254ae6828b0e3608bc1b083431ea10a2e09487ce84f304dc10b82f3038a)) (q (ReplayFast.packedGroup 6 0x47b43218249049a092c2f541278bb20e8c093930907cd17ae70883ad1cdd049e0b981268a8f003413841718b9a05c42a3451b8a363f2a2c0cca921e2332a2a5c26d27f5126e300849a84e309c4a43813685630d3c4274271826e09c42ec83a90eb616047c38ea7255a1ba42d4854b056116a63ad83a9078e4f049a7934d27de1d3a158c3a90bb21d6c9568ea71cd2268c15884448b0304dc1d482710bb24f340e881cb0eb63cbc9568b2d042e0a2c62a874e8a970ea42ec93cd091307440e5809d05f24a8c4d18277019a12749ed93f90a26515c916931e85eb0bd48f64455a45a1a34141802c87cf128c9624271826e075435194870e42318413843298a96386a158c1ef27250a2e10b9598826f003409b41c5883218da09bc28b0cce050c22a8663026e19644a6814d038a0ac4347832907ce0e8413e91db012a262c67882011fce0c6c188821d0c5632d4298897e87cf0ca434781c508aa0534145866702860ac43318655165238ec227886504360f9c206cb130b0a279a1f3d30f0fc61fac5bb83b3265622547af432988aa053414581370cc62dcc8ed85a885631a0c8d985ea826f0ac44a987050516199c0a186630caa071422a814d065254dc9968e3b089e09a409b821b07ce103478d8e9328cd10365ef857d17d10f9e608857d18350ca632c86630e422b745638bf1065233c40af8fb5021a045c10e88f886531a0c8d987de85630a2c331865508aa05340e28a8b166e1c145b98b3f1676103471d87f504361fba145c69d038a11540a6828b07ce1a3c53b8201012a1c1439188770fca474408686a5091208742ea8143233e1604589428b8d3a1a3c382872310ee1fc41f391d1022e29dc1828455038a0a2c401810d056231447ea8be50baa0ca2158cc17181214cc2ea919f18210a2e34787050e4621dc1f38a7723a21fc422a81c5029a201c34185cb0fe6080408b83050e0a18b4438852d232e534ca2386030c02056c471828b18a215f45ef428b95d22f0c604935d22f21f4c134828b05611fc634784550d3a28fc6288a9887cf1a3c38284550e4621f40e2814d0fe2425434e86a512262cfc56c827d012a262c1f3831b1fcd1fc622a868f029a071484a87050e4621dc3f9869d081b2cfc59d8ae3081a0e02347d0930fe2254a04ac3a104fa190c04d8095131601e49aa87fd1696554c10b849d0d1d1fc622a86a50fe207140a6869d170a2b7c1d091db177a4be443b887d0fca20c44088a4710c62e6c08685d5267a2ecc8cf888892a7424c34e8a93170211540a681c512a62ebc4fb8a0292a71a0c4038bb3111315f45d24863864a0c9c181820115011fc634e8a928d87190c540809b26a9152e14187fc88ab003422a8c470cce198c0e2854b074e050c361875b23861f7c35c861f217a083a3efc6590cc633fa361c3a7051e0f84259860b0ba21d843d185190e7604bc1df8d5505f2353406d82f1292a14422a5c1c508aa1d6c2a587df0df6175474786c28fbf0714623866702861d6c2f58b29041f1ae410746c38caa311c9968b288bd7311c33188071e3d152e33381430eb6311c32c8663129a195434187df0ef214649968b7319e22fc45668cd714ea14cc2bb810f196a152c5994455801a1a5c22a86fb0bd628ac0e244558bd61b0c22a8bb70e0a27448ce4455874e1d6c3f387f10d3a1154382954688ab1a7422a47f18d3a024c22ac3bf08a91f9e1e388e68fbf1d8457995088d871a744fa45eb8bd61a9434e87df0b2e279a2f5c5eb0bba1b0c1bf86a5162216144f246c38df607142ea87890ec2470cadb86a50d86284c391887710ea1f9434e8a8315c91b0e3b08f3103fa1f2ca2d45eb983a0714361839d078e4d7c2f547798ec20e742e8873b0dc61ba47ce934f269a075c8aa46c3838a0fec2f5c5d1258233322eec69d0b531a9456c43b5874e1d8479391b68683128c0b391430de2258a194c533233e2f7a0e2c00d06521a8c0e2866318f6165c51d43298d46045439081c5188e198c33383291912050c53c8c650b9e54641a082d104310d060f79536865307143518663226e1e8c6328591059107165088115040229dc19c4115822a07141948c770b2e28d2194c00d0682322c08a81c50e3204143ac8aa912e21de41d5837f11124cf44428c6b18de0e84381853317961c8c0af832910ed0eae631859114690d0608a81c507562aa45a68b8f029a0d04635857718c62ac40e2811507562ffc5548b4d029a2e3c1a08c6b0aee318c1da8721278a4ef47c743b5a67a1c143ac872323a221dc08687f3249246a437891070d222214641826907423c6c81c43418e420d0452b8f8f23a10d0608681171166318a19fc76f00c9057618c8862822b003408a833f02ba322c0e2888504f2328a0aec1c5022a1a7c0ae833f020a284456483410e061c8c43b87e5107e55045f6902f021a55ec2ee91a905d10d060e28cd2867f057419f895319150cfe0e2869f02ba2fb408a8c8b020a071419f8759267a1c6404989b119a62224391877914ce33ac43b8533065320fc2d485db06510cfe0e2954082bb04540ae81c5195d0c265cf857d176105760ae83ab15d6053434f8ab1038a2ee481f93c514ce1fc20aec1c5022a1a7caa04115801a322c5758a11038a057434f86a7022a2bbc361888504f22fb417489f714e104562b181c515de221413c8bb917da) (q (ReplayFast.packedGroup 6 0x2ec05e80b91b0237fc8b58df91cb23b9c01886d50446400407b828f05263aec57dd29f1dc5040e57d80dd01ca37fc0818c4902b20d4c8458e8082072bec0818dfe96e7158c06e8d3124ea3aea081c56301ba2d2c05f80bb017a45ac72c8e330eda1e6c0818e991a6247a475d410381ba0d4c081910c95f702fc05e80b91dd6037c72c80e51bf23b9c15f8827036215b474c494982b2455c7408313228d209e6ff803100e22d2c067905281bb209c0728dff01ba02ec57d8b731dda252405c80bf01ba02f46fc8ee701ca37fc5a580ed1de238cc743876d0eee0a3c14b8293102620bc7698ee3207a45dc77b867d0d0e3ac47774b73929202e405f80dd017a37e477380e51bfe2d2c5b98e87051e0a5c1498ed31dc6015456c4b7789c23bba5b9c0dd168f03946ff80bb15f731240ac8e810ada4d2a4a4c0ed09823bc2429c47d02852146350850a85ff139457d40dd81da3bc4779860d01b9038625984bf23ce102477640dd81da3bc477984e310a2214c777840f168e396406e80e11bfe3b9c16082bb05fe3bdc771882b23ce40842658948968f3bcc4288b4710a63bbc0768ef109c62dcc5a582ff10562dd68108e2e90a703b477884e310a620ac5b4d02116d12dce0758ee696d32d2c06f8e591c5e2d1a4a4c1611dd9214e5a580ed1de2033c28484b9096a396477680e11dce0b045b448518f1e209e06f8e5885ff2d2c0768ef1019e14242598f4f169603b47788d81242657b477b8ef50c82252417f92148f1f03b47788ef309c62d2c067807116e63a6402c81b310a61e3c41388510a1212cc25c8eef1e9e168c2b285e296e703b47788ef309c62d2c06780bf017a02e407295db1bfe3b9c01880631dbe1ddc25f882f1dda484c5b4d5ed1dee12c477a4b4d82b23a025a5c0ed1de211cc5a3c0e51bfd2d1656c8ee296873a1c069828f05263b4c6528ee29683356439d4b3f8df21d5c75f43c18782100259dc1a704d24b620b9c17325512a7e22282e51c7d05c61d782b7055e025c0b849c9888a31644d147c19392287c54f810f1681042e91387c124c241c40854b37a3de477490b4363a6de0d8a596c531022e42b2523c29b031a1ed43dc8fa5101e291c1934b298baa48ba592c3af012249f2589d1431e064a324f3c10f13ce24ea588ca89023a2752587c93f0d75150e3ae925d21562a0c91b8e730e2200a42a18571037244b40a44b0da4162b5a582c5bb296521964328b7095ff1c84082854706f12bf603a910095f71b242854271978209c45dc49e586d62792578c5a516f903061e584a906d60d0c03e802100fe03040a5943d0d2120161ce83132b7631c2166c2cd09d6201475c4aef8e2e4b22575caeb21b5291e14c83e8906320c43f28a4695db315c61d4aeb8a7e1bc4a7f843908a91c9633a872493d71f2c7b18bc90199246600c89188763067c1d843b98b9e1bec3ac84331f9a1464151821d0e76078c37a861924122e9c8b4819f0762037c15682a71e3a27ac1dc90ea95cb052c605814895c7037c9834adf857a47f256ec54702992b660f7800d04310bd61d0875b078e0bd44734acda3321bcc0b34ab19ede540c9e984d495331464a8d4a939fbe313415b4a8d8a8e3a5a545c0bd01760f7a541c6411be929e627084b510f5299e06d8fd720aa0a3c2598966947f0e348f14a0384ee0ad2444ca03034d1ce668684aa8b8b4fcc95d445f8baa22221a1c36b06860db622f836d05120dac38c83cb1c8e17141158e670a821ce427f81bd20d645aca8d88849477556c4f448958dda2252515c69d17a9285e08a83a488bf1c641e58e4709fe071c22f49bf804e47ca135c26b137d284e11c82b2941707541444a078c121d323afc3ef1dad07e63af81f8940706dc439497f8e3e25fa500c6f90eae3cd2333c3170ccd27f68238e5e93f3044c65849f587424d124f3cfa7031927961d3854093c318940b790891fce025c32149d182be51ba4bfc3172885258e1f78e1c87830acc15b81ef078110de21b85e4900f0c5440349538bae0494958950e886f049421b950e8a2b02fc24e851509b1238e10e8ba707cd089e18a822703e638f486e48958de21bd470c488984da4fec21c81250ac11fc618b80f90fe121965bd865716e9136e7b78dd709b5218e77d8558883b38f420e431187420c42427c31307aa45ea403c20d2251200e30080cc8687150439b8761095213fc7b181d7068603323f8c22f262d1fbe02882188fbf1744960465b8626196a3e9cc050d2213e402d417184f605c2333c5452089199604b864a8be300c480045eb83ae1d842e8851922ea186490483c90be20d3c75245e5a93252aa1f3cfcd21da087219bd04f00cd047608e8547029a04dc2f583af066e04dc2f5809d023a12cc2a3814d0cca14640a185e50cce16342cc89f907ce3144503466591824fe424e81cd0cc917ae2f581430b3221822f5c1370bd64f7408e468f8bb2026494e43378df609b47a690b327f24cdc03f84a327f6083431383368d0709ec5fd4665a3164d7413b89a28b0308640f790c2823b047433381430cc6160208ec1370a8e04749ab809d096605343328683028616642c98a1707ce27f46288a0a8d0709b42ec84331f9a0874315812517f609ec78e462b841a084ca078fe6823b17ac08e90f1028616642c986a513c117ae34e86a510c2164458443e7851e) (ReplayFast.packedGroup 6 0xbfca6d90051bbd0bfe00580b104163b6c241800d010a3a040aa8e9905c2064475d807308fa4d940dc8eed0aa23bd4231807903aa3d74144844b0ada41c45c58ef305723b9c27181af0c1a1b544be8a6685c306e400680431db601e48ac809f07ce3dac7ad914d162217ac1a142858096067489080111f21082e00582091d023fd4025819d0d5a37fc14280b1041606e48908f59076a076a14ecdfd04c90a1600580b11b022d34356819d1fea134c90f81b91891082e6248dfe808f02c402495d88017002c74c80471dda31240aa8dff1d02038623e8f7e801703840238eed001649c474082090372052c01080271b02053c44a942324e202c4910824b20f20d0ca6d81d90ba649240d3902719c62e649ef400b8372011c77680b1001605247f4801b1d020564aec8dfe801703841058ef5129a04140058dfd228249bc77a84fd08963bdc23886c918bd002e1058ef5129a011c776800b1d02101c1b180490411097e16a84f920e1082e0238eed00163a040589221041305646ff400b92fe06e407080471dda396428080b100a6082c9108407041201ec03e807f1d763b8c777800b0306076409583f506162902005cdff0062002c2588ef68417011c77680e10a0202c477a894d080e082602981b906c60b4c1fa914112d20762070c0471dda02c4070922108fa4f420f8cca90e4d040e06a9033010d03860238eed01c2003472c80d51b0237fc12e80312be201543b7877b18920564740927121163e44907871f030651f44cc40e18162118c9e89221016711cc6ff40479cb2035405884bf008e118c23484671bfe3bd4129806d04b23b4c00f8ee7052e034c91b87811dee1d9c1609602808f396425f803d0832140402380e10166040c03f8eef09ae1014211800d0a9a008400c89050262044c74041039bfe12fc06a811102c21dbc3bb877b105e214443340b3808e37fc72c881d016503860238dff1dce39645ba84bf0efa208c415886701a63b3c14782931da63bdc77181ef194a0b6c1438eef0cfa572a023ce59097e00f40708019003e011c0228ed31d02040c77a863303e23b9c069921b0efa0054a3c41f1897e00f408881f11032154421541f1897e03543be882b21be14240c181850c160b8475d4103897e120c12c8ee701a61e0c4178ecf246e3bda070c0b100da120c72c84bf007a035477a80e104963b4c31981031dee1b2417f882b1032216421585910ce1040e77a894d016201b40708e5904963b4c0818633001a12fc01e85011b02512c0f887bf103248c4a49842b08060054777854d0412082c5cc8113246a3a0489c948283e312fc01e80d50efa0a74044411189ca138c77b944b1de5040e77a894d016206dc08184df09ca4d745c591091ded040e0db8ef50c6612fc01e80d50206252486f860b0efa41843df8819031e48c42158e81002a044c1054103836e003420c80b10306076c30589df0a124a1c4158e811032044421540e19dea003472c84bf083203540588ee704be1b540708ebb036e040c28588290ef6437c0c181db13be4a1c1df8e808207140405884e109c63bbc779840f160a21a426e40e18daa253425f80d50162038489e8ecf0a22142c7778ef70c16137c271805b1de63bac1a78b5305b6060c0b18ee281c312fc01e80d510521dec04480df851e0a4c5a240dd897e2002067c00d025d02ee006813081671ddc71740b181663bcc06e80bf017602f48b580eb1cb23b9c06f8e8116d21eac058828f0526040c7718ebb035e07ec142818501ea42e2058cb690efa02ec05e80bf22d639640728dff006202c40768ef1019e451468380891dda3bbc25987ae81bf02c40598ef30d5e3aec0d780dd01be07c405d80bd017e45ac72c807101ca37fc01880eb1dce03b477880b31de6138c5a58e2f18661dbc15f82c105761dec7758ef71dc63cb41c582850d0e0a3c6838eee81bf02ec05e80bf22d6396403880e51bfe00c40758ee701da3bc40598ef309c62d2c0678ed31c5e30cc14b876f05820aec3bd8ef71dc6341c04480e11ddd02c62d180ed1de202cc779860d01be3964059882701621e3a413c0ed1de22d2c0598ef309c6037c72c80e51bfe03ac773884b01ba178c2b18afb1d3239dc77582bf104d212e5ba884a95f702cc2b28ef2929312fc9d390de816702cc06e86f30dde02ec6c080e51bfe2bec4a48eed017202fc05e8df91dce02ec8b58e5901ca37fc06e86ef0dea2d2c0768ef11b0238cc3b687cd168e12cc25c8eef08122c149bb8ebb0cfa2dcc43681851d0203f4029802d101207ec76991d31dc52dce06e80bd01720a3c14b82931da63b8c0f8805526aa0a125a3cb4b1c661dbc3bd80dd0dde1bd46c08e8701a60a3c76980551331252605c80bf017a37e477380bb22d639640728dff01ba1bbc37a8b4b01da3bc46c084bf12923aec5a391131d0e061414782971d023b4c028899895f74d246244949817602f405f916b1cb203b477884bf017237e477380e51bfe03745a581031d0e124e4a48c488207037437986ef0dea02f46c0828f05262bea059c0ed1de2158c0598eed020603946ff918d0eda1e6c409856d1d322dcc6988eeb1d7655bc74082238d5e168c2dd84931ddd040e0728dff0ada3122059c56301da3bc408180b50166139477b84b10ada3a640728ef501ba1bcc37786f5169603b477880cf017e)))) (q (q (ReplayFast.packedGroup 6 0xae47058ebb01f6063c8a3927f04fe00b20d0c4b309963bbc27090e680cf02c401d80671d3203e41df808b1dda014c6c081a1211606e4098830b1f120fb40f040679de2138c30682c507ea37fc111806687eb022c776847d05890efe77884e30c1a022c7768053058a00ec7ac8e990446019c23e8dfe80cf118c005806686c711ec77a42238aca06cc005879b108e47642f18ebb0b461aba033c0d90eda019a045c0b101163aec0c781b703b5022e0458ef31de2088c74c85650c1a0b14231803b001647643d28f7d10761dcc2cf918d1bfe120c5278ef5089e0d42111c03b016206e41da81db06c637fa045cef1058a00ec00580b1037a0efc74c808b2a4a07848df8183033a063c5058e591d76158c86f91611a61022e058803b077e3a64778800b1bfe0d8c8c684fb0eda1e6c40982231d7634c42b19035001a170c823808b22390efe2b69270876b03e402280ba870f02c425984bf0cbe39621b1c00b030606748898e58861b18d476942ff9bfe0b862368142858b00ec81a8caa850b11940a14225801a55da0fcc9291451058e2b1856508b213ec7794083801646343bb882f0ee6205c2cd8a790ac607e201dc03b1de2020c0a9c14308e63dfc6ff408380763bc4041815302c63bb48d8800b090637fc8c68777105e077c53c8eef242a3d3c32084b31dee139443d41df8c1a3bcc27d8f5e82c711ec0414153810600ec87884631de2153400580b1090611ec6ff8eed23624e5c01b918d1e9e197c3b78eef11561ef40b1408b837a03340fe81de81073bd44a6803b1de2002c0588225050a020c23e9035011611340a9860d1de606f40f08f050e2a4a620a9ca63291629aa045cef50016313c497808b01923bcc9a585651d31020e01d8225050a3bd4778854d02a602c48b28e590ac6118c0058d8108fa37fc7198773102e16742cd8105026e18340418ef31fbe3d2a0a9d4bb00760894142842f00a63bd4778800b023e113c16282e11dde12e40a942e19dea25346c08f4f25ea17fc8448ae508290b1651a8a3d0cb228da142cef100163bb424591b11e9e3bbc25a8a330c1a3bcc0de84fb0c124e5ca9242259dea253401d800b0baa3f34878843320ee1bb478e8eed09161cac00681f521660c341128ed3049607bc7738ee30526021472c42258c6632bc51d42118422557453942118cb214da0fccf6f1ddd068e8c684b5080a3ebc3b7403b8076068a0d4c4811bfd068e05884ef0a4d067e05884ed0a4d054e3568e58807702c401d84ef117213bc13685d528d646c4378853908c2588477a89bd129a1bb429c815282c71014211415381623d8402d87508117294c9858a5880771ccc2ea803b0866512487892711d32144c086800b016236047e691b30dda22547b086af1de63aec2b28d3113f64a64006879d03ba28544f787a9030641346f5403b8baa002c01d84c31dde3d542aa85bd1de61abc75d85a514b6288c2c9857b14c229340fc85c480774aec27689651f05002e0058ef1007614d40058ef1035237fc62481591d0249c401d80b1037203e4045819f0345022e0ec8011209100ee0d48dff18920564740908b01f206e40058ef10162058c28b8211007601ec0c783d102f100ee01d8ee7035237fc62481b900163bc40b18517016208448f78ee305761844779860b02b23a0493885632116054c72c80d100ae360475d942f13123bbc702808a8423002c77881630c223bcc28c860b00763b9c0d48dff1892056474092710ac6422c07c81b902a6396406880571dd629049fb82bf0421058e058800b1de2054c72c81a91bfe31240dc81591d0200ec7739271211603e40ed81e10306063c1f08ebb050a3baca08816309de3b8ca62950d21e23bdc1c382251da50a160d48dff02b23a040588c490372076c0d081e11b020fb201dc1a91bfe31240ac8e8124e206e40058ef1016200ec30a85190a2e25d4831828507ea37f47c581d9001a0ebc9e6428580163bc43088ef30c1606a46ff8c4902b23a049388563211603e40dc81531cb2034402b8eeb14824fdc162821189260e7c7a78ebb13123bba01dc1a91bfe31240ac8e8124e2422c07c81b902a63964068800b1de202c40ed91410306063c77594111d7613bc83194c51dc643c401d83871da508261a1814e8353002c778878b0352185410482110ac2011400681f48423002c7788481041206a40058ef1016226e40368e81003600340aa87c11d3216640dc814b24de2752104c00b1de206a430a80b1039a082474081551d32084448c806d00364b040a542118016120477842098016082477841a980163bc40d48e81041312044dc41f5825e04ac07f85588353002c778878b1dda02c408681551d3206e47ad936503521cc42ec81f51dde0fcc7fd41f582a6396425d8c611eae07d20d4c10d02aa3a647ad80b103723c14a6d815326a6069c2a0915682a7054c0ce8e8103520822105c21104c506a60058ef109023b6a0d1cd811e99054e0058ef10162068c6ff815303b631240ac8e810d5a14641424153834637fc02b800b1de2388477681a9036e06f40dd81b91d763bcc7758e9900e6054c74083f90d5a3b9c25984c701ae0afc777840509ce1e1c35a41a380163bc476d804322b2003428c83e7025e3d6c74081551d31002e0058501016236041058edb090600340428e8102aa3a6417081a50346) (ReplayFast.packedGroup 6 0x3540438783105e138404085090c1a3bcc203847d282610f492d888d15490376239819e80273bc477684651de23bb4005803b1d02437c3be879501aa1544863801301b902b603f803b1d0200e40058e33033e12cc7a78b050b4602b475d40ff8982067a07ecdff1da6002c9ec8ee6819f118c204803b1ede03f44d480cf233e054c6ff40fd88c63dbc204803b031e03f407f84c902c5063e23184091ede02c40c78f4f0b6a06846608ef083431404231803b0116467c024843c831f118c7b784090076130c264808b02c7467c0a9c04908810506038803b1d02002c05880f303663fdc15c926081ff37fc067846301fa130c04540fd9e9e490421d40cf88c63dbc05884731de23cf426185bb285e148a056c03b1d02061407a876d0ede1e9c3bd816500763a040c280b1035e06b47798eeb09ee37bc6fe80ac80bb017420380fd08fa033a07ec06700b9033e9e987cb08b102ee25984b9087a013c72c4067880e019c22c84fb1de64d1c77b84df01924f4c7788dff00763a04019860b0016360423994bd15da1b242b28ef51d32191431f934880cf3bc46ff80d900763a04019860b001602c4231847b00c23bd43b68777129a1e6c41780670166137c27280cd29d23bda059c94d0162143caf686c91dce1e8477b406780763a040de8ef31c5606e474c405d80763a047768ef108ca1544305800b00ba3bb4778846500763a042a8800b143e120c77a872d14964e8c521405d9bfe46340418777091620bc53c8aad1ddd00ee01d806700ba3bb40598e9901763bc41c380fd248637fc0a9818f1cb102ee02e8eed0076360427780cf01fe173c7f285590dda1bd4afc87c71bfe118c01b80ba81ff02cc74c80f900ba3bb403392431bfe11b40b140cf89de033c07f805d1dda019c0598e99007611647f2924305fd03fe02e8067007610448db8b90819f1dbc3de805d1dda019c01d80b108c6120428c847f1bfe197c77a872d006e39640678403081e112477784bb19121092067c47f1dea253424080b31d3203e46c080cf0dea1bbc4048262819f02c4033803b08fe3bd44a680b31d3213bc0dc927120e2422c30886150c2e3f8c2b783c906b902ce067803b00ba03fc8db80b2819f017477680670076033c232846d08d63bc46ff8ef5008a003409985cf1fca156429e9620819f01747768067007602c46c080cf1de6184c0de86110c1e3bc41c381a11bfe054c0a08e5909ca4cfc32f8ef70d7a0ab48ee95c110c626420d0c045025b003409540cf825a3aec033803b0c16002c2b291d90f4a20ec2cd854d019d058e02e8eed00ce00ec00580b1231a38cc7788e590c2e4cfc32f86bd2b7d04b602e80670d5e451c8d8812f025a01447bb40fd9fca49c2070c54d088502ce03380ce80bb01740708dfe80bb02cc72c80fd080e014c033800b1b0201740b18ef129d63d1438d82250aaa068425983ad051e26641318b991ef201f40fd802c834311e427780b10a49058e0598e590062017407e840700a600ec305800b08e638cc3bb882f02a612cc25c8eef00fe13d4a0e8f4f25ea058ca5e81a11dee1b2477a847b21a10686203860b016212c477a95ed1dce0b5406681cf22123f9c13141638162138c2728ef31dee17a42f786bb08c1054e00584731c661ddc417876f0ef6034401d860b0a1213942708ef71dde01fc5a181111dcd02ce033800b1c423bc40a98dff01b211cc19b80b282a7019c7108ef108fa054a07ec40700a6019c01d860b001602c407880f901f63a6475d81ab01fa396432f8e211de206840b1813d0f4a20bc059806d1bfd02ce0338e211de202c432f803b0c16036423980b28343002c231847d1bfe03640d040fd81f23a6407d8ebb035601cc02c8021080e002c0588d8101fa118c23e84791bfe3bc40688e330eda1e6c8ec8d311de6158c0de84fb2272033477b82b921f503f607c8e9901f63aec0d580ff01fa03c40058d8102c604f47be87731efe37fc719847308ee3bc477a84ef1ef50506033803b0c16002c1c3918d209e21ea059c4b309962ddc28440ad9dc633bc773408b81663bc2033c03b0ba63604966403b80160b14231806701163bb4056803b0306050425984c71cb200f40d4819f9c660344887414180ce067c056403b8076033a056c0ad028239620c7c0f9001a56fa056c18f1dea00ec05683b501160b146ff8eed1dde1014231800b17a6034425d818320b218cc44d8ed2831f019c23f82c482830674025803b1eb202b603382c508fe3bbc0458eed058a118c77a80ad009601140288e591bfe3b4c3199056815b3bd44a68e990116019c162803b0282158c2b28ef3090202b483590ff001a07f44fe40ad9bfe02b4777414180ce0b142408ef5129a3a64777808b1dda019c16284630076002c0588dff006e13bc05680bb0eda1e6c6988ebb250e06dc357914724fe2fdc1e1852704ea050205dcdff00160192056c08b1dda002c0c18bd3033a3962045c06708f20b12033c03b01163bb4029806701f202ea033c08b1dda0b14033894d06c5019e74c82c51de2022c776818f015a00ec0338563206a0a22056c463001602d405684e509c2141428381111dee3bbc773847d1bfe3bf43b787750ef61d9c5a182ed210239620c7c00b2a51019e0338ef3037a022c77680531de20b1400580b1080e11ec23e84fb1dea37fc4a680d9019a)) (q (ReplayFast.packedGroup 6 0x46346ff808b04a618bc77a408b8076002472c805f099653fc77680b11d02005475d80f50966131c778804d013e060c00590c7007e11942a88799103a0c34215404d80763a042a8803f08ca002c021804d1bfe3b4c8c6876f0f7a3f842159255040a277202fc4f700763a0400a8ebb01ea002472c800b0162017c776808b014a028c4b38183003e37fc86383f709561e4405585a321c5022e01d8e8100be3bb401f80091cb2002c058828f0116007c021804d26ee37fc769867d08da0d3c15c82771dc607a413787d120424634030803980723bc2045c05f1dda48e427b803b1d02005475d80f50012396400580b11b0202840c190c70f221e9c0d2808b095e37dc20b85a302ca06ac0d68e991dd60d64843408b8cfa0ebc0c18ebb0162360439d834f04ee3b8c87b87431dd5017e91c80091cb200ec02784091352156c22140158012396403f80b100be3bc40458ef309ee16ec0e180cd1d860ae47768465002a060c1c4817d003600a408380a1013e32fc8bd84b3051e43a41698ef71dce1394510401580be3bc40048e5901163bcc27b85bb1d863bb4232803b1d02154401f81c3016201fc066800b01523a6407990c70f221e643e6881d1e9e471c2598423002a02b40c890be815b19f415c837b050209cc77140a981163bcc0048e5903221e4a053c2172525022e0048e590322022c0048e59091a017c778808300763a04005915909963bb4a7f85511395022e0048e59091a017c778808300861834271807f00763a0400580b10306456425984cb1dda00fc2a8846501161424415879f103220dc71584230856168474c8403026e13d48a8937126de3be2045c05f1de2002472c8183091a020c8ac84cb1dda119401d8e81007e12cc804860d09c6056c00580a9014e036c77380dd0542404474c8ee31da615940f483690a561a6a041cdff01b2004a02fc0091cb212340588d81098e017c77980830b6a022c0c19159249e37fc00980d71dce449c1558f4d24fd022e0db80830b6a00ec8d480b10012396402f8ef3098e13b42468e8101164564050924f1c424c1c6ff801300363bb408a80d702f2154455b8ee70742374c71b408b8012064472c4083801239640c8948880bf131c03f85bb03862c141db8029003e18947e780a3042e45f2004c48d00be020c77981bd01620d3c27b8dff00fe00ec207808b1d7616ec8e380ad0012060c790817b02fa006c083828118b6042a056d1c7037a01fc30882c3042e4ed476e408b881e034401d8e81030a0fdc05680cf1dd9017e01d8e81001602c46c0840f02c63bb42a880d509023cec7a0805f0116158c74c80f11d76481c8648d3081e33e5430f807f036e3fe4078880b050250da06ac16309ea020401d8e810162360477880090306061475d81b701ba498474c80fd01aa3bcc64391c70b7615ac0f18f75145a42fa06ac0d509c615940a040fd881e13d47b78f8101e20e248bf817a81e3103c27a8f81235a3dbc03f80270036042408385711576471a06fcf551de503760db87931ed63d6c08095172341022e0dc803b1d02002c0588d811ede46b40368de90ad20124769800d24b615747768cab0aa2287c4f68a4308ca081477889dd204e3d3202fc03b1d02360405894ed09863bb42a884c5081e13d47c08f6f00be45fc7038529020206fc7a686171d6e08847f140839bfe0344009405f8b4600ec740800b0ada16ec74c8ebb03561dfa01cc4c72b2211fc2408dff01ae082c77340139dde01fc01d8e811bfe00cc00580b100263bc4239860d09c601843b687730eee1e6c40f8817105e38ac2848e99096603fc01c8eed0aa2166c2b192f50106485433e848b0c7219040dc8ef7019a0ae435b403980263bc43068dff08e6138c005803b1d0200cc0308777105e142425987af235210ec6ff8ef108e600ec740800b006601843b6879b1c563a640dc8777105e183427180b306c5004e6ff80b109da004c29384ed00763a04019800b0162360425984c7098a130c72c8eed08da01840cf876d030606143fd879b1d7638ac930927f1d320ae41f083ed22a23bac1bd81b50779004e6ff80130a32130c1708eec8027182c2ed803b1d0237fc019800b00be1db43b9879b102e38ac74c80131dda11b42a8859b0b42158c7a7840f2c423bd408291cf27060e7a009c0b108f23302004c0091dce06846ff801301fa0154005808b01be21b2004c1a11bfe03f4778800908ea093477a40098342063c1478dff002603f402a803b1d02037407a8ebb00f603cc74c800901e23bc406a8039001602c40cf8e33096612e48108eef0812507458281ef1de63b8c271825f1f163bdc77581b515f9068607e803b1d0203740798e9901ea3aec0788ef104a63bd4005824b1dce1b540df9423029252ec0828a7a81fb068477a80fd00263bc423e84710285068607e80130162488207ec0fd031f37fc005923281fb03f46ff803b1d0203740798e9901ea3aec0df8ef101aa00e4040800b01622e64831805f0ede1dec6ed80ff89ea3bba06ec0131de200ec740803900160374067818f01fe37fa0c7c01301ba058e067885282a710249068f4e81bb004c77880d500763a0401c800b1dde12e4043877d0f061e54417811901ba37fc0a984710b0e3bd4286825909623b9c3668ef682a7004c005803b1d0200e47788eef097203746ff80490a9a) (q (ReplayFast.packedGroup 6 0x1d642e394590376032462086ed29a207640c9875928e23102064c5ed0eb2171c30c80c90bda07542e38175039e30ac3ac848728a21d4c0eb80cd0d823a5437694d1293e00a425692db1536380428c857481931d6406480bf019617b40ba85c703aa30ac27c82b10ea61b8c1f640dd8536063206cca7701ab564c4f940cf8e1e1c9205dc8050a8d02ce3858b2c816300a491b40ada962190492940ab80a204aa054c3c32329029639d86e90725022e13693b28107075c0e781fd0f960332030c5d126fd017e2fe92da80bb017c5ae805d28f5017e5b7805f16ce244c35187df169d017ea97805d96de1da402f80612266017202fcb6d0116020c4898b6f026e017c5b3806708664fa2045c05f16ce022c051cba70439022e5b781371226017c5b3806727d1020e5b781371226017c5b3806727d217540fa821c80cf1bec7f28e230a7243c42188a1b0c7501863ac8b6700be1d64a9a405f8c1615f421690f116b901762ee8b6e809f012c07d81970255013634e804d009d01662ec83af013a2cec5fd404f8d3e1a741d5404d9d2e011e45287df192900fe38088570c7900ee94088648073035c8e9803520b9005e2e68172802b17442e98114802742d4717400ba76a2bba004c00b00763a040048eef002e37fc019801308c600e47768479080e3bc406c80610ede3f8400a84b3097239646e88183009e372c75d80f501c2046200ac00b002e37fc009846300763a0401980391dda11e477880d900c21ddc41780091dde138423d8ef50a12142c3068ef3037a005201cc01308c600ec74080171bfe00cc005833f00763a042a8800b002e37fc0048eef080a004c019846303463bc423f8ef5084e3b4c05887bd1fc2108c25984bb1cb24c1c0c181910072431a009c14300263bb400b846d1bfd004e00b8dff0016101c009856329d6116477884fb1de6019c239804c8027011c01f8ef1002e37fc005847300263bcc026c60d1449004e01f8ef1002e37fc2398013009a011c20380091dde00ec00580b1037a159c50e81db277202ea009c0171bfe00fc77880d900123bbc00984b11dee13a4203803b1d0200cc00580b1096611cc0308777105e3b3c2848ee70c1a3bcc0de84fb2826418c8ae81f8809b00fc77880171bfe11cc5764047807e004c00b806709623ff201fc0b109de14946c080b1008e3964a7584ef00123bbc00984b11dee13a401d8e810966133c01f8e9921ca15a477985bd0a52182c7a6804d1d76064c95e404d81ea0614578403f8162011c72c84ef00123bbc00984b11dee13a406f80171bfe034401d8e810066002c0d9814128363aec3ce81852ae1004e00b8dff01623bd40098ef1007e3a640238e5908ee00ec74080f31dea253400b8dff001638cc3b6879b027a55bc0d98eeb1de641b4132404789a237ca01fc4ef1dea2534203803b1d02005c6ff803300123bbc03b800b016206e487290711de60ae4273803f1dd606d4023813f1dce035c80140479f021d5201fc4ef1dea253400b829c80273bd401d8e81002e37fc01980091dde002c27080d908ea01843bb882f00263a640dc90e50166183477940138016005c6ff8ef508ea00ec740803301b201843b6879b204214044a680b1283634c40d98ebb1de613ec0099260802f011c00b8ef100123bbc01d8e8100163bb401f840508ca12d42a884231da2205440d85a31026205c758867d009a120c77a8c470b421674305856303bd013601d8e811dda005c778855108ca002c50f8eed00123bbc00b8ef108ca00ec740803f0aa23b442d184b5234653fc70f81df184d005e24084ef0076005ca758049212243544598f98802f1204277800900763a040058eed0aa2013400b8e9903723d6c8778edb1c3e452472c89cb257a061475d4017809a00ec7408eed0aa2120427780091b0201741298ed3002e39648ac9009001a53fc7b882a7074e0e8455590ff21b22a0c779898b1252159464b401780763a04079805900123bbc202803f00ee020c00b879d00bd020e0048eef080a12ec01d8e810aa200fc045842901e6002c101811b01061e42045c03b01163a0202ec04d00763a04776855100123bbc202803f090213bc0588ef5293611ac02e8e590976108c045c81501071e6c02fce2b01bd01768ac800d29fe30dc08281371bc5013601d93651d023bb42a8848100123bbc00580b100da3b6c50f801f1cb2449425d925b145e290c9ed86a50ca1010e1c79418807303d475d4015929a02c436a86c91dce524477b4013818e3bc46ff80d900ae02c414e8eeb0362099408890632bfa3b8a004c03b001239640098043002a3bb4265847d02a5005601c8183081e13d400a8ebb009a3bcc0d7803b1d0203d40048e59001600fc2a890c70f221e643d3881d107605942d184ab1f2a12cc2638ef108ca18342cd842b0b42158c08e883d242900e60048e590026010c0268ef300763a0400580b10142131c26594ff1de23bb4232860d0aa200e42cd85630aca01747ad8e98807318342718465008602c405084b300763a0441a88370f3620ac71585091d32036c8828ee68027013477980091cb2123400980830071013602f80091cb2013404e84cd016236040de921e809b00ec74080091cb2017c2658eed0aa200fc2638ef108ca53fc25980151d7603d400580b1009a027c0c190c70f321e5c40e87730856) (ReplayFast.packedGroup 6 0x4b2010c0e7042608bc29c80c70df61c7c07381f3028e07dc010821f008606bc37d871f018e05141b285d512fe0fac1374043818e3a2437d871f01ce14e40f981471fbe07dc117814506ca17544bf821f0042041c2af8129008605f48a98ce11d8d05f60e08fdf268605f210fc0210a9507de7ef81472386175406387cf2b7a185c469412d86d60be457183c081cf039c080c1072135039e096810101ce22cc0fb85d703b907de29c80e70ab5010e38f81450cce010c1b2412d825a14e407390da825b039c06381070e3e3f7c29c86fb1d121ca4a878413043d039e06381070e3e3f7c29c86fb1cf604b4073801d003e012c15b9085266618a4b0e845706ca0bec1e840e7818e041c38f85390df63a2412f80e703ee1f22073c25f025a3f7c073825304c6031c74481070c5214e437d8f791fca2f745a8826084c704b40638e8904be188c8c8425f818e1c7c37d841284a73f7c73d80c70a72395c2039413035f14e437d8e8914aa32440d7412d9fbe39ec063871f0a721bec0a2812d00a6414421f802d1c7a2fec006812a825b4e5c9c68107236204b412985d52b6104b60a2812c825706bc095421f8c52087c00e841c84a7045464640c7820e0c4c18a80c7028e3f7c29c809b0b6201448424147820e322a063cfdf0df6031c8dc8147018e44cc0ee414793ca3f7c06391c3028e03149ab94c5004a041c129843f00fe01e41b588ab126d094e06280c324b2113c36341479fbe39f4063c317062a0c4c18581071fbe14e406388b31fca21fc30b87610c26395c203812b06a60d14890936f29864214764824d04a5031e7ef80c726de3b241ff9356818f1bec3988f8704c60c4c0838fdf03ba09cc14e819d04be031c0a381bb1e7e284c1ad429d8e62378212fc1e110e602f412f42738e620c540ee8313020e1c7c7ef85390df609ca131c317062a0ff49ab8263005909ce84282cf0d5a3782131c315004a0ff439881dd01fe098c218883884c71cc489141078a7200341398315062e041c131829d283a3b9214ec2730de60c5418b82630d2201f4016840704c609cc18b800d020e14e47724263820e014c028804b1c46098c87885d518f2137424e8a9284c7041c0298263020e01440928a16820f46a41398313020e09fc37985390b623d3c34591a300aa12c408a811907490a6e346905b0d2109fe00c8fdf012e192c9948b25140617ea083c273062e0c547ef81071cf600b4203827e81cf3b6c073806c84ff09cc18a8fdf020e39ec76a410784e61bccad78273062a3b541398315062e22cc379827f053a0a6ca0e868b0e96467c398810703b90a767ef85390bae543c14e81a6853709fc1398317062a0c4c3798fdf0a72490414d85d72a1e30bc14ed41d054a1a4214dc273062a0c5c016800d080e1d7a13fc53904fe070c4eb427f84e60c5c18991a91f9d09ce139853911664ee473381dc84eb4d5c01642739d12189c31282751fbe09cc13f802d267a4d5a13fc53900a60144092946b04c6285a139c71f001a09d417c8fdf0a721bec7649379024a09ca13ac539023e06bc2ac873104ea0f2c0834275823e06bc13742739d920fbc40483d3025509be7f281dc84c7448c3988f6c835f1c7c18b81450a8a06bc006812f0aae1bec0138571298251047ef90c4835f06bc006812f08660454a3f83a4835f06bc1318145062e1c7ca204263801a06bc09794e30e3e00a4010801b004e0cb4a608fdf0e86470a0d7c317001a04bc2ab85f910921fc41318255035e49145914263862e003409786fb0bf2051438f85450052008400d8027065a13ec117836503923de4424826126ba2c8a12fcf3f0565094e4a6807f00fa01ec24b848f1e21092e1b982888017076c38b950100161b0430342259a9e1cea0dec1bd1ed1088610a91a304230884a7190d10421088e34f86a317710846108940a844314e48d190a30ae108561f7812f08b6504c29c86048423006c00f93ff0291082e9af83ba83fb37f48b641fb83f64c140fd81fd0d2a10820fec20b03f607f41518e8b0d32161463541fb83f6082e34b8f9b0b0a336a101c00d02e507f64e993e483f733442c28a6e83f340bc5f340df83d20434006803b022607e406f83a483f307a4006803b022607bc087810d158e175c8cf81f903f6552c32e8cce83f716140f441f9820a04743318659131d07d65678aca83df23e4aa68cb681bf001410e80df11f232dc08e865d195907a61088a7514da198c5e241dfa0522f9a0edc0bf018a1afc00541d9857607a43eb41bf82de262c75f90890ffa1d0434641b38692372461a41afa2b2012c09783e71db506b600683788347068c50641a98db20696082872283471a7450741a183ea15820cfc5950b1e55aa055c32f0155063e1ed9210815356ec054418d875e19920c2c5d10a2905e6313865a82eb172c24d417380ba2dea0b2c1c1147d058e00689de82a71bac10a414186fe1f1209fd5c30e8904f623186508237045c298815f16664dd4ae34119ab5a467a088c03526462b7a085c5391166388c0ea8f910ae1041e1b5917482030dac1178b8c81ff14e421b40fd8e2e5712079c31d22c5032697d80c881c3041401d80df01c22f12078c9e915b6044c58540e18226084206fc105196d032606491150bda3a5437685c7242a16f2065c9d5026e2a22064c5ed0eb2171ca7e84870bda))))) (q (q (q (ReplayFast.packedGroup 6 0x16c591829d05060c4c389829b0df201bc03980711a1a1a249fa802d00960dbc3578e48853b1d2402d429b80b604245918127032b065446e869f11e9065635086a712e5064e1b78eca82cb131c8d5405b821201bc386875702ca4da40c9819525b64c4c944829b053a2a2c02d429d87ba0a3214dc6870d650a368b58e24838325840ccc69512bd06560b28109032606540cc8e24832b4da43ab870d0df21acc3438fad039253bc2db85670c11064e0b287570e1a042437c81930d661a1c9898fad0d0a53ba0c9c165032a4da43ab870d0df207042dd81c323c61ce42ec81930e7509d634e88ee838301c403a92db251207041ef836f1cb90596084816503331d5c37c913e832b1d5c37c819903361cea0b2c7570e1a1be403b807100ea398472586b302ca4b6c7d685b91f4249920b2c07100ee01d47308e4b054e4722084c6f900ee01c403a82750536065414e82a31cc2392c96d93132512507c0b280270212382414642a3a6d20a7414d82750df20a8c712870d14024b6c0b2873885470a740ca829b24524c4a14ec195053609d4039807100ea0a740e181c91c9639149148fac853b0a6c0ca8a0109f61824096800d053a26844c0858b1145065659f829b04ea1be40ca870d26d24dac39c827d05460e3471242a380de47b413e914f1c4a13e4151419584ea392c1d786f90eae065439d42a786de39aa151c16b26b90a6e1d786f90eae3bfa13ac3af0df21d5c77f82750eae003404e829b22660a76151829d0d4625ba14ec07300ee0a748b842a38d4625b214ec29d0d46240a14ec8450ff2499c3518934853709d43ab800d00e601dc4a38995121e499c3fb9133108645c44c0427580de09d41d78097012209fc04e8c8a84ff466413e831b072e0f640534279801a240213ac75704e909de351869d12e509d60cd83af21950886a3181f9001a09d41108673277e1d7437c913f0326392c90a8eb71e9d09d63ae822103a6174c28c92091c521be4039807100ea4efc89f81931eca391427b91dd23de3eb2110c22103e509ce1c088fa844308849df426f84e623ba12fc6a104a71a944d74221874609bc1d1807300ea094c11083a30ba60ec48cf42538746097c2e9825304ee09d449e8583126509de037807300ee239446a9267043e1fdc08688432352492447486ed230e176c902427580e601d4953820504e71a844d7426f84de07ce0f988cc84df097c089821f11aa1a844a742638d2a252a12fc88b0d4222a2129c07300ea08864708939254e08144c0421fa336499a0fccf4903ef26cc34e89c283e71a844884167828e050c2c9816683b71bc429f853b0a7a040446d818d005906be08e957d0b121a8c08e869d18c9051e35181af028e04746348585146506be3518147023a15f42cb8a3082e305c413b80910c06200a0b3c11d2af1051e351811d025203fc390844f1f1e151c08e800d0d3a319460083390ed20c14382869d023a04dc1d78a770e460804316887710fa1fcc438881107c62f3c29889b718e904a608e888481fb35546a686cd1ab503ce0fc8b64818f22ac4b8404f81fe00847ef86fb06fe04a40b380f3035e175ca438147009e222413f809d05421ac4a9b8e390535013e06381af06fe04a4a4393570df600840b380f30e2e003429c8125023e013c13a880904f6371a063cfdf035e0dfc094948726ae1bec010816701e61c5c29c8953298e03f408f827510121a0c06340fd8bae0dfc07e41479fbe06bc1bf85d70252521c9ab86fb0042059c079853903b6051c4a994c7020200b408f80fda6a23d1c07e4147825206bca4386fb0042059c079837f001a3f7c29c814703e6543a0a3c125023e013c0a3827483e7076c0d781290df600840b38717001a03fc13f8bfc83b706bc1bf8129290e4d5c37d802102ce03cc38b8539088a4b7c0f993fa835f05f41bf81dc82fb1bec010812902ce03cc0ed80ff1fbe1d6ca3491c30956477c22d40f3801a03ca0b3c1291fbe059c3ad94870fcd059e094827d23b603fc0b3898b05ed059e094827d1fbe05f4899816723320e5c37992a082cf04a40be89b7035e1bcc7a78166835f05f4094837f26ae14e437d89e125d505f637d87170a7204a413c81f302fa1724a638c9922a505f6094827d01fe3f7c29c813b0e62156c2ac8c53265e1bcc2048166827709f438b8fdf15e6239c09d83d90e960bcc7a78acc825b3f7c3ab91c32266008407f817c825303fc0108fdf02521d5c8e1812d0bae05f68558717001a19d4110412d9fbe470c07f88388253008493b814d1fbe53ea07fc44f025a008407f81290a8e05f2094c0ff0f4604b487888ff02520b220a3d043056d03fe1bf90f100423f7c29c86fb028e06bc09b814d0bae4ee49ab80ff023e1cec8fb81010e7e17fc0a480fc835f04b40bed0f10749051e096800d21e2008429c83a5028a051c0be8bb514c633ec5d88cf7060a19747e3810d021e4ee4562417d8d3e4e220a3cf8f171e28d48e8810d021e4ee45544145941205ca096c757271d04a62cb957c820300ac063c627018d039e03e829a818f09ec14d4043a6ba0ada010c1010022039c29c85d7264e1bec38f80c703e6041c01083351d120c3ca5540118042039c06381070e3e14e437d8011066a09ba008c0210022039c06381070e3e14e437d8e89066a1f5407381071fbe14e42af92030e62) (ReplayFast.packedGroup 6 0x1dc2d6899482131fcc05b819b00be049c4b6810912720d040c589808213499c084418b824e066c4b6805f10fa20444bd8109107e1f94039807703ce08049688322824f066c02f887d102220fc3d980b7005e01cc03b807100ea45c413c829b024e2654006812d0326062c13e811d118a041404e89a31cc6095c72e4127840206640068126833302dc1a084a30fe61f9442a802f063e0c8c0cc81c1023a1b749ed810503890a6e03b8073107e45c43f987b3016e01c44b7800d1206499c0c58935002e22f213cc07700e620fc8b887f3016e00bc13c811512de005c49a9267001a240a13cc07700e620fc8b88275132a079c006812c83cf02dc017808d063e064c0f3811c84eb1fcc05b802f00ee01c42518341001a07040938199023a027422281051ce2095c7354127805e243c089c69d00b9017e137811304de1a9446e805f00ee01cc41f917111d21fcc3d980b700e2499c0c588d5024e22b20cdc6a30336098e35388ee844302dc0178115132a005c101c00d0381066e0cd800d121d066e4c0807700e620fc8b887f30f6602dc038831f031626540e080171191044e35288e0816f02dc34b89bb0d3a02de97689aa811b02dc100808c816f044c01780b7135e151c006891100e601d49538805129d0236089802f016e26bc2a3800d12221c643ad819b00de01cc1b58e6717f220cc47a808d040a3aca089c02f016e044c10181a50a8e1c8c32e8669134e050c01788a30b0a113c4c64203805e02dc3828701134e080c10f800d2a4e2db210fc00d11f5080e0178701134e1c0c38280b70406087c4908917078e43f435c86951255087e101802f0e02269c05b8c81016e098c01787012a4e269a101d2670fee210c101869d0dae066c05b807300ee265472385db0b5d080e93387f7108600bc38286d7033607e603980770b5a248a0cdc1f9016e125401780b70336151c4c68585114507e601780b70336151c006890f005e02dc0cd85470192251c4d0821f0b1204348d48980833700bc0828113016e066ca9387230e02269a0cdc55303f5044e05b88770fe6044c0cd41998fe61ecc039807124ce06620fbc927261a243a0e0d26b121d064e41f87f300e601dc09681c124ce064a0e0c83f0fe624e4933812c833700bc39089af0176253c9338202832745c44a0412d80e601dc096411390ee1fcc05b802f0226151c0c986950eb600341d3806f1356243c9338947078e0bd413e88e7234e066c0524199831622da0c9c02f0a8e1a84477412d920e45c44864113816e1a7443b87f3001a243c9338805128d02de4b0812d001a07040cc8931032622ec0178113020a240405b821f0fea045c43c89550e46008438189568333213c0894193832621dc3f9811312c2003405b884f0331064e0178113020a01bc391870312ae558c010895b0b122552089c27912c2044c096c6a111b1044e18f895d005e246c382814d12c201cc03b81370cc61c8c43b87f3107e02dc00b895922e216b44aa8533009e255a02fc00d119900be12f802f11ea097c13a802f80be00bc0fc81dc80bf07dc3ab870d001a017c37c802f00de01cc03b80710226173c8c792050bb604b442285ab118a24344a092670fee1ee40c4412d801a044c0fb87570df2173c8c7802f00e601c43dd87f9025a499c0c488b0825b01cc0388189116d044e0fb875700be00bc037807300ee01d408987b50f6e1ec47d2885d1f56406409691710b5616b408485db0db614cc933931312ee24e4354806102761a044c2412d83ee003402f802f118a24344bd9267022e25047d983a112460dbc5d54113801a017c017807300e2044c462890d031625ea089c02f00e601c40c4800d116222fc44382a3022622d410f8579116e192446140b79202499c498405f825a02dc0fb802f03f200340648757116223f44808b65074245cca3487b90212203c8c1805e825b02dc0fb81f900e601c40c9812d0eae088449883a128d225540c581171f9108860c981f70eae04b405b86f903f245cc3da87b91f4a203c7d9930d28e60fa41f2810d04020b941d992db235224e41d0918f23ca0ada096c0b703ee1be40648757025a2f9c49283a10442463a096c1f70eae02dc37c829b0b9204b48c7893d0afe068a14dc0b7053624e42c58890853707dc3ab86f90742463c2e5822100b7016c48e4193816e07dc01788b70eae0e84a34819284434d142d992f6832700bc06488c7117e162c44340b7805e02dc00688b1043e064c45f8113110d064e01780b7001a088445840b7816e064c00680c916ca0886223821e832702dc0398071001a03245b292ef2ad502de039807522e61ec480c926707060ecc05b405f801a017c2b9890a8213003448340b783ee003402f890b0afe035202dc6a3124d00be0fb81f90442016c14d8757005e264c05b897b0b162272017c05b0eae0034084802f167e02dc14e8757054e162c0c942a7924a2d9405b956b113e0a8e039807722e221049cc429d91c21a9c4b6419391162cfc3538896805f042402d8b23053a00bc1c781930d0e3eb20c9c07700e20a9c0c8802f80e601dc0c9802f00b60c4c389829b07461be415181a70bb24fcc39c42a385461be402d83130e26343414d810916460a74141806f005a02647a742a380b60e8c362402f80b60a6c151836f00e601dc0388ecb1cd605ac01742a38212)) (q (ReplayFast.packedGroup 6 0x165c52f40bf817e267409340bf8a8e33aa03ac2e900ea050c0068b6319d62f944ce8081023a0c1c08280bf193e057456185890aee3394ab18cc282bb162408b900c817f00344ce804f0772330c2be8ce480eb02041748ceb023a213c03a408196321a9467540758d2e33ca01fc15102ba00fc0a180810d3a01d205ec0bd017e462a03ac17700ea265c00685d107722a1a0bbc9970eb20e8403a85d123862a1a040c69d19be0204027857d1979020666f8589193901d634f8c6e807f042401f81950286064c0bb8e670eb6066c0cc820117524a8c0408a5d0b22279c03a94871581066681487e910fa1c8c0cc84348337311c331865d041e339a0ccc5970d3a29720cac7a31cce151c03a859114b9064e5f181779cce151a01fc3c72b5200fc0bb93cb03f505de08383c72b5200fc1d3817703263e0c37791af1be21c541e3875b0d8e1d4ca159384832705dc1e395a9007e0e9c3ad8bbf12d60f1c3ad8b49009e092a0c5d1c3009905de1e395a902ee151c01f81798d2a33a20bbc719062616a201fc3c7007e2c4a0aec10702b9016602c876b2641057634e8cec82a31a74096c6a1162d049e25483428213003434e8b60820f4e440a1410182020a5414b8d8e820335c41498d72816f153c6a7408d8f1a0cbc847407783d207c41a8813f0cae2f1203ac69d193901ce9a68c29073a50aa038cc9519a901be0648cfc80b7163c0a1403f878e0ea43ad82f504fa497c8a78091072e070c10b402f821a016200bc02f002e21dc01f81a50e02269c05b883d005e005c43b803f034a1c044d380b714ae016c02fc44f0285016eac2802e807f01bc02f802f007e005c43b87050e4619744d3866300b602dc8ed88ee80df1a8402fc02f002e21dc02f89a725f226ba02fc05b016e476c12988f480b7016c4a7802f00b6245c00b88770e0a1c8c331894680b7005c43b87ed016e00bc046803f0e0a519c391821b0caa016c0068e3b122219744d3405b80ea00bc046803f00e64a9c100801710ee1c143918655205a0b943f6946704360f8439089a4807f062c02d4017801a017c05b8077109e02dc038820100be01dc3218177007e00bc390806f020e045400b809702ba040439191db000a17940f74107812a02da03bc7f3011a01cc03b810704e623f2083c07700e208040bb805f0fe61f9405b802f00de499c49c89171f6604340e0811d026e076c9dc407780e208040bb805f007e1fcc01781a50e0601dc9338939009e24f203bc0b7120e041c4854071807e00bc0848071025a016c3f28077025a049c017930d02a204dc487415180be20fc0a84127920e4c3448f407180e2049c09687e5005e04dc0fb4071824e04b405b805f04fa02341f0802f0e4201c403a809d035a39720aec83f005e1b5c38281f8825b017c42780b6824f00fc0178109824e1fcc3f2808d00e6057203bc10900ee01cc41f91710a9a017c3f280b7032604b4427930d124504260bc80c9007e1f940178109024f049c0d241798192017c3f280b7109e04220bbc17700ee01cc41f917100be1fcc05b802f022a0884351890312de499c00b893482ef153402f80b7012a09d40c9405f82ee017c351826282ef003401f87f3016e00bc0bb8179119a23d447792670cc64be446a8723134e1c14381861f11a24ccc47241798d42244410289ae82ef097c01f87e5005e23349868323035223420aec15d0702499c10f415d91fa4c3448b41278fe61f9403980750db20e1419188fc821300bc0b381f6807f0034084803f03e50426093803f021200bc006878516ca013c2be890a82a302dc0398077009e005c48583c51219049e00687f3040600fc089802e807f00fc18f87f3038200fc3f992670d3a253a01fc03f02ee065201fc177005e0c7c08487e5016e01c403a803f04024c3409384390866160456c818b19c2041473182511cb9049e08487e5007e0804193810d06461b7c0bb91a5024d00fe08485d5016e05dc3f2803f08723ef40a884a3024f20fc0398077024d05462ea87e508723ef441f807300ee31e402591a5024f049c35285ad11d100fe084826d00de042401785d502ee1fcc933883f10aa02dc33e807300ee01c40bc86dd0dbe0c1401f82831e3a0574917818b083210cc08281510332000c19086371ca6390c47789950d0e0e3c35085af1caa0b3472841998baa01bc05b803f050648bc03980771d5e132c73f83211d69057601f8ff500de02dc141802d01f602341f0802f0e4201cc0388e4b1c921a240d693b12666485201fc3050dba01bc0ae819b0332389407d802d007e062a0cdc0b700de01cc03b80751d821a4407d9088833302dc037849d031600fc016811f01f6027c7e980bd0519062e0cc802e82bb0c1436e85d5005e01bc0ae818b099648bc01f8199823a249a0c5c07700ea3b641908e8282bb01c403a8e4f0642000a01fc02f020a02dc037802702ba189c11984550436269c354803e82f305dc08480b700de062c78e8179005e0474137418b82121f94192810d21b505de046887d10221f9405b806f04fa05dc4c586c3016e023410083230606460c8bd4177816e1f94084802f074201bc0c5801728d20454100932906460c0c8cc8177111e1cf4949418b811a00bc084887d10221f9405b818b04022a0408a86f506061bcc192840b18e5062e3f2883f06461b7c13b812780e6) (q (ReplayFast.packedGroup 6 0x174446092c1026e3252057c885008f0d7c3e28047015e213c08a800d012621dc3f28a1104020034814832720723f52057c047012621dc3f2800d015e07ec3e2811504022db4814849e815f011c3ac80c9002a0e8432483d5062627d45df874f034a541a023c00b0e4205ec16880af008e07bc2c881e8808f003439080b3026e29dc1008047022902be09b80c9001a1d640bd8015166a2e5c5d48a910aee046c5cf8b7f028204ea00ac015015e003450840b3809a05ca00ac015015f054c05d40158176005438b8577015e02cc3528360816715dc09040af817600542bb800b016602bc3ac87190e2e1b8c05c8175026e2ae45538b9f17b6045c82640bb81761c3400a85792b2902ee3868717250502ce386871902f61c545e280bb015e032438b8cc5002a1bfc371812302fa062c5d690bb022e02cc856936281672eec66a80b319d9062e386871902f62cba0bec17b001a2de2091c719024605ee005814c802b05ec3868715002a2f1405780c919421c645ce8717193600345ac8cb30c361c243f1931082f700343868717015e032400a8b590e322e746508cb30e2a2f1430d8c9b0e121f8c3ac86e302ea2adc49d959482eb174c7994015802a054c05787590e3204dc2e986e31e66273a00ac1530e3202bc3ac86e3001a2e5c5aa817514ee08044e780151e6604520bac7150e1a07ba0a9c7190e2e047464a4127801a017205cc6eb0dde02e2091c70d191902ee30d861d1a1102e68bd874722f902be38b870d23f202bc34e88ca815f1c5c38c81af19450286aca957f0afe4a0a041d26d0fde000a005c083039602e45918083017617643ad83a90e761b8c79780af02ea02841e395ab0015028604180bb0bb21d6c1d4873b0dc63cbc05c80af014205d41fd800b83a21d6c00582170516281a05dc885017302bc05080bb01721d6c0419485015e02841d4817503a2048c105821709121d3c3a99385094a054a091c75b22e902ee05780a10a8e020c3ad83c703a237b405d8893290a002c65140bb814202bc05cc1fb009e2a32057c1d50105028604183a91cce31c40ea80af290e2262041c0bb1cce020c05c81230182024c43b87e50142003409390f108661754a24836c824f07143b889c7205d048e05d809310ee028400681150402042e3f280c7142240a409140c7822a08043f28a112052426205dc0b90142020c3ad80bb018e1afc360812707f622142e885190215049e2a380bb0172031c35f87a3192a2294a84410ba4123a72063c0bb0a8e3ff406387a31929031e44280bb1ffa02841fd85470172020c0ba875b0ba214640c292092342514490b86ed1f9a325205dc547195e020c2a38a8d02fa1c84442886121e204fa05cc083017602e40fd8a8d018e25e205cc0b90eb61c641e5896b01762d4a063c08301fe07ea05dcc8b01721744a6a81fa8173020c22781fa8143028405d839d0eb622140c58861238650ea050c3c7073a05d43ad88e701421c5c5df93150142113c04140a18eb60e741e388e703f5020e0508175010602e41d3875b078e239c06386ef1f3a1c5ca26817b00521172063c75b177e4c52050c0b9014249642a3810b02fa031a085c721139a3ff44f140c7939a1e8c48440a181061c8400280b9014200347338df51d8a1c5c027904710de032c6ac40b98172151c0638143001a2944a0287170be6042a063c0b90a8e4b9205cc0b9018e13fc95d40c789fe020c00680c7024e007c2078f432636135a093c08309fe116a063c1151106116a05cc3cb0e32020c3ad8127018603044b54083ab72020c0e140a18286064c38a80a10796391c0e384a92b0902862a392e50a8e064c05c81150142094455083fb010502861d387cb04a2084c93c81d7014241f403f9067018d02e60c987cb0ba207dc05c8e9b138a55b47c38c5483ef020c0c9c7210cf505d60c9800d02ea01ec011807d00323a9c10c81150ffe2c8a0bac1750bfa03241a181f6832705d42fe81fb0b9a0ea40ba86030c0207440c9875b1d4e4ab410b92ff0e9d064e0ba88850b9a0ea430186010bfa03243ad81930e761b04718939e82eb05d40fc81d10406237c3ad92ff2a021d4c376816d042d080e2538943133507e63ad817503f2080c3a883cf0a9222143ad81f902ea080c3a883cf0a92045410080c91c8e151c0068f310e420e9ca348a112afa162451c81ef14ed080e3ad8e470a8e032438b8203074e086a101c1750dda080a10dd4691945083e1118b8e82eb07e45918c8b0eb6172c7c385c10dce1b8c0ba85bf0ea24b2497f82fd23aa27249454203a32e22120fcc3c707360e7463885470192125465741f78a8e32ba0f9c7070a5d077e0ef8b6483cf0e8c19441c58bba070656b86a100b9069611794232a75024e0d2809303823174049883d03f5070604981fb034a1c04381869d107a335a049c09306fe07040e1d58502850706049802112f1024e55181a5009a024a057c8af11d9005e00b80ae8353005c829419b802e380a0ccc017203d065600b8fd6817b0ebc2e980c91b9e4ab405e86e50e9a1a342fb8b36832746047d8417799ba1a8458a415d80ea33aa083c70d0df249bc88a85f31ffa52fc1a480ad0a8501d634e803f00ea327c2c78a5e80eb1a7403a8ce5007e165452f4075807e0dfc661858314bd00fe01f8075020e33d205fc0312a3901d603a80bf19ca) (ReplayFast.packedGroup 6 0x55c54e8d68806f042c23180250402004c39a87370e5e1be437d86fd08fe55cc6968da1006e04a45a094810eda1e6c3c680f901f6359c6b781571fe60364aca4129821611fc2a785631a5a0564ab985510df21bec8668b1a821700941288143021603bc696410b8216048e235814282170094128814301de3492012c0251b4e03d602a80af8df611e4848409f857a57eca4040298dc61cbc4064025804a004c39a87370e5e1bec37e8d991a4236bc1608037005209946d681ed0d9611bc800828f0fde08942a88159149100a6690847f05c1009600987350e6e1cbc37e801904ca193c0f680251a7a36646908dad22be38d43b7877b0aa208943f7828f0566456c9268da8804b07b437e926d01c601e473c86e5054a08346f28691157a38b200cc6f908fe179a009c013015e006404f8143004a00a427e823508d6349204fc0af0052004c9a3801f2735009600c8024805300a400986f9000a027c12a82591b59027e372809f01ea1a2c05780131edd03d600c8c471a42095c696409f8052004c05787351562027a014c01902461b9437180290ca5027e00c80130df21bec04f40298dca02bc0098f6f0d16006439a86f90df6090411c8d2f1a5a3464623802909b6027e21d841b1a4900a66238019015e004c7b78d270df247c44c38d251a3a18cc33f8d088033004c0a1846d002602bc7b787350216136c8f884d521b200a4373809f27b60064277935d0dd20a84580817f055203ac37d801f0dfa04cc2018ab10c7204a46c98d531ada193c07a81eb1b09027e00980af1ede1cd408584db23e2027c26a412980261cd4057810b09b647c47b78db50dca1be43458dbb0252090c4c38db906e2364a094c0130e6a02bc08584db23e22ac437286e30ca6095c6d3410b80261bec21d810b04ae369c0098143021649cc12b84691b55042e37d8013087603bc0a1409f802602bca758143013e03be23b846d1b71027e057801321b2007c0778735150649cc5a884db013e075407786e30e5e44c43a740eb806e00d46bb40c588de119c6944025824634b412a8dac803302bc0628013004a1162009c73701d625340098019021639ea00cc01301d601f4372807f0d221cdc374942d00f2006401186fd0432364469e8d75052a23dc34a88f2802703ac03e86e500fe1a4439b86e9285a253403c84630df208fc12a82570492362c6968d971a8a35ec73d826b052a004c478833b15b903ce65188ca81d703ac37286e30e5e1be437d802f03fa03cc15888a124ed048e12b82591a4104860179594822f02ec34941138a9e3522085c24d1b5903ce371872f05a60b543a740af815e1cd496086f90df602ec25e86f90df602ec34e872681771bec01740af8dca01f403f86911359029e6df8d2d028642c42348db880b3043402c40619ec6117c5138231031d013634e804780c201340178cb32722011a030c061005e32cc3ab938f0286067c5214061aad6290c2bf8c92809b00bc72d8cb2808f00bc65986f91306005402385f31ffa0184a5f854329ce02b40588148808f050c5218583192500be0578047005e013442795d0812f02ec0b9402f805e025c023800d01e6002c023802f026e025c5da804d001a029c51c81210b1230646588b55156629dc1738201012a2c1a05dcb0d1679029e006802f012e04dc3908145022a080409b8721017629dc107404d801600bc04b8047001a013405380f3826e2d94ab58bb119f62b1467b81170cba4742053c721014e02ee2c481ee814f02ec09b8bb50e4621dc43e87e50fe62044a8a92e90402029c6518aab147257441f18c18817704dc2c48b54809b00bc006804d022a0804049810b10ed017604988770fca07148148770809b002c0178097001a02ec832804d0966024c43e881110ee1f943d98875020a017465a8cb1156a2f5c380861b07ca40a455986e1057e3ffc296818902b6057ca698c9e8177024c43b87e5005e011c006858916ca4a5c0794097808e025c61840b9801a044a053ca97151d025e05789f1008e00bc09b844f1945024618c92b2805f02e401780472ba205ec03dc27d0746024415a91ed05f6084c03d8acd00fe09fa03dc27d0746024415a821323da0bec03d80a681230e8c03c8091012e09fc053c16f02d6029a05cc0bb008e00bc0d7800b001a1c8451c8ca313c63064382844f02421c8c43b887d0fca20440948589017232c45ea812318c504a65b28fd12af9048639094d703de19748b340bb808e5742017c0af008e1c84017884f066100be05d800b012621f44088877001a00bc8328121025228ac091c7e50d3a048c5aa4129812621f440888770fca01745eb81239bce40a2090c12116121a9465841218d3a4e82017c02f008e00342c48b64805f02ec04988770fe61f94023800d024208042c48aaf17ce00bc0794121812621dc3f2858903bd02ee05d80470b1255f205ec3af055e05c415b40bb8172319434e8c6281731a8c34f8cb0816716347df40af809a2d5a023c00d008e02cc1d780b9017a02bc05d40bd808e02cc00683af0172174c0bd92c10eb207340e98217017902eeab181fa8173174c9e640b38166050444240b3816604a405c804d2a7902e661180b3023a273a059c047110a2c8c46080af83a62af2023c0af0166024c43b800d008e01340e2954106ae1a944188b08815f050405740b3815e)))) (q (q (ReplayFast.packedGroup 6 0x7c00786cf1b3d007e007801f0d961b543278dc0803f007c31c800f004a118c02082c100fa08ec0628013202e216c3bb913b0c9e35f203ec0410582193c6d740418c72007c007802508c61be4114822f0dfa05cc00990170caa0104032807d04ce034442c885b0fba1ddc17695f11c5e0a3c019808281a3118c31c86fb005e19ba03ec4630026405c37c807d018b19bc33586fd15fd01f642c87dd05de0f840d640659af208ec6d54041806a52048008775040a529a012c6fb0286031423a8db72122193c21d91f100aa37042598d43004a35e200fc00f0df634a436a801f02860314692843b23e2424432784b31a2601546978d19004b0b047ff401f801e34a436a86f90df6113c58d400f80261be437d8025001e195406880d3003e347c06182610082193c2278d2f0d9655046854041804a004c007865501a2034c00f8d1f01860984231894d0df21bec05d8d0b0d9634bc16f807d25c201da00fc00f0caa034406980250082004c37c86fb01ae35cc6cd863300ca1dd4426826704c2038c00f8077129a44ba00fc0131c6a15446a68d730c6613bc23187370df21bec37e921508c203cc6ce801f208e146428f9057030634ec06c90a481c7118c37d8639089e03b206bc00f0caa0094009826101a2118c01280d30082035c00780630eea213437d80e30c72193c22780eb0d9635f46dd863301db325433640eb889e18e4231894d0dca1bec373866f0cd63c7c116822f188e047409b8f230d161aac7a740e381a2118c01280d30082003c37c80bb01c61b2c160864d2001038e00780bb0df20344069894d004a1bec37380e301d60b5c78c80770bea2c6a075c6f91a16004c37287370df61bf41578b31279202cc6bb8d7d10d639e4263869081c71b4400740d99c6a1be44a686fb05ae3c6408281f500ee03ec467857919a9034e23c80d1801e1be40a18367028616640a1800f0b1e5542061cd190c663492059c013020234ec69a82911a7101f616f84f3001e195401280130dca1b8c39b872f0df21bec36382670cfa00bc3a883471e3208dc1578691003a2cac0b281011a76030c69a400f80fa1b94276800f09e61a2c2898c8a80fb0344059800f08c601f4012801308fe11e46d08d7b0082035c031876d0ede3fc43bd95891b1603646cb80390cfa39e40698dc50cfe36f206cc0ed1bdd034e009847f1b424bd4a3084b301a63512068c0b3001e118c03e802500261cd439b872f0c7211fc23c95731b42010406b80630ede1ef4068921508c236f400f840301b22d042a88423096612ec6a280e3235606ec8f782ae81b31bec37e92d681a3003c231802508f20104059847f0026368406b80630ede1d943b6879b0f9a18e403e85630e6a1cdc397854f168235ec0098da10766538413382611e320b748208d9703ca359c14882bb206e055c69895c7040d02ce007847f1a59003e03e802500261be406c867b0c7202cc68f8d1901a2349427786410c8e34bc68d958914ca1f0c689882101c656442928d270966003c6f78d1c81a334640098d1f02861cdc37c86fb0876134415b810b1a2502ce012814309de02cc2368d77046a02bc2b18053022502ce37c80d9002619ec31c864709de02cc11a80af23e2158c029854f01d63532059c1430df2009406c867b0c72191c23684ef01661bec0778d8501a2562403c8ff10eda54ac017912f0b1e160c64d40d981b234b2094cd2d00ff091c690406588c6004c37e806300ca01fc0ac80851a99042e14b813c81df004c68f846d1b3503ae6a58a65000503466c28a651a8101f603e802501a21b8c39786410e9d02ce39b85290a42574c0a186fb01662bd2068c0130df21bec69680d908c655cc22780eb0b860984116864f20d60342075cd7b006a004c6d080d708c6018c3b988170ede1dec39a87370e5e182c28c80eb01de2d042a881590b4204540c1907b07ee35140c88d6e81df18449388dc30aca359a075c7350e6e1cbc2a78b410d5a35ec0098da10e6e1bec15b8d45052e034c1cc8b0281b313bc39a87370e5e050c0778235015e158c029854f168101f6371872f00fa1d42068c0131a5a36846bd8db31b86371406b8035057e06d427581a88187344c01c8d3880ff004c06b80d11a7501f637286e30e5e036403e807f01861a444b540d989e2009400980d9008203ac6dc8d2d1b4235ec06b80ed1eaa184429384630966018c3b7877b0f7a034c6a28e2d1b7a101421187350e6e1cbc37e855101eb02145a040eb8df211fc33d404181d634940208d1881b31be406c84850cf5036601280131a5a36846bd80d7006a3d54835861108c60fcc03184b309a21dbc6a2877b01a5009607a8024806f158c2a74025806e253408580250df21bec27780fb01b234940948d150a9e037c0aa85632446345c981851f13d504a60098d1f0dc61ba439b86f90df61bf411d878d011a04bc68d80f9051e060c15e80ed033a344c159803d110237bc1f083650359036607d846300261bec0ab812904761e3404680f9051e357c6ae82bd01b104a607d815902ae1b8c39786f90df6351c07681b302520a243088750825306e409486f90df6113c03b8519074904a60829559089e053a07dc6f90df61bf40f49595089e2bfc64a40d981b21f748108efd22be055c6b140d981ae253437186e90df20bac17683e10d9606b408283652b2a) (q (ReplayFast.packedGroup 6 0xec01c801f0df21bf4004802907c20dac1f88271002e0a3c0038d83057e0bbc3ee90211c5e018c0198030800f1bf415e82ef0fba4084811913b1c5e018c0038033006a35246a889bf067a421c6a340178026405c02b82f10fba1f6481090231c5e018c003803300620af401a8d551aa20cf400b8d471aae15b498140358df61bf4097908b033a34cc24c8d3e80631bec37e8d3700fa352a014c013001e000480b803b028600e400f802904c219dc01e803100c6547480087771b1202d416082bb105e142c6c68d7f249a12dc6c340318dfa00cc01880351a92021469a403d817600f2014c009003e1bec12880291b16015414790af011a0414a9f8d4a80ab0024128801f0052362c00780130002405c01d86fb0dfa42bc082953f1a9604bc0c1819d1a6e014601891f51c5d00a60048013001e000480b803b00720af401482ed0fba4084811807f092100f637c832a8013004c000803b0072007c12e80090df21bf40b987350e6e1cbc37d803d044a00cca8e86a513f229c201ec6fb0dfa0144098812f137e067414780bf1a7900060328d15000234940078d290df61bf4097803d1a5e139404184bf010d00f601d800f1a52007c0008d2500aa019468a86fb0dfa04bc01e8d2b1a421b8c37486f9163607c42b681d50e960d948574087833a344a041cd2100ca345402a8039003e346c15e800f1a52036c01d86fb292e142c147882b105a023481187671a320bbc56f83e100ff0cec857403d8306138c0ce8d13097e00f4081406580aa000469286f90df615440178cba80ab00e400786d31a5100060078d290072000436a80831a59000601c806500aa01fc6898087003e346c15e800f1a52036c01d86fb05da1f8441780a7041a000425984b9128a528c69340018e6e004c03f803b001e34a401c80db00ca344c02a8087003e346c15e82ed0fb61dec3f0882f014e0acca4b80891d9e13840008d2f1a4e18e492640a78df21bf437d8feb16122cc425985890a21021e147829315b2347203fc0652b0601fc0078d292aca349c27080650072007c68d82bd00761bec36a94970966101c8854083ab02019203fd56500ca015437e828f0b0256040078d2900721be469686d5188e1882032c01f0076050c009847b04c101068ee82ae807700e400f80130df2118c01d8d1b0082349403282611a3219ec31c8a6523e2344a032c4630df600ec0208d25080e4c7a020c00f00761194694403b801e562c23984630df610ec007801f1b1200e439a840723e24c7cad38d431af218e45324039801e004c6cf8d1f202e00e437d86f9024100e601c876f0ef6004c01d81591a9900ee00986fb0dfa4b5c0978183007634ec01890df010e366c259923c80771bec37e807c8073004c37d86fd02c2366c239913b1c5e018c6b98d3b006635346cc808d25ae04bc04e923c804b007c00780131a5236246cf8d79202e0a7cac4401f803e003c00986f90dfa00946cf80391b7e00ec05d804100ca01fc10282911a1636541738f1906d6308203fc013001e007c37c8025007236fc020823b0e6e1bec37e807f056e0abc78c80e11aaa01f60ce812e8083003c0128daa8073091c6d54025804a00a614786f9022d009602082470052004c0078025202e007c39b872f00720f841b58f19055e01fc6d08d7b1b2e00d415d958f0fba4084031816108c6429c6dc40398082091c0148013004a007c39b86f90df61bf401c8f1929c20d2c03e80bb00fe038415b80c30106029c6a440c380261bec6a680a7833a235a041c6f90daa18c4685407d8026003c80b80571b4235ec6d98d67006a0afc0d8819b1b8a49340538dbd08c613840d440398082091c0148013001e009480b801f0e6e0abc03f8da11af6365c01c8463014e46b46e287ad1b7900e602082470026007c39b8029055e01fc6d08d97057600946bd8035001e405c371872f227600e43b6867d20021f34366807d1b8a08aca70950680ff1be405d8b2a80fb004c371872f1b4235ec6cb91d300fa076433e8dc506f60b7c7e085e08083004c014801f004a003c80b826701761be433d8d7500263664231804100261b4c6cc4041a2761ddc41780350df21bf40b98d0b040a400405a86a30a1500a6012801f001e004c11d80291b3208ec11e8dad017629140f68013202e1b54041828f008201fc1528da51a7a0afc2f840838df2342c39a86fb0dfa53049368da709ba21aa03fc2690dfa1be401d820107660f548708bf4808308ec11e8dad0daa1be405d8bc51c6a1bf401d822b03da08046c882bb00820ecc1aa8d610df2342c30d833b0e6a1cdc9a18bf52052406c3f1815b035603dc7d581f319ba066492584e109c6169c01f40419b221b9437186e90e6e1cbc37c8393288236945fa837d1ad625ac3a881810b761a42014c1ed003e00a2012c02504763482012c01f00fe34b405d86f90026347c0078d290daa342c4e086fd0076036c39b82671a32030c9e48205056e0abcab28f191a4e53841a584e11a46345c15f81b10329007e012801f001e0104323864f1b7e37140418d7b047636b2041c6cd05821bec03e846308d236e421d91f109663ffc6a2407d806a1b3416082992001010600f8128804b007c00986471b41007e0128013003e08ec6cc4025804a004c00f8d1f001e367c23a86550c7235cc751877504ce213406240258026) (ReplayFast.packedGroup 6 0x4002875700ea0b2c009800f162e05d489980470b16337a007c6a102b900160028f07001e001600e8081001a00745b18005182e433c6758013003e024c427887717ca1f9418383230402005c3518c74803f433c00e8ceb023a0ba200ec69d003a00340028013182a2d8400f8be302a2005c171401f802601ec096401da19e0074334803e803b080408490cf14ee1a745d4809310ee1f948148be3109e04b200cc3a306260f441c98395050205ac066401780b22a7a009c0170d3a004c52f401794ba004e01f8599219e004c00b80191166007200cc0130eba118c00680cf0032007603a8583197900663888f6d0429005e2c780751939004e0ae80170d3a004c01f401788a63392009c59514b9003e34e8178801300840fd400780022c7a002c00b219d000e002833b026e000c80a40058676000c09b8005181a161450c4005867604dc001800520ca164450c4005983e175487881430cd2003c0068b3c80070cec09b87050e42000c006802f000a1754003872310fa2044004804f012e003ea9191d080130cec09b800d00122d6c2c280d480130cec09b814d000600140038a77040200246698c5117b602549d74009800a000c003802f23a204344534007805e18e419d81370cba19840a190f12866552a002c02f110a013c08a8201067600340018137000a29dc50840058cba51d2001c0070caa0cec0a680051c761ae438a802f0c3e2534a9b91df0452000c0278a050a724cb418d83910716531c3a78f4f0e62022a001d1df067600bc09b8f6f195e03240018f4e800b0cec09b802f0e42340c00288eb21e25192003c33b026e05340038a77040204540048c5117d6025459040098676053453b8201022a47440868705026e1c8c43b883f0fe600bca9b89d923be1754134848d1e3600245f1919f0ee22f6c1688f1717cd002635c893f15d5001e19d800d026e2dac0038b650afa164c02f8b5a800f053416881c0800710cc0518162800300040038481000e1cd439b86f90df61bf400b812f279a0074001844f089a00248c582888007000400e80030026003c37c80191b4636ec6e08dc51b5e1b54aac824f1a1618cc6be40198df6007400986f9003e07c403b8018803f1bec00b801f0dfa1cd439b812f279a4b0200fc6fb002e1bf496b86f90512447492e401d8002120c00340178002001c2418001000e000c00986f90df61cbc00b8563163603f4aaa828924ba1cd4904806b09f6033400480df1b8a00666d086cd1b7d005e0008007001e118c00180130e6a1cdc397854f016e356c6a980fd049e091412d8d491a963ba45a0400f800211f4003c00f0006000437286e30df2005c00380190009001e0078001000e26e400187350dca1b8c39b872f1682153c2b180192a05001e007800300021b943718017000e00661228652802f005c007c00f1b56000c371872f1eaa1d32007c14308ca003c6d3400980061b94371945c800f003c0a1800300261cd437c86fb000a46b46e28da11b7e36e426a86cd08a1000e0008007049e000c00480bb0002004c39a87370e5e1be437d86fd0032153c2b18481090611f46bd8db90aa22d64659820505122c2c035925d2412010200cc003001202ec000848108fa007400986f90df6154400c8cbb1ae61b546bc401d802602ec6cd8db70daa54fa00cc6f90df615443198cb2802f096c0004003800e000412d80090002004c39b86f90df61bf400b82b7000604bc035801905124f7c0e680b32a1a477492e40198012000439a87370dfa1bec0358007048a536407c8027025e4f3496b804500260adc37186e90df20cb4aaf90e923ba0d9405990af03aa29fa001c0130e6e005c15b800901761cd439786f90df62d0400193df089e2caa00bc6f90176565439a86fb00f2005c00c801d003e35243198cb3027e15e49608070803f002437e8084803b002439a87370e5e1bf407a401980121bf40428d52802f000423e80088007004c6a48d4d052e000a004c0bb000e000400987350dca1cdc37c86fb0dfa03941278f7f00da246476d801d0092096c15b800901e22754059900705b60a1c34381b71ba900260098737056e1cd439786f9168235246a68d53000618cc14b8b26800f002400380171b5a1be437d8289089e01da00bc4830001001e0048001002e36b400c80071b5500660748a7c802f00240a18001001e369c2338f391b55003e00086fb2acd002600086fb001236ac0078143002e119cab38da6802f003c37c85e71b59003e000800f090636b2007c0131b3200246d586d5129a000439a86e30dd21cdc39786f92412186407291dd21d206f42008da5014a0b7c1ae921d188e2c3caac40098002120400c80010012369c02480ae8013048c6d64007800212c424182851b4d00060048001007600e400f800f0df21bec37e80071b12005c6aa812f0052060c0ce8d7919b2350a00bc0170072003c00f80071b1200240098001202e00ec37c86fb0dfa00ccaaa80df00c636fc3b682511fe235e4088833b035a032c1f881cb1b62177c6b280370411005e007801f000e362400480010076050c01c86f90df618e422780250052355400b82888053004c80b86fb0dfa04bc0468183033a0a3c0288d42802f1be437d86fd0066027c19d81ad03aa032a003c0390da6001a004c00f0072001c3698daa800f004c0078001202e))) (q (ReplayFast.packedGroup 6 0x76a2a802f0d4200b2008c07b00f207547a48067001a01641d981c9004e011c2f9882507960f343a5814f2b6a4eec015801d00220c92015c173008604e401d40118fc61fac80c8011122a01144e88016802300444e8802a80fb0034036407b9e92017c000c7610c1e000203ccf4905f2018203bcf4900bd01d6035803e80e701ac016405983aa3d240018f49001a1a7402c404f809e0182038c58702850016251800480df014c095406d82e601ae34e8002803b0c1c182802a8007000c00e4069800605da033c0032b29019600189b480c7000c1d2406180061a4a02fc00315a9017600189d480b3000c1a6405780063372022c00317c1010e0018b5e807f000c569403d80062a1201dc003167100d60018b58805f000c573402d80062fd2015c003170500960018bd88037000c570401980062f0200bc003157d00460018a948017000c55b4009965e000e0018017005e00340048011003200ac0a18b23001623c400d806714a1006e008802f0032070a005c011000600bc015800b15d2006c04988770f66002400b86a1159200d4430401b800600b2008c8850007005c00680090022006c0018093018e21da001c01700160044001803a8037006c017804f19f1006e1d0933d005d00460178019002e00ac0088332802f006c012803d002e2c8a012c009003600bc971805713fd005e01280570e32005a012c01b00ae005c01286f12b5e00fc021851d1579010e00d803900361bc4ad7802f0a7214fc02b80170bae1ccc904814b00c100fe0178057004a14e461c4025803600bc02b8017001600fc012803d26ae117a01ec3af007100960178057002e00fc00d845f001223c435089b0803700bc2eb801b0eb20114442401b805e015c00b87191916024c43b87e500160034442802500364d5c77094e30086063401e830314220c94086899e8087015c0178c8b110a006c77094e300160ebc9ab8017100e175c022816d0086389c300873f26ba05a410980bc8087338425394a30085015e017805900ae0ebc99e4059801200bc02b80ff195d015e028802e80770024107402d801a0712015c019002d00964278016803714ec29e86f101ce076a004c6a30d3a00bc01280090b9e1d64015802d003500260168009179e059c0048025109e322a016c127005a002409b8115058e024a016c025001200bc02783af00760b6200dcbcf001300bc012811d0012006c0128213023a201c02b8143020a024c43b80b90402420c20f8419223604343f29029005a1a745eb8951165100b608e884f0049006e08e8025109e002c02c83d700ba02e4017811d005a006c01288070baa024c43b87e5205e0434a18402d81720c7c017805912c604740128807012621dc3f2802d08720174817810d29fd01760d180570b32050a02cc02f004a0ebc5fd8e7b04f6117a02bc019005d01561d485d9003d009634e80550d4a009458e4055805e0dfc34e86a50819014600c8884806b043c06e401d803a00345b8803500a20072024c0190b06050a01aca731596043c02485cf00aa015c5f78035184201645238b2680b30e84019405793ee001202ac60b00dd0126305806f000a01545f7869300920e9202accb3030e2b2a00ec69314e60074027813e80a31d6457b803111fd01261d08038804f1744013404180a24e447fe85f3215640d4386875d020e012402080b10269014685593910cea2b42025d52d214d01262a19312808f0324002400180023e12022c0011e65010600080ac807f0004113403d80024de201dc0011b9d00e60008bac806f0004932403580021e22019c001211900c60008f34805700048c7402980023812013c0011cc9008e0008e8e803f000439d4019a722006400f802321e2007c0504023804643c4018401f843a175454c804b003e008e01384330baa008c0ea837728920ee2011c0330052008c01584330baa00d413d862b17f500d6349801921e2051c6574033803205ec8d98433005200ac1ba8b2e805310cc2ea944908bd009e8d98027005200cc00084330a361754a248ebf0abe3874378853f006a48bc01b809d1646079c3a08454806f512497381e705061f4a01ac5d50866157c37a8e1d0a360e8c34780990a264b9c0d3816b24c2078414080a8806717542198027289246cc22f8001024a10cc2ea9449074600ac01992e7050606fc0484033874602740cb8091164500a69ee8027803243c401480270063002c0a38003061100a60008433043a2eb40f183a11fe9007600e9594804f00344719277236610cc2ea90f1004e157c37686f500e60772013d1b30d2602547cb8310803b33f42bf8cd4803343c400e81fb003a43c400c851919f100962cb8860803f10cc2ea800d0341006687884330baa13542509449187a007c00c8502803f1bd49b7804b2431006600090f10baa10cca24867706861c7411784d52c46006430f8c3d0dee386429f801f03fe01a4047809b0601007e055821c803300042ea800d0866512433b871d045e1354b11861f0942127400e851b003242cc347919303fe080402e401d803a10cc00f947f0baa512422f88070d25007e2ea84330ac2003487885d5086651241a183e7174e077200ed47f24ed005e0178001002e059c09b875906fe05d408e86a50d46276c2c28af8802f4b940a1802f06fe2942009c0010ec5003e2ca8142800b) (q (ReplayFast.packedGroup 4 0x134000c00f0012001c5688000801f54b4000400da1560002005c05b001e55aa003d3910001001633c800080070104000c001000600240028067000201240314001801a01b4009800100261d64031800b000e0182005c00d003201740098047002200540058063001a005c0228aab0071005e03185d1008e1d64006811b002e2aac019400b804a51540054019802600443ac806300620194ab180688027000c34e81f08023158c0358b1a8013013c004919f0e6204649c786750021002600980090eae012a004c013001a1c44004939722460854398885e802703fc0284011a1aa468c38882110013003400487311eda00242ea80108013467c004912300a63d240108539002651fc1b7925b125a01bc9ab80191646047c029871f004214e483a9089005200da00cd32521122c8a009d3c700110046010805e8013008403040058d3a015a000cf490002001400440018002001400980c1002217443b0801f2b6e06140eb8c550ea6073c10b401180ee00167a4802700c500060008f4900be1d8402a8f49000a0dac0088019004e1a8400d4011808e3d24033800d0be600440218579009200d2008c5d10ec2008c03a807300b253247d940059e921d840ea807b0ba200448ba81d70c221de426c807d003a0014004401d80b2007401e86a1007d) (ReplayFast.packedGroup 1 0x34002800100b601c4003869d0006298a003c00314d100060008005000e2924001800a800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36356 : (runProg 6 (evenMask 217) (s36356,get4 s36356 0) p36356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h76 h80 h84 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R Z4809 u76 76),Z864,Z864⟩,⟨Z1654,(R Z5605 u120 120),Z1654,Z1654⟩,⟨(R u127 Z2441 127),Z6818,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1064,(R Z4931 u114 114),Z1064,Z1064⟩,⟨(R u99 Z1851 99),(R Z5739 u114 114),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2745 u61 61),(R Z7097 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4263,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),Z5266,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2030,(R Z5850 u120 120),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z7642,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z651,(R Z4567 u114 114),Z651,Z651⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5428 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2250 44),(R Z6410 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z4840 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1729,(R Z5641 u114 114),Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z295,(R Z4024 u76 76),Z295,Z295⟩,⟨Z1105,(R Z4996 u114 114),Z1105,Z1105⟩,⟨Z1903,Z5766,Z1903,Z1903⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7238 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z476,Z4335,Z476,Z476⟩,⟨Z1296,(R Z5298 u114 114),Z1296,Z1296⟩,⟨(R Z2077 u120 120),(R Z5990 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3071⟩,⟨⟨(R u80 Z691 80),(R Z4651 u114 114),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u126 Z1535 126),Z5476,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2268 44),Z6526,(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R Z4861 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1762 u114 114),Z5678,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u99 Z2645 99),Z6916,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u71 Z324 71),Z4084,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5030 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u54 Z1940 54),Z5792,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u127 Z2866 127),Z7337,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z518,Z4391,Z518,Z518⟩,⟨(R Z1364 u28 28),Z5353,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2121 121),Z6070,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u71 Z745 71),(R Z4721 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1580,(R Z5506 u120 120),Z1580,Z1580⟩,⟨(R Z2345 u125 125),Z6686,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3498⟩⟩,⟨⟨⟨Z163,Z3818,Z163,Z163⟩,⟨(R u84 Z1019 84),(R Z4881 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5710,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2674,Z6976,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z363 71),Z4215,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5220,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),Z5818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7567,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z615,(R Z4459 u120 120),Z615,Z615⟩,⟨Z1391,(R Z5391 u114 114),Z1391,Z1391⟩,⟨(R Z2188 u108 108),(R Z6194 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4777 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1606,Z5557,Z1606,Z1606⟩,⟨(R Z2422 u63 63),(R Z6754 u28 28),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z887 u20 20),(R Z4817 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5614 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,Z6831,Z2449,Z2449⟩⟩,⟨⟨Z270,(R Z3976 u76 76),Z270,Z270⟩,⟨Z1073,(R Z4946 u114 114),Z1073,Z1073⟩,⟨Z1860,Z5745,Z1860,Z1860⟩,⟨Z2764,Z7176,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z431 65),Z4276,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5274 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R Z5858 u114 114),Z2052,Z2052⟩,⟨(R u57 Z3033 57),(R Z7742 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4584,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1475,Z5450,Z1475,Z1475⟩,⟨(R u44 Z2254 44),Z6430,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),(R Z4845 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1737,(R Z5657 u114 114),Z1737,Z1737⟩,⟨(R Z2556 u114 114),Z6893,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4039 u76 76) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1114,(R Z5006 u114 114),Z1114,Z1114⟩,⟨Z1914,(R Z5771 u120 120),Z1914,Z1914⟩,⟨Z2825,(R Z7252 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z486,(R Z4348 u114 114),Z486,Z486⟩,⟨Z1317,(R Z5304 u120 120),Z1317,Z1317⟩,⟨(R Z2081 u120 120),Z6010,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R Z3120 u108 108)⟩,⟨⟨Z705,(R Z4676 u114 114),Z705,Z705⟩,⟨(R u126 Z1542 126),(R Z5482 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6546 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R (R Z4865 u76 76) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 Z1794 99),Z5689,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2651 99),(R Z6922 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4099 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5044 u114 114) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1955,Z5798,Z1955,Z1955⟩,⟨Z2884,Z7352,Z2884,Z2884⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4400 u114 114),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1373,Z5361,Z1373,Z1373⟩,⟨(R u121 Z2128 121),Z6114,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z751 71),(R Z4739 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1584,Z5530,Z1584,Z1584⟩,⟨(R u126 Z2380 126),Z6714,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3824,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1023,(R (R Z4886 u76 76) u120 120),Z1023,Z1023⟩,⟨Z1831,Z5718,Z1831,Z1831⟩,⟨Z2683,(R Z6993 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z367 71),Z4223,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1198,(R Z5241 u114 114),Z1198,Z1198⟩,⟨(R u7 Z1993 7),(R Z5824 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z7583,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,(R Z4492 u114 114),Z625,Z625⟩,⟨(R u84 Z1422 84),Z5401,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u99 Z2230 99),Z6230,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3333⟩,⟨⟨(R u1 Z817 1),(R Z4782 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5569 u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2428,Z6766,Z2428,Z2428⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),(R Z4826 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5622 u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u80 Z2489 80),(R Z6846 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z287,(R Z3995 u76 76),Z287,Z287⟩,⟨Z1077,(R Z4960 u114 114),Z1077,Z1077⟩,⟨Z1885,Z5754,Z1885,Z1885⟩,⟨(R (R Z2770 u118 118) u125 125),Z7183,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z453,(R Z4303 u120 120),Z453,Z453⟩,⟨(R u121 Z1271 121),Z5281,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2056,(R Z5869 u120 120),Z2056,Z2056⟩,⟨(R u121 Z3047 121),(R Z7757 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 Z680 80),Z4616,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1490,Z5460,Z1490,Z1490⟩,⟨(R u44 Z2258 44),(R Z6454 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R Z4850 u76 76),Z954,Z954⟩,⟨Z1743,Z5665,Z1743,Z1743⟩,⟨(R u54 Z2573 54),Z6899,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z314 7),Z4059,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1125 u118 118),(R Z5015 u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1923,(R (R Z5776 u114 114) u120 120),Z1923,Z1923⟩,⟨Z2848,Z7309,Z2848,Z2848⟩⟩,⟨⟨(R Z490 u76 76),Z4371,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1336,(R Z5310 u120 120),Z1336,Z1336⟩,⟨(R u57 Z2089 57),Z6030,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z4684 u114 114) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1547,(R Z5488 u114 114),Z1547,Z1547⟩,⟨Z2323,Z6582,Z2323,Z2323⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1011 84),(R (R Z4870 u76 76) u114 114),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 Z1802 99),(R Z5694 u114 114),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u99 Z2659 99),Z6950,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z335 7),Z4195,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5051 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,(R Z5803 u114 114),Z1963,Z1963⟩,⟨(R u54 Z2891 54),Z7489,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4412 u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1378,Z5373,Z1378,Z1378⟩,⟨(R u44 Z2151 44),Z6134,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u80 Z798 80),(R Z4747 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1590,Z5540,Z1590,Z1590⟩,⟨(R u126 Z2388 126),Z6726,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R (R (R Z4891 u76 76) u114 114) u120 120),Z1047,Z1047⟩,⟨(R u44 Z1835 44),Z5727,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2692 u20 20),Z7025,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z387,(R Z4232 u114 114),Z387,Z387⟩,⟨(R Z1208 u20 20),(R Z5252 u114 114),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2012 71),(R Z5829 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z7592 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,(R Z4532 u114 114),Z632,Z632⟩,⟨(R u84 Z1431 84),(R Z5406 u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2238 u108 108),Z6354,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3353⟩,⟨⟨(R u65 Z845 65),(R Z4792 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1638 80),(R Z5578 u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2432,Z6771,Z2432,Z2432⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u114 114),(R (R Z4832 u76 76) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1712,(R Z5632 u114 114),Z1712,Z1712⟩,⟨(R Z2501 u108 108),Z6884,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z291,(R Z4012 u76 76),Z291,Z291⟩,⟨(R u54 Z1089 54),(R Z4976 u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1897,(R Z5758 u120 120),Z1897,Z1897⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7217 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z462,Z4316,Z462,Z462⟩,⟨(R u121 Z1279 121),(R Z5289 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z5974,Z2067,Z2067⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z686,Z4632,Z686,Z686⟩,⟨(R Z1498 u125 125),Z5469,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2262 44),(R Z6494 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R Z4855 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1756,Z5673,Z1756,Z1756⟩,⟨Z2613,Z6905,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z4068,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R Z5023 u114 114),Z1129,Z1129⟩,⟨Z1928,(R Z5783 u120 120),Z1928,Z1928⟩,⟨(R u127 Z2862 127),Z7321,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z503,Z4383,Z503,Z503⟩,⟨Z1340,Z5325,Z1340,Z1340⟩,⟨(R u121 Z2112 121),Z6054,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4700 u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1558,(R (R Z5496 u114 114) u120 120),Z1558,Z1558⟩,⟨Z2334,Z6622,Z2334,Z2334⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3795,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),(R Z4874 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5700,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2668,(R Z6961 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z341 7),Z4203,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5205 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1974 u118 118),Z5809,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2941 57),Z7506,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u44 Z561 44),Z4439,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1386,Z5380,Z1386,Z1386⟩,⟨(R Z2183 u108 108),Z6162,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4772 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u127 Z1595 127),Z5549,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2394 126),Z6750,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R (R Z4898 u76 76) u120 120),Z1054,Z1054⟩,⟨(R u99 Z1845 99),Z5734,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u84 Z2712 84),Z7054,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),Z5259,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2019 71),(R Z5839 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7634,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z646,Z4556,Z646,Z646⟩,⟨(R Z1443 u76 76),Z5413,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u44 Z2246 44),Z6382,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3372⟩,⟨⟨(R u65 Z853 65),(R Z4803 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u80 Z1646 80),(R Z5592 u114 114),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u127 Z2437 127),Z6794,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z873,(R (R Z4810 u76 76) u120 120),Z873,Z873⟩,⟨Z1659,Z5608,Z1659,Z1659⟩,⟨(R u127 Z2443 127),Z6821,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z267,Z3875,Z267,Z267⟩,⟨Z1067,(R Z4934 u120 120),Z1067,Z1067⟩,⟨(R u99 Z1854 99),(R (R Z5740 u114 114) u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2757,Z7112,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z427 65),Z4271,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5268,Z1235,Z1235⟩,⟨Z2031,(R (R Z5854 u114 114) u120 120),Z2031,Z2031⟩,⟨(R u57 Z3021 57),(R Z7650 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z652,(R Z4568 u114 114),Z652,Z652⟩,⟨(R (R Z1471 u30 30) u61 61),Z5429,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2251 44),Z6414,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R Z4841 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1734,(R Z5644 u120 120),Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z6890,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,(R (R Z4027 u76 76) u114 114),Z296,Z296⟩,⟨Z1107,(R Z4999 u120 120),Z1107,Z1107⟩,⟨Z1905,(R Z5768 u114 114),Z1905,Z1905⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7242,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z483,Z4339,Z483,Z483⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5299 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2078,Z5994,Z2078,Z2078⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u80 Z692 80),(R Z4652 u114 114),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u126 Z1536 126),Z5477,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2295,Z6530,Z2295,Z2295⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1003 84),(R (R Z4862 u76 76) u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1763 u114 114),(R Z5681 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2646,Z6918,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z325 71),Z4087,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5033 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,(R Z5793 u120 120),Z1951,Z1951⟩,⟨(R u127 Z2868 127),Z7338,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z519,Z4392,Z519,Z519⟩,⟨Z1369,Z5356,Z1369,Z1369⟩,⟨(R u121 Z2123 121),Z6082,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u71 Z746 71),(R Z4723 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1581,(R Z5518 u120 120),Z1581,Z1581⟩,⟨(R Z2346 u125 125),Z6702,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3821,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1020 84),(R (R Z4883 u76 76) u114 114),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1818,(R Z5711 u114 114),Z1818,Z1818⟩,⟨Z2677,Z6980,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z364 71),Z4216,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,(R Z5229 u114 114),Z1177,Z1177⟩,⟨(R u7 Z1986 7),Z5819,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z7568 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z620,Z4464,Z620,Z620⟩,⟨Z1392,(R Z5394 u120 120),Z1392,Z1392⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,Z3317⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4778 u76 76) u114 114),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5560 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6756,Z2423,Z2423⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z888 u20 20),(R Z4819 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1694 65),Z5615,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6838,Z2454,Z2454⟩⟩,⟨⟨Z271,(R Z3983 u76 76),Z271,Z271⟩,⟨Z1074,(R Z4949 u120 120),Z1074,Z1074⟩,⟨(R Z1870 u108 108),(R Z5747 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7177,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z436,Z4279,Z436,Z436⟩,⟨(R u121 Z1265 121),Z5275,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2053,(R (R Z5860 u114 114) u120 120),Z2053,Z2053⟩,⟨(R u57 Z3034 57),(R Z7743 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4596,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1484,(R Z5451 u120 120),Z1484,Z1484⟩,⟨(R u44 Z2255 44),Z6442,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z948 84),(R (R Z4846 u76 76) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1738,(R Z5660 u120 120),Z1738,Z1738⟩,⟨(R u54 Z2561 54),Z6895,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4044 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1116,(R Z5009 u120 120),Z1116,Z1116⟩,⟨Z1919,Z5772,Z1919,Z1919⟩,⟨Z2828,(R Z7255 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R Z487 u76 76),Z4355,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,Z5305,Z1322,Z1322⟩,⟨(R Z2082 u120 120),Z6018,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u7 Z716 7),(R Z4679 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),Z5483,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6550 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R Z4866 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 Z1796 99),(R Z5690 u120 120),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u99 Z2655 99),Z6926,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 Z332 71),Z4116,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5045 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,(R Z5799 u120 120),Z1957,Z1957⟩,⟨Z2885,(R Z7356 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4407,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1375,Z5363,Z1375,Z1375⟩,⟨Z2131,Z6118,Z2131,Z2131⟩,(R u127 Z3257 127)⟩,⟨⟨(R u80 Z787 80),(R Z4741 u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u127 Z1586 127),(R Z5536 u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2382 126),Z6715,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3825,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1032,(R Z4887 u76 76),Z1032,Z1032⟩,⟨(R u44 Z1832 44),(R Z5719 u114 114),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2689 u20 20),(R Z6995 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4224,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1203 u20 20),(R Z5244 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z5825 u114 114) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z7588 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z628,(R Z4504 u120 120),Z628,Z628⟩,⟨(R u84 Z1425 84),(R Z5403 u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u99 Z2232 99),(R Z6254 u28 28),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3341⟩,⟨⟨(R u1 Z823 1),(R Z4787 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1633,(R Z5572 u114 114),Z1633,Z1633⟩,⟨Z2429,Z6767,Z2429,Z2429⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),(R Z4828 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5623,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u80 Z2490 80),Z6858,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨Z288,(R Z3996 u76 76),Z288,Z288⟩,⟨Z1079,(R Z4963 u120 120),Z1079,Z1079⟩,⟨Z1893,(R Z5755 u114 114),Z1893,Z1893⟩,⟨(R Z2771 u125 125),Z7187,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z456,(R Z4304 u120 120),Z456,Z456⟩,⟨(R u121 Z1274 121),(R Z5282 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,Z5954,Z2057,Z2057⟩,⟨(R u121 Z3048 121),(R Z7761 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 Z681 80),Z4623,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1495 u125 125),(R Z5461 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2259 44),Z6462,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z4852 u76 76),Z958,Z958⟩,⟨Z1749,(R Z5666 u114 114),Z1749,Z1749⟩,⟨Z2576,Z6900,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z315 7),Z4060,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u118 118),Z5017,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1924,(R Z5777 u114 114),Z1924,Z1924⟩,⟨(R Z2849 u63 63),(R Z7310 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z491,Z4375,Z491,Z491⟩,⟨Z1337,Z5313,Z1337,Z1337⟩,⟨(R u57 Z2095 57),Z6034,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z723 7),(R Z4687 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,(R Z5491 u120 120),Z1553,Z1553⟩,⟨Z2325,Z6594,Z2325,Z2325⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1012 84),(R Z4871 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u99 Z1803 99),(R (R Z5695 u114 114) u120 120),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2661,Z6953,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z337 7),Z4196,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z5054 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1968,(R (R Z5804 u114 114) u120 120),Z1968,Z1968⟩,⟨(R u54 Z2894 54),(R Z7491 u28 28),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z548,Z4416,Z548,Z548⟩,⟨Z1379,Z5375,Z1379,Z1379⟩,⟨(R (R Z2161 u46 46) u58 58),Z6138,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u80 Z799 80),(R (R Z4748 u76 76) u120 120),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1591,Z5542,Z1591,Z1591⟩,⟨(R u126 Z2390 126),Z6728,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R (R Z4892 u76 76) u114 114),Z1049,Z1049⟩,⟨(R u44 Z1836 44),Z5728,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2700,Z7026,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z389 1),Z4240,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R Z5255 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2013 71),(R Z5832 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),(R Z7594 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,(R Z4543 u120 120),Z635,Z635⟩,⟨Z1433,(R Z5409 u120 120),Z1433,Z1433⟩,⟨(R u44 Z2243 44),Z6358,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3355⟩,⟨⟨(R u65 Z847 65),(R (R Z4793 u76 76) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1639,(R Z5581 u120 120),Z1639,Z1639⟩,⟨(R u127 Z2433 127),Z6773,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z4836 u76 76),Z917,Z917⟩,⟨Z1723,(R Z5635 u120 120),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6885,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z292,(R Z4016 u76 76),Z292,Z292⟩,⟨(R u54 Z1092 54),(R Z4985 u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1899,Z5759,Z1899,Z1899⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7222,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z464,Z4319,Z464,Z464⟩,⟨(R u121 Z1280 121),(R Z5292 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2069,Z5978,Z2069,Z2069⟩,(R u121 Z3058 121)⟩,⟨⟨Z687,Z4636,Z687,Z687⟩,⟨(R Z1499 u125 125),(R Z5470 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2264 44),Z6502,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R (R Z4856 u76 76) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1759 u114 114),(R Z5674 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2620,Z6906,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z320 71),Z4071,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z5025,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,(R Z5786 u120 120),Z1931,Z1931⟩,⟨Z2863,(R Z7322 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z514,Z4384,Z514,Z514⟩,⟨Z1341,(R Z5337 u120 120),Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z6058,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4711 u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1564,(R Z5497 u114 114),Z1564,Z1564⟩,⟨Z2336,Z6626,Z2336,Z2336⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3799,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1016 84),(R Z4876 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5702 u120 120),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2669,Z6971,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z344 7),Z4208,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5206,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1975 u118 118),(R Z5811 u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2945 57),Z7510,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,Z4443,Z599,Z599⟩,⟨Z1388,(R Z5384 u114 114),Z1388,Z1388⟩,⟨(R Z2185 u108 108),Z6166,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4773 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u127 Z1597 127),(R Z5553 u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2401,Z6751,Z2401,Z2401⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R (R Z4901 u76 76) u120 120),Z1056,Z1056⟩,⟨(R u99 Z1847 99),(R Z5735 u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7056,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4255,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R Z5262 u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5840 u114 114) u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7637,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z647,Z4559,Z647,Z647⟩,⟨Z1447,(R Z5415 u120 120),Z1447,Z1447⟩,⟨(R u44 Z2247 44),Z6394,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3373⟩,⟨⟨(R u65 Z854 65),(R Z4804 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u80 Z1649 80),(R Z5595 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2438,Z6795,Z2438,Z2438⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3612,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z4811 u76 76),Z882,Z882⟩,⟨(R u1 Z1666 1),(R Z5611 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2444 127),Z6823,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨Z1070,Z4935,Z1070,Z1070⟩,⟨Z1856,(R Z5741 u114 114),Z1856,Z1856⟩,⟨Z2758,Z7158,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z428 65),Z4272,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5270,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2032,(R Z5855 u114 114),Z2032,Z2032⟩,⟨(R u57 Z3022 57),Z7726,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,Z4575,Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5440 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2252 44),Z6418,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z4842 u76 76),Z943,Z943⟩,⟨Z1735,(R Z5650 u120 120),Z1735,Z1735⟩,⟨(R u121 Z2550 121),(R Z6891 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z297,(R (R Z4028 u76 76) u114 114),Z297,Z297⟩,⟨Z1108,Z5000,Z1108,Z1108⟩,⟨Z1909,Z5769,Z1909,Z1909⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7243,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z484,Z4343,Z484,Z484⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5300 u114 114) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2079 u120 120),Z5998,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u80 Z693 80),Z4668,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u126 Z1539 126),(R Z5478 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2310,(R Z6534 u28 28),Z2310,Z2310⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R Z4863 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1764 u114 114),(R Z5684 u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u99 Z2647 99),Z6920,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u71 Z326 71),Z4091,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z5036 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1952,Z5794,Z1952,Z1952⟩,⟨(R u127 Z2869 127),Z7342,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z535,Z4396,Z535,Z535⟩,⟨Z1370,(R Z5357 u114 114),Z1370,Z1370⟩,⟨(R u121 Z2125 121),Z6094,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z748 71),(R Z4724 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1582,(R Z5526 u114 114),Z1582,Z1582⟩,⟨(R Z2347 u125 125),Z6710,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3822,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1021 84),(R Z4884 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u44 Z1829 44),(R Z5714 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2678,Z6981,Z2678,Z2678⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4219,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1182,(R Z5232 u120 120),Z1182,Z1182⟩,⟨(R u7 Z1987 7),(R Z5820 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7577,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z621,Z4480,Z621,Z621⟩,⟨Z1393,(R Z5397 u114 114),Z1393,Z1393⟩,⟨(R u44 Z2196 44),Z6214,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3319⟩,⟨⟨Z811,(R Z4780 u76 76),Z811,Z811⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5563 u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u63 63),Z6758,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),(R (R Z4820 u76 76) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),(R Z5619 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u44 Z2459 44),(R Z6840 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z285,(R Z3984 u76 76),Z285,Z285⟩,⟨Z1075,Z4950,Z1075,Z1075⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7178 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4283,Z440,Z440⟩,⟨(R u121 Z1268 121),Z5278,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2054,(R Z5863 u120 120),Z2054,Z2054⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7746 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4599 u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1485,Z5452,Z1485,Z1485⟩,⟨(R u44 Z2256 44),Z6446,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3388⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3694,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z950 84),(R Z4847 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1739,Z5661,Z1739,Z1739⟩,⟨(R u54 Z2567 54),Z6896,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z306 7),Z4055,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1119,Z5012,Z1119,Z1119⟩,⟨Z1920,(R Z5774 u114 114),Z1920,Z1920⟩,⟨Z2837,(R Z7256 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R Z488 u76 76),(R Z4360 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1326,(R Z5307 u120 120),Z1326,Z1326⟩,⟨Z2083,Z6022,Z2083,Z2083⟩,(R Z3123 u108 108)⟩,⟨⟨(R u7 Z719 7),(R Z4680 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1545 126),Z5484,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6562 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1009 84),(R Z4868 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u99 Z1797 99),Z5691,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2656 99),Z6931,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4191,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1149 7),(R Z5048 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1959,Z5800,Z1959,Z1959⟩,⟨Z2888,(R Z7357 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4408,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1376,(R Z5367 u114 114),Z1376,Z1376⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u80 Z788 80),(R Z4744 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u127 Z1588 127),Z5538,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2384 126),Z6719,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3830,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1044,(R (R Z4889 u76 76) u114 114),Z1044,Z1044⟩,⟨(R u44 Z1833 44),(R Z5722 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2690 u20 20),(R Z6996 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4228,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1205 u20 20),Z5248,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5826 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R Z7589 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,Z4515,Z629,Z629⟩,⟨Z1427,(R Z5404 u114 114),Z1427,Z1427⟩,⟨(R u99 Z2233 99),Z6262,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3351⟩,⟨⟨(R u65 Z840 65),(R Z4789 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u80 Z1635 80),(R (R Z5574 u114 114) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u127 Z2430 127),Z6768,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z4829 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),(R Z5626 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2495 80),Z6861,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨Z289,(R Z4004 u76 76),Z289,Z289⟩,⟨Z1082,Z4964,Z1082,Z1082⟩,⟨Z1894,Z5756,Z1894,Z1894⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7203,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z457,Z4308,Z457,Z457⟩,⟨(R u121 Z1276 121),Z5283,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,Z5958,Z2058,Z2058⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7810,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4627 u114 114),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1496 u125 125),Z5464,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2260 44),Z6474,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R (R Z4853 u76 76) u114 114),Z961,Z961⟩,⟨Z1751,(R Z5669 u120 120),Z1751,Z1751⟩,⟨(R u54 Z2579 54),Z6901,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z316 7),Z4063,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u118 118),(R Z5018 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1925,(R Z5780 u120 120),Z1925,Z1925⟩,⟨(R Z2850 u63 63),Z7314,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z492 u76 76),Z4379,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1338,(R Z5321 u114 114),Z1338,Z1338⟩,⟨(R u57 Z2100 57),Z6046,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z725 7),(R Z4688 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,(R Z5494 u114 114),Z1554,Z1554⟩,⟨Z2330,Z6606,Z2330,Z2330⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R Z4872 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 Z1805 99),(R Z5696 u114 114),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2666,Z6958,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z338 7),Z4199,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z5198,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1971 u118 118),(R Z5805 u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2897,Z7501,Z2897,Z2897⟩⟩,⟨⟨(R u44 Z550 44),Z4431,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1384,(R Z5376 u114 114),Z1384,Z1384⟩,⟨Z2171,Z6150,Z2171,Z2171⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u80 Z800 80),(R Z4749 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u127 Z1592 127),(R Z5545 u114 114),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2391 126),Z6730,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R (R Z4895 u76 76) u120 120),Z1051,Z1051⟩,⟨Z1837,(R Z5729 u120 120),Z1837,Z1837⟩,⟨(R u84 Z2701 84),Z7037,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4243 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z5256,Z1210,Z1210⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5835 u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2963 121),(R Z7595 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z641,(R Z4544 u120 120),Z641,Z641⟩,⟨(R u84 Z1435 84),Z5410,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2244 44),(R Z6362 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3357⟩,⟨⟨(R u65 Z849 65),(R (R Z4796 u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1640 80),(R Z5584 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2434,Z6774,Z2434,Z2434⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z4838 u76 76),Z935,Z935⟩,⟨Z1724,(R Z5638 u114 114),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6887,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,(R Z4019 u76 76),Z293,Z293⟩,⟨(R u54 Z1095 54),(R Z4988 u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1900,(R Z5762 u114 114),Z1900,Z1900⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7227,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z472,Z4327,Z472,Z472⟩,⟨Z1282,(R Z5295 u120 120),Z1282,Z1282⟩,⟨Z2071,Z5982,Z2071,Z2071⟩,(R u121 Z3059 121)⟩,⟨⟨(R u80 Z689 80),(R Z4640 u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u126 Z1530 126),Z5471,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2266 44),Z6510,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1000 84),(R Z4857 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1760,Z5676,Z1760,Z1760⟩,⟨Z2635,Z6911,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z321 71),Z4079,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5026 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u54 Z1934 54),(R Z5790 u114 114),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2864,Z7332,Z2864,Z2864⟩⟩,⟨⟨Z515,Z4387,Z515,Z515⟩,⟨Z1358,(R Z5346 u114 114),Z1358,Z1358⟩,⟨(R u121 Z2117 121),(R Z6062 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4712 u120 120),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1577 u63 63),(R Z5500 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2342 u125 125),Z6666,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R u84 Z1017 84),(R (R Z4877 u76 76) u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5703,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2671,(R Z6972 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z361 71),Z4211,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5216 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1976 u118 118),(R Z5814 u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2946 57),Z7511,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z602,(R Z4447 u114 114),Z602,Z602⟩,⟨Z1389,(R Z5387 u120 120),Z1389,Z1389⟩,⟨(R Z2186 u108 108),Z6182,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4774 u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u127 Z1598 127),Z5555,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2402,Z6752,Z2402,Z2402⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,Z4921,Z1058,Z1058⟩,⟨(R u99 Z1848 99),Z5736,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2719,Z7057,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z421 65),Z4259,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z5264,Z1222,Z1222⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5841 u114 114),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7638,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z649,Z4561,Z649,Z649⟩,⟨Z1461,Z5421,Z1461,Z1461⟩,⟨(R u44 Z2248 44),Z6398,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3375⟩,⟨⟨(R u65 Z856 65),(R Z4806 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u80 Z1651 80),Z5596,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u127 Z2439 127),Z6807,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u20 20),(R Z4816 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5613,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u127 Z2446 127),Z6824,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z269,(R Z3975 u76 76),Z269,Z269⟩,⟨Z1072,Z4940,Z1072,Z1072⟩,⟨Z1857,(R Z5744 u120 120),Z1857,Z1857⟩,⟨Z2761,Z7174,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z430 65),Z4275,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5271 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,(R (R Z5857 u114 114) u120 120),Z2038,Z2038⟩,⟨(R u57 Z3032 57),(R Z7739 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4580 u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1474,(R Z5448 u114 114),Z1474,Z1474⟩,⟨(R u44 Z2253 44),Z6426,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),(R (R Z4843 u76 76) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1736,Z5656,Z1736,Z1736⟩,⟨(R u121 Z2551 121),Z6892,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4036 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1110,Z5002,Z1110,Z1110⟩,⟨Z1911,Z5770,Z1911,Z1911⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7247,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z485,(R Z4347 u114 114),Z485,Z485⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5301 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),Z6006,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3119⟩,⟨⟨Z703,(R Z4675 u114 114),Z703,Z703⟩,⟨(R u126 Z1541 126),Z5479,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6538 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1005 84),(R Z4864 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u99 Z1793 99),(R Z5687 u114 114),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2649 99),Z6921,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u71 Z330 71),Z4095,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5042 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1954,(R Z5796 u114 114),Z1954,Z1954⟩,⟨(R Z2874 u120 120),Z7347,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z538,(R Z4399 u114 114),Z538,Z538⟩,⟨Z1372,(R Z5360 u120 120),Z1372,Z1372⟩,⟨(R u121 Z2126 121),Z6102,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z749 71),(R Z4734 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1583 127),(R Z5529 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2377 126),Z6713,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3503⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3823,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1022 84),(R Z4885 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1830,Z5715,Z1830,Z1830⟩,⟨Z2680,Z6983,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z366 71),Z4220,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5233,Z1197,Z1197⟩,⟨(R u7 Z1992 7),(R Z5823 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z7578 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z624,Z4488,Z624,Z624⟩,⟨Z1421,(R Z5400 u120 120),Z1421,Z1421⟩,⟨(R u99 Z2226 99),Z6226,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3326⟩,⟨⟨(R u1 Z814 1),(R (R Z4781 u76 76) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5566 u114 114),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2427 u63 63),Z6765,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3618,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),(R (R Z4823 u76 76) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5621,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u80 Z2484 80),(R Z6843 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨Z286,(R Z3988 u76 76),Z286,Z286⟩,⟨Z1076,Z4952,Z1076,Z1076⟩,⟨Z1879,(R Z5750 u120 120),Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),Z7182,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z452,(R Z4291 u114 114),Z452,Z452⟩,⟨(R u121 Z1270 121),(R Z5279 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,(R Z5866 u120 120),Z2055,Z2055⟩,⟨(R u121 Z3046 121),(R Z7754 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4612 u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1487,(R Z5458 u114 114),Z1487,Z1487⟩,⟨(R u44 Z2257 44),Z6450,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨(R u84 Z952 84),(R Z4849 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1740,Z5663,Z1740,Z1740⟩,⟨(R u54 Z2572 54),Z6898,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z308 7),Z4056,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1124 u118 118),Z5014,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1921,(R Z5775 u114 114),Z1921,Z1921⟩,⟨(R Z2847 u63 63),Z7308,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z489 u76 76),Z4364,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1328,Z5308,Z1328,Z1328⟩,⟨(R u57 Z2086 57),Z6026,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z720 7),(R (R Z4683 u114 114) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1546 126),(R Z5485 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2321 u61 61),(R Z6566 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R Z4869 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 Z1799 99),(R Z5693 u114 114),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2658 99),Z6947,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z334,Z4192,Z334,Z334⟩,⟨(R u71 Z1158 71),Z5049,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1961,(R Z5802 u114 114),Z1961,Z1961⟩,⟨(R u54 Z2890 54),(R Z7360 u28 28),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4411 u120 120),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1377,(R Z5370 u120 120),Z1377,Z1377⟩,⟨(R u44 Z2140 44),(R Z6130 u28 28),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u80 Z794 80),(R (R Z4745 u76 76) u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u127 Z1589 127),(R Z5539 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2386 126),Z6720,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩⟩,⟨⟨⟨Z194,Z3833,Z194,Z194⟩,⟨Z1046,(R (R Z4890 u76 76) u114 114),Z1046,Z1046⟩,⟨Z1834,(R Z5726 u114 114),Z1834,Z1834⟩,⟨(R Z2691 u20 20),(R Z6999 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4231 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u20 20),Z5251,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5828,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2957 121),(R Z7591 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,Z4523,Z631,Z631⟩,⟨(R u84 Z1429 84),(R (R Z5405 u114 114) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u99 Z2235 99),Z6286,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3352⟩,⟨⟨(R u65 Z843 65),(R Z4790 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,(R Z5575 u114 114),Z1637,Z1637⟩,⟨Z2431,(R Z6769 u28 28),Z2431,Z2431⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,(R Z4831 u76 76),Z907,Z907⟩,⟨(R u65 Z1704 65),(R Z5629 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2500 80),Z6876,(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨Z290,(R Z4007 u76 76),Z290,Z290⟩,⟨Z1088,(R Z4973 u114 114),Z1088,Z1088⟩,⟨Z1895,Z5757,Z1895,Z1895⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7209,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z459,Z4315,Z459,Z459⟩,⟨(R u121 Z1277 121),(R Z5286 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,Z5962,Z2061,Z2061⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z683,(R Z4628 u114 114),Z683,Z683⟩,⟨(R Z1497 u125 125),(R Z5467 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2261 44),Z6486,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3727,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u67 67),(R Z4854 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1753,Z5670,Z1753,Z1753⟩,⟨(R Z2584 u58 58),Z6904,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z4067,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u118 118),Z5019,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u54 Z1927 54),Z5781,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2851 u63 63),Z7320,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z499,Z4380,Z499,Z499⟩,⟨Z1339,(R Z5324 u120 120),Z1339,Z1339⟩,⟨(R u57 Z2102 57),Z6050,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4699 u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1556,(R Z5495 u114 114),Z1556,Z1556⟩,⟨Z2332,Z6610,Z2332,Z2332⟩,Z3455⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1014 84),(R (R Z4873 u76 76) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u99 Z1808 99),(R Z5699 u120 120),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2667,Z6959,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z340 7),Z4200,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5202 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1973 u118 118),(R Z5808 u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2940 57),Z7503,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u44 Z555 44),Z4435,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1385,(R Z5379 u120 120),Z1385,Z1385⟩,⟨Z2180,Z6158,Z2180,Z2180⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u80 Z804 80),(R Z4768 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u127 Z1594 127),(R Z5548 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2393 126),(R Z6738 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,(R Z4896 u76 76),Z1053,Z1053⟩,⟨(R u44 Z1838 44),(R Z5732 u114 114),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u84 Z2702 84),(R Z7043 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4244 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),Z5258,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2018 71),(R Z5838 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7596 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z644,Z4555,Z644,Z644⟩,⟨(R u84 Z1438 84),(R Z5412 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2245 44),Z6370,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3359⟩,⟨⟨(R u65 Z851 65),(R Z4797 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u80 Z1642 80),Z5588,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u127 Z2435 127),Z6778,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z4839 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1726,(R (R Z5640 u114 114) u120 120),Z1726,Z1726⟩,⟨(R u121 Z2544 121),Z6888,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z294,(R Z4023 u76 76),Z294,Z294⟩,⟨Z1103,Z4992,Z1103,Z1103⟩,⟨Z1902,(R Z5765 u120 120),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7233,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z473,Z4331,Z473,Z473⟩,⟨Z1288,Z5296,Z1288,Z1288⟩,⟨Z2074,Z5986,Z2074,Z2074⟩,(R u121 Z3060 121)⟩,⟨⟨(R u80 Z690 80),Z4644,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u126 Z1533 126),(R Z5475 u114 114),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2267 44),Z6514,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),(R Z4859 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1761 u114 114),(R Z5677 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u99 Z2642 99),Z6912,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u71 Z322 71),Z4083,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5027,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,Z5791,Z1937,Z1937⟩,⟨(R u127 Z2865 127),Z7334,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z517,Z4388,Z517,Z517⟩,⟨(R Z1363 u28 28),(R Z5349 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),Z6066,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u71 Z742 71),Z4716,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1579 u63 63),(R Z5503 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2344 u125 125),Z6682,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3491⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3806,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1018 84),(R (R Z4880 u76 76) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5705 u120 120),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2672,Z6973,Z2672,Z2672⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4212,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1174 71),(R Z5219 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,(R Z5817 u114 114),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z7513,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,Z4455,Z609,Z609⟩,⟨Z1390,Z5388,Z1390,Z1390⟩,⟨Z2187,Z6190,Z2187,Z2187⟩,(R u126 Z3303 126)⟩,⟨⟨(R u80 Z808 80),(R Z4775 u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1600,(R Z5556 u120 120),Z1600,Z1600⟩,⟨Z2412,Z6753,Z2412,Z2412⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z4927,Z1060,Z1060⟩,⟨(R u99 Z1850 99),(R Z5738 u114 114),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2735,Z7062,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z422 65),Z4260,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),(R Z5265 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2023 71),(R Z5844 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z7641,Z3018,Z3018⟩⟩,⟨⟨Z650,Z4564,Z650,Z650⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5425 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2249 44),Z6402,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3376⟩,⟨⟨Z859,(R (R Z4807 u76 76) u114 114),Z859,Z859⟩,⟨(R u80 Z1652 80),(R Z5602 u114 114),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2440,(R Z6808 u28 28),Z2440,Z2440⟩,Z3609⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36356 ok36356)
