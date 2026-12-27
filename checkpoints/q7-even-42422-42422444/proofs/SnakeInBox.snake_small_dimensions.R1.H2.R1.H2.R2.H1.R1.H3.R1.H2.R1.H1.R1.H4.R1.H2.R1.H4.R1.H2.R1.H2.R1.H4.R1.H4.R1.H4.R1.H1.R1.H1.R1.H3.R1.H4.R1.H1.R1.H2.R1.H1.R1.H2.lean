import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s37418 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 6493974572352735019030) (lf 90117)) (node (lf 11476983971) (lf 1035937874518523976) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 8633895976193365557292) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 9150639012831959007304) (lf 6913024035) (lf 6913024035))) (node (node (lf 221195) (lf 3539315) (lf 107762877497376) (lf 221195)) (node (lf 129204361732267) (lf 126454307012632) (lf 129204361732267) (lf 129204361732267)) (node (lf 110514274869385) (lf 981890283963154484) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974509) (lf 1103472078054785036) (lf 1974509) (lf 1974509))) (node (node (lf 5570256915) (lf 100066028249142) (lf 936857586492899398) (lf 5570256915)) (node (lf 106114751783085) (lf 119861129429016) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843434569) (lf 1008923976489680950) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147479) (lf 7969660047360073564168) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638235) (lf 119858982346806) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076626847213796245654) (lf 125354795368506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1053968763756265530) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7969732107153134878732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335431) (lf 3260747) (lf 7969786155846221561878) (lf 1335431)) (node (lf 15369281699) (lf 1117010363385823243) (lf 15369281699) (lf 15369281699)) (node (lf 55530236715013) (lf 8855301941074556616748) (lf 55530236715013) (lf 55530236715013)) (node (lf 1603336999258325028) (lf 9150621006130030886998) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11610988677) (lf 100064618266635) (lf 108862657576996) (lf 11610988677)) (node (lf 1351106279510409228) (lf 819754091852234776) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12175328513094792527882) (lf 8412679166894570913844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192090799) (lf 1103490770423824406) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3556941829) (lf 136349911810059) (lf 7674737355146901635140) (lf 3556941829)) (node (lf 3691421747) (lf 131956428636184) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 1117015865104990262) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307161176) (lf 7969714090555602108424) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228128799) (lf 1116992772475125814) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629418) (lf 1026930676673052744) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123159866687688) (lf 8634040102376557953088) (lf 123159866687688) (lf 123159866687688)) (node (lf 3293467) (lf 7969876222341210996748) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 7674737329858134196246) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 126458870415371) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 1035947772606201900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 1117021365079048298) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433759) (lf 100064618266648) (lf 8191291208715307974694) (lf 1433759)) (node (lf 8707709976289488437388) (lf 123157516566552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906463885) (lf 8855464075059188760628) (lf 15906463885) (lf 15906463885)) (node (lf 202317723713584) (lf 16443031590) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84023517546408279781031942) (lf 819754097288069172) (lf 8191291226307494019142) (lf 84023517546408279781031942)) (node (lf 1387137825643986964) (lf 123156846313516) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 729171) (lf 1035933474257109050) (lf 729171) (lf 729171)) (node (lf 16510730462) (lf 972878683709308936) (lf 16510730462) (lf 16510730462))) (node (node (lf 14966579351) (lf 131950724382778) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148511) (lf 131956026343536) (lf 34638576148511) (lf 34638576148511)) (node (lf 192420910907422) (lf 8855464081656258527296) (lf 192420910907422) (lf 192420910907422)) (node (lf 3244331) (lf 7969714097152671875092) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3391851) (lf 12349292570) (lf 73735)) (node (lf 12416589989) (lf 1080992562489983082) (lf 12416589989) (lf 12416589989)) (node (lf 8486466157489704943750) (lf 981884786404933684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098538) (lf 9150666050922397696102) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715085) (lf 125353654517784) (lf 104465416306736) (lf 10805715085)) (node (lf 12819226795) (lf 900825483422728216) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 7379562420672666271798) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 16443293766) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233353) (lf 1053941275965161479) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437260579116744491030) (lf 1116991674104348724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038939215151126) (lf 1080981565829988410) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 8781623031379431981064) (lf 3482023) (lf 3482023))) (node (node (lf 1008894837821505680) (lf 1053947874981527616) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691421881) (lf 6715425585324827770924) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967038111) (lf 1035947774485250120) (lf 14967038111) (lf 14967038111)) (node (lf 3473717) (lf 972878684514615316) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548871) (lf 3473729) (lf 87970996813846) (lf 548871)) (node (lf 1351717) (lf 1117002667811340360) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 963864884029112364) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1035947775424774230) (lf 15369789635) (lf 15369789635))) (node (node (lf 1269899) (lf 3424633) (lf 108862389141536) (lf 1269899)) (node (lf 8633859947400709554314) (lf 810742494416699416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 8633941016587685855284) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941677) (lf 16442818572) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 109961632866376) (lf 13557497930) (lf 14161191059)) (node (lf 132504104607919) (lf 1053959967663112216) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027448521) (lf 8855401025763917086774) (lf 14027448521) (lf 14027448521)) (node (lf 7986667575) (lf 6124994647185017716744) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223348365) (lf 123157517262902) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416639157) (lf 136349911810106) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882121) (lf 1117021358502264890) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 7969759128750899150860) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3342673) (lf 891813891356016662) (lf 1597579)) (node (lf 15369347237) (lf 125358956437604) (lf 15369347237) (lf 15369347237)) (node (lf 15369543875) (lf 8412616112101741101100) (lf 15369543875) (lf 15369543875)) (node (lf 1099008066820260004) (lf 126458871365734) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81605370723245044590002182) (lf 126452897726475) (lf 7969786164642314584102) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 963869282075574296) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 123159933517876) (lf 14698504387) (lf 14698504387)) (node (lf 16175194287) (lf 1103473178908606496) (lf 16175194287) (lf 16175194287))) (node (node (lf 810733704834072708) (lf 819749699241558060) (lf 7969903274725300846660) (lf 810733704834072708)) (node (lf 3691405331) (lf 1053968763756265496) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 9150611981338590085174) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 7305658325498614562824) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375596059) (lf 109960491499578) (lf 6375596059) (lf 6375596059)) (node (lf 12953559221) (lf 1117002669220626504) (lf 12953559221) (lf 12953559221)) (node (lf 136354476007624) (lf 1026940574693621824) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277089) (lf 6272568606372032331796) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 114359276273686) (lf 9463472261)) (node (lf 12282290339) (lf 136354475335800) (lf 12282290339) (lf 12282290339)) (node (lf 118210990497987) (lf 1026943871886327852) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805726941351) (lf 1080989269927788644) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187857) (lf 105562176487448) (lf 855785095679164458) (lf 1187857)) (node (lf 4228259887) (lf 1080963973643681816) (lf 4228259887) (lf 4228259887)) (node (lf 15906414733) (lf 8855491096656953032756) (lf 15906414733) (lf 15906414733)) (node (lf 132507057660081) (lf 1103490772168654896) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963857191810515078) (lf 900818890580885556) (lf 122059079008326) (lf 963857191810515078)) (node (lf 103916265447573) (lf 1116987276057837612) (lf 103916265447573) (lf 103916265447573)) (node (lf 729157) (lf 119860189790266) (lf 729157) (lf 729157)) (node (lf 135255903944894) (lf 7305793433487435923464) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 35736342749209) (lf 900825487650652224) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575607) (lf 128657894113386) (lf 12953575607) (lf 12953575607)) (node (lf 15101321435) (lf 9150620994035402981440) (lf 15101321435) (lf 15101321435)) (node (lf 3391789) (lf 7305658332095684329492) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122439) (lf 3285391) (lf 7674593220167616217120) (lf 1122439)) (node (lf 828759099600830600) (lf 1117021359777448042) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 40136939708425) (lf 8633895980591412068404) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 1103469878763061256) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456905) (lf 128649974185995) (lf 7969885249331675054128) (lf 11879456905)) (node (lf 16040583343) (lf 1026926274868150296) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 8412580088802280210486) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 16443441240) (lf 2023651) (lf 2023651))) (node (node (lf 10330573015638421438472) (lf 1080962874132037639) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11437512784544503480342) (lf 963870386285101110) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610110881991) (lf 128657491050554) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 5682272791614206427148) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 963880277192015879) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 981883686356418604) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 1026943873765376072) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408183) (lf 7969885233938512265236) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 7305658333195195957270) (lf 548899)) (node (lf 55528894341157) (lf 123159664713814) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1080958476085575724) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 1053965472469172310) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887652990688889487364) (lf 3539321) (lf 7969759141945038684196) (lf 9887652990688889487364)) (node (lf 1417261) (lf 900814488306286616) (lf 1417261) (lf 1417261)) (node (lf 972891882211819716) (lf 981894682009731124) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856897103) (lf 1103486372243030036) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013756563) (lf 14631010315) (lf 999917876880851032) (lf 12013756563)) (node (lf 106114751766673) (lf 125358956118040) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178595529) (lf 1035947773277290550) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130743) (lf 7010438362724686807048) (lf 16712130743) (lf 16712130743))) (node (node (lf 720662262378037388) (lf 1035927978913873974) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711622839) (lf 123158188490816) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 8412616123096857378880) (lf 5973286937) (lf 5973286937)) (node (lf 3293463) (lf 7969786150348663422988) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 12349259798) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 128657491288170) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543813) (lf 1008923975818592300) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 1035953273251348580) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 10470121496) (lf 12349390886) (lf 1433745)) (node (lf 97318390243469) (lf 1035926877187244056) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 1080983769416859700) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 16442982432) (lf 16040943823) (lf 16040943823))) (node (node (lf 98966516703364) (lf 963864887317676076) (lf 114362363281476) (lf 98966516703364)) (node (lf 12148170915) (lf 1117024657037197336) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 8855491097756464660534) (lf 5839151171) (lf 5839151171)) (node (lf 2007277) (lf 91268592222216) (lf 2007277) (lf 2007277))) (node (node (lf 10805829787) (lf 14630871098) (lf 10805829787) (lf 10805829787)) (node (lf 12685058205) (lf 1035945572509204566) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 1117012567241195584) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 7969669061156398088212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 6051252716781923729434) (lf 10000375941)) (node (lf 15503646887) (lf 1080989262411497483) (lf 15503646887) (lf 15503646887)) (node (lf 127008023060679) (lf 1117015864433901612) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846502) (lf 1080992568462671978) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5435957261) (lf 117656804573208) (lf 108863060230186) (lf 5435957261)) (node (lf 4228243495) (lf 117653516009496) (lf 4228243495) (lf 4228243495)) (node (lf 129755929673868) (lf 900819985864540214) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507124760752) (lf 134704671424600) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 18143619768341) (lf 119858847449095) (lf 130855843250256) (lf 18143619768341)) (node (lf 9002857885867424759956) (lf 900818891990171700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531272257321074708) (lf 1053952271081603130) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3219847) (lf 107761266884616) (lf 3219847) (lf 3219847))) (node (node (lf 106113677910173) (lf 119859652853767) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819292319) (lf 1053967667600113764) (lf 12819292319) (lf 12819292319)) (node (lf 15101321423) (lf 1008923977697640520) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 828755799856988180) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 972878685319921696) (lf 9739988966106397196292)) (node (lf 101166882275464) (lf 100066027552792) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933703852101) (lf 900818886352912436) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458493610) (lf 134702523547656) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027202705) (lf 136348502523928) (lf 891817192172601406) (lf 14027202705)) (node (lf 35737416605713) (lf 1116998268757737496) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730831) (lf 7896107283534492270646) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 5460866824533992112136) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 1116991672695062580) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 1035927980323160118) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 126458870415418) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 82472767504396) (lf 3326217) (lf 3326217))) (node (node (lf 3422871587) (lf 119860189790215) (lf 3422871587) (lf 3422871587)) (node (lf 106115557105825) (lf 819749694074175532) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709958062240) (lf 1117015866312949832) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359035) (lf 118757188632596) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 828755799991205910) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1053959969609433174) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8338874188302428700867) (lf 981890283426283564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 8634103164865969160278) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 3383707) (lf 96768029491236) (lf 95118293082253)) (node (lf 26941055082509) (lf 1026915279751708696) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211819656) (lf 8855337974269622157364) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503516619794991923246) (lf 1103473178237517846) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 29138736029715) (lf 126454307283046) (lf 107764890763326) (lf 29138736029715)) (node (lf 16174686353) (lf 136354072559640) (lf 16174686353) (lf 16174686353)) (node (lf 16175079633) (lf 1026943872557416502) (lf 16175079633) (lf 16175079633)) (node (lf 16577781975) (lf 84671522357256) (lf 16577781975) (lf 16577781975))) (node (node (lf 846764701413179532) (lf 1080963975187660854) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 16711688377) (lf 1116998271174115392) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930391) (lf 981902379396546624) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522841) (lf 972878683977744396) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 7674728322658879438870) (lf 2483101701)) (node (lf 1368103) (lf 136354072682616) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 8855401020266358947884) (lf 56630687899719) (lf 56630687899719)) (node (lf 65427854647335) (lf 1053968771272491110) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695883) (lf 98959536357383) (lf 7674737338654227218470) (lf 1695883)) (node (lf 8707709976289488486564) (lf 864791188308672536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906513099) (lf 1053965470187470900) (lf 15906513099) (lf 15906513099)) (node (lf 8855513644349823500462) (lf 1103489671851704356) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47830836387863) (lf 1080958477897957420) (lf 130855037943876) (lf 47830836387863)) (node (lf 819754100241744018) (lf 864785696924631084) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430134419) (lf 963875879145439290) (lf 14430134419) (lf 14430134419)) (node (lf 16577847519) (lf 96766150443016) (lf 16577847519) (lf 16577847519))) (node (node (lf 10671579287) (lf 125351036928011) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 15034171548) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410617757850) (lf 1080987068757049408) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309863) (lf 6125039689778361270292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 6494019610548032061466) (lf 13221666949)) (node (lf 12416508069) (lf 1053968763756265483) (lf 12416508069) (lf 12416508069)) (node (lf 7896134315035445444742) (lf 9150611975841031946284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 8855491123045232099428) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 15032582155) (lf 936849889374634032) (lf 3288604689)) (node (lf 11879702695) (lf 126450682773528) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 1026920777309962294) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 1103500669115629636) (lf 811091) (lf 811091))) (node (node (lf 48930482233367) (lf 123157383012404) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 1026919681556774964) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 123159664312378) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 111059801817096) (lf 3293443) (lf 3293443))) (node (node (lf 123705863938193) (lf 123158187737099) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926223028272) (lf 1117019161895043174) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245099679) (lf 8855401035659521736776) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195187) (lf 7969786154746709934100) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13490069641) (lf 3359091) (lf 7305793446681575456800) (lf 13490069641)) (node (lf 58827831894059) (lf 117658213859352) (lf 58827831894059) (lf 58827831894059)) (node (lf 12101460473106039095364) (lf 1053941275965210676) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726117) (lf 1103492968507588616) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812111379) (lf 98966516588596) (lf 891820490707484740) (lf 1812111379)) (node (lf 11216124835161333678124) (lf 1026930672914726936) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14966972615) (lf 8486403093894271664182) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 6493920521460625080328) (lf 2007269) (lf 2007269))) (node (node (lf 981871590655615114) (lf 864791193073483830) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015642742935) (lf 109961632350266) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1035953265466703930) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260685) (lf 7305604284502109274124) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 123158724673547) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305052832) (lf 981884785868062764) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6913040483) (lf 8634112164368642523208) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 6272586621870053474326) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 828750302432985110) (lf 155653)) (node (lf 12013887651) (lf 1053952273028038728) (lf 12013887651) (lf 12013887651)) (node (lf 5570601027) (lf 8855256905078282829868) (lf 5570601027) (lf 5570601027)) (node (lf 7181459523) (lf 9150666034429723279432) (lf 7181459523) (lf 7181459523))) (node (node (lf 352267) (lf 3252619) (lf 7674737335355692335136) (lf 352267)) (node (lf 129204227498147) (lf 128653330300952) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311039013063) (lf 1008911881727377460) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175177901) (lf 1103475376589717516) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 10469457931) (lf 972886383511928902) (lf 10134659219)) (node (lf 132503030849709) (lf 123159664312344) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513254010252492816) (lf 8412679167994082541622) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 8191020976244990836744) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 119858981683211) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651826838) (lf 126454307012666) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 1080990361923141690) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 90169349013516) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3342667) (lf 96767089967126) (lf 1597575)) (node (lf 125905692565667) (lf 15034171527) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778560517) (lf 7896107278036934131756) (lf 6778560517) (lf 6778560517)) (node (lf 195719848296484) (lf 8855491115348650704982) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 11611119757) (lf 105562176487435) (lf 118758262374436) (lf 11611119757)) (node (lf 97318390292645) (lf 98959939239960) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 8634040095779488186420) (lf 13893198019) (lf 13893198019)) (node (lf 16175194343) (lf 1103492969447112726) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836929063844724740) (lf 136349911965816) (lf 7969885260326791331908) (lf 10182836929063844724740)) (node (lf 3959857203) (lf 136354475212824) (lf 3959857203) (lf 3959857203)) (node (lf 132505178546321) (lf 8486529194683838267446) (lf 132505178546321) (lf 132505178546321)) (node (lf 25233924214) (lf 87970057289736) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375612447) (lf 105562176487482) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629402) (lf 1035937875927810120) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354476007638) (lf 8855401031261475225664) (lf 136354476007638) (lf 136354476007638)) (node (lf 3178785) (lf 7969885229540465754124) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3244383) (lf 7969885235038023893014) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 128657893703691) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768226848774) (lf 1053962171115716652) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 1117024663613931632) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695903) (lf 100064886702104) (lf 118758396592166) (lf 1695903)) (node (lf 1433647) (lf 1026920777309929496) (lf 1433647) (lf 1433647)) (node (lf 15906513093) (lf 8634112153373526245428) (lf 15906513093) (lf 15906513093)) (node (lf 1657386792661942320) (lf 1103478677137915946) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118209782145171) (lf 819754091852234763) (lf 114362497499206) (lf 118209782145171)) (node (lf 169328347742228) (lf 1026915283510263852) (lf 169328347742228) (lf 169328347742228)) (node (lf 5973368853) (lf 1053947873035026490) (lf 5973368853) (lf 5973368853)) (node (lf 16510730430) (lf 999900281473581064) (lf 16510730430) (lf 16510730430))) (node (node (lf 14966841503) (lf 136348502523962) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893667069982) (lf 136354072854648) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 192420910841886) (lf 9150611986836148224064) (lf 192420910841886) (lf 192420910841886)) (node (lf 3260715) (lf 87970862596116) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3441003) (lf 118757591285786) (lf 188423)) (node (lf 11879620745) (lf 1080992560946429963) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 1008906384169156660) (lf 1646665) (lf 1646665)) (node (lf 1630363545428901930) (lf 1103458883646619656) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456909) (lf 126452897726488) (lf 7674728336952530599984) (lf 11879456909)) (node (lf 16040452267) (lf 963875879145439256) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 7896071254737473241142) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 16443326538) (lf 2007267) (lf 2007267))) (node (node (lf 10330573015638421454868) (lf 1053941277911760948) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437512784544503578662) (lf 100066027585590) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511405016791359471638) (lf 15034171450) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 122054918258696) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079196) (lf 1080969472745799744) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 7084360466799689891884) (lf 106115691421873) (lf 106115691421873)) (node (lf 8265145767599913156766) (lf 1053962172994764872) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3506485) (lf 999900282278887444) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286731) (lf 3522881) (lf 7305649325995941199894) (lf 286731)) (node (lf 55528357404707) (lf 1117002668079775816) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161584323) (lf 119858310627372) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1053962173934288982) (lf 15369789603) (lf 15369789603))) (node (node (lf 1400971) (lf 3449251) (lf 118757993938976) (lf 1400971)) (node (lf 1053937981860438154) (lf 819749693805658136) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455598217) (lf 8855301945472603127860) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 1103464382010146836) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 109961632899144) (lf 972891881070067792) (lf 10403111059)) (node (lf 12953460909) (lf 1080981565829988376) (lf 12953460909) (lf 12953460909)) (node (lf 15101206735) (lf 9150548930943806783542) (lf 15101206735) (lf 15101206735)) (node (lf 2040055) (lf 6272568599774962565128) (lf 2040055) (lf 2040055))) (node (node (lf 103914654638229) (lf 1026920777309929479) (lf 103914654638229) (lf 103914654638229)) (node (lf 136901614297269) (lf 900825489059938368) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106505241) (lf 7896107289032050409536) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195157) (lf 93467883945996) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3375445) (lf 936849887629803542) (lf 1335443)) (node (lf 12148056197) (lf 126458468032614) (lf 12148056197) (lf 12148056197)) (node (lf 15369576645) (lf 8855337969871575646252) (lf 15369576645) (lf 15369576645)) (node (lf 1099004218327990436) (lf 128657894621290) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187979) (lf 136348502523915) (lf 891813892429758502) (lf 1187979)) (node (lf 95119232770189) (lf 119858847449112) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246211) (lf 1026940573888315444) (lf 15772246211) (lf 15772246211)) (node (lf 16040943847) (lf 134702523744288) (lf 16040943847) (lf 16040943847))) (node (node (lf 85771907383428) (lf 819749699509993516) (lf 111063828348996) (lf 85771907383428)) (node (lf 3959840787) (lf 1080990361923141656) (lf 3959840787) (lf 3959840787)) (node (lf 712787) (lf 8634112154473037873206) (lf 712787) (lf 712787)) (node (lf 136905708437720) (lf 7674593206973476683784) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 4228112407) (lf 117656804573242) (lf 4228112407) (lf 4228112407)) (node (lf 12953559213) (lf 119861130002518) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 1035947773948379200) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 6493929535256949604372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 118757322850326) (lf 10000343173)) (node (lf 15503515811) (lf 136354475368568) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520195) (lf 1035951071141085228) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 1117018066946818148) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 105557411430411) (lf 972878685991010346) (lf 1140957193)) (node (lf 7449485359) (lf 1116992771199516696) (lf 7449485359) (lf 7449485359)) (node (lf 129756332376260) (lf 9150639001836842729524) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507124990160) (lf 1103496269726875696) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 963870385950048390) (lf 900818886352863243) (lf 130855172161606) (lf 963870385950048390)) (node (lf 101716973625493) (lf 819754098697355316) (lf 101716973625493) (lf 101716973625493)) (node (lf 729109) (lf 123158724673594) (lf 729109) (lf 729109)) (node (lf 3162371) (lf 7674728314962298044424) (lf 3162371) (lf 3162371))) (node (node (lf 35736342700049) (lf 963875882433953856) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575599) (lf 131956428996720) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195679) (lf 8855491103254022799424) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 8191102047635353419796) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3342703) (lf 8191102054232423186464) (lf 1237127)) (node (lf 101166882275492) (lf 1117024658043895920) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933703852103) (lf 8855256909476329340980) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 1103472077786349576) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940553) (lf 128652189450264) (lf 108863462883376) (lf 14026940553)) (node (lf 1450033) (lf 1035933474257109016) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 8486367065097252634678) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 1103512765085892696) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 1080962875676033076) (lf 1269787) (lf 1269787)) (node (lf 105015777091763) (lf 119858982518838) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110881943) (lf 131956025983034) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 6051207673089068548108) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 963880280480464968) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 1008905284120641580) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709622460577) (lf 1035951073020133448) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424567) (lf 108861583835156) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7674593214670058078230) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 1026938371845161046) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235342531) (lf 1116987273641410604) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 1080987070233444438) (lf 15772442819) (lf 15772442819))) (node (node (lf 1206973497100812292) (lf 3187075) (lf 93469494558756) (lf 1206973497100812292)) (node (lf 26941055131685) (lf 963864884028997656) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 1008916279773954100) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856897071) (lf 1103489670777962516) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161240211) (lf 14631010443) (lf 14497022040) (lf 14161240211)) (node (lf 132503030833297) (lf 126458467762200) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101206729) (lf 1053962171786805302) (lf 15101206729) (lf 15101206729)) (node (lf 2023655) (lf 7305586267904576503816) (lf 2023655) (lf 2023655))) (node (node (lf 846764701413228692) (lf 1053942377423388726) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953526453) (lf 1026926278626541632) (lf 12953526453) (lf 12953526453)) (node (lf 8120901657) (lf 8486403099391829803072) (lf 8120901657) (lf 8120901657)) (node (lf 3326231) (lf 96766418878476) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3539285) (lf 7969849206241004863510) (lf 1089541)) (node (lf 125905692565637) (lf 128657491320938) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026930679425286276) (lf 8412679162496524402732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808365607) (lf 1053967671760863332) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695889) (lf 94567060045848) (lf 7674728331454972461094) (lf 1695889)) (node (lf 130304007577741) (lf 1053941275965161496) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314768067) (lf 1117012566435889204) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943791) (lf 1103473179177041956) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238247673875) (lf 119858311290924) (lf 8191327254005001420868) (lf 30238247673875)) (node (lf 12148170899) (lf 810742501396086828) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 9150639002936354357302) (lf 5839151123) (lf 5839151123)) (node (lf 2007229) (lf 7305676339897124077576) (lf 2007229) (lf 2007229))) (node (node (lf 10805829783) (lf 15033491514) (lf 10805829783) (lf 10805829783)) (node (lf 12684992669) (lf 1053959971018719318) (lf 12684992669) (lf 12684992669)) (node (lf 122060489244874) (lf 1026943873228505152) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211559) (lf 82473304375316) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 6272613645666841002010) (lf 11074117765)) (node (lf 127005875298467) (lf 1117018060974129252) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393151171) (lf 8486529189186280128556) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071983720075411622) (lf 1117021365481701482) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731785) (lf 14630838296) (lf 7969903260431649685546) (lf 2214731785)) (node (lf 7449468967) (lf 14630207512) (lf 7449468967) (lf 7449468967)) (node (lf 129756332327052) (lf 963870381587251254) (lf 129756332327052) (lf 129756332327052)) (node (lf 132506990543024) (lf 2007224) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 13745439023113) (lf 119858848129076) (lf 122060286967896) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 963869286773473332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1080973869248479290) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 7674737322161552801800) (lf 3227907) (lf 3227907))) (node (node (lf 123705863954589) (lf 119859653435456) (lf 123705863954589) (lf 123705863954589)) (node (lf 864796144030826654) (lf 1080989265364385892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321375) (lf 8412679177889687191624) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 7969759133148945661972) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 999900283084193824) (lf 79791760533807327459983364)) (node (lf 101166882259080) (lf 10469457944) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120437257) (lf 963869282075623476) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062978719843958954) (lf 1103486371437723656) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7674638256168252833928) (lf 136347495104523) (lf 972881985465417790) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 963880277192015896) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893198023) (lf 981894682143948854) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 76974940848136) (lf 1728691) (lf 1728691))) (node (node (lf 120407060603027) (lf 1116991671687872523) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 1053942378832674870) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 128657893703738) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 6051225687487578062860) (lf 3178765) (lf 3178765))) (node (node (lf 6644097059) (lf 119860190306376) (lf 6644097059) (lf 6644097059)) (node (lf 106115288670369) (lf 7084369473998944649260) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709957996704) (lf 8634103157169387765832) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391803) (lf 122055723565076) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 7305676347593705472022) (lf 1335429)) (node (lf 10773348927598900822020) (lf 1080981567373705302) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 1008911881190506540) (lf 1613893) (lf 1613893)) (node (lf 195719848542276) (lf 8855464093750886432854) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 10537279629) (lf 9059893259) (lf 7305793448880598712356) (lf 10537279629)) (node (lf 1351106279510458404) (lf 1035922479140667416) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 972891882211803272) (lf 9150485879449511854132) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507192090855) (lf 134702523662358) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1677893651) (lf 126454307012619) (lf 108864402407486) (lf 1677893651)) (node (lf 132504104607889) (lf 125359358771224) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101206673) (lf 1035951071812173878) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 6125039683181291503624) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 1080963975456096310) (lf 1302559) (lf 1302559)) (node (lf 1116998273120780468) (lf 963880281889751112) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136903762043081) (lf 1008923977160769600) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195163) (lf 999900281742016524) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 7969876227838769135638) (lf 4630585349)) (node (lf 56628540137507) (lf 136354072559627) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687883331) (lf 9150548925446248644652) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400242012121219142) (lf 1080990369036763238) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302663) (lf 98965106622488) (lf 7969885243834116915238) (lf 1302663)) (node (lf 8707655931444491223180) (lf 900819985864507416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415693) (lf 1080987067951743028) (lf 14027415693) (lf 14027415693)) (node (lf 1974385) (lf 1103490771363348516) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 1116987274648551468) (lf 7969903275824812474438) (lf 47832447000599)) (node (lf 1482805) (lf 900814493943660588) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 119859652853818) (lf 14698569923) (lf 14698569923)) (node (lf 16577847487) (lf 882806691161735176) (lf 16577847487) (lf 16577847487))) (node (node (lf 12819095707) (lf 126450682773515) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244527) (lf 125358956576868) (lf 35738356244527) (lf 35738356244527)) (node (lf 999919527894007962) (lf 1117015865776078912) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326247) (lf 6272613642368306118676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3408231) (lf 828755800259641370) (lf 13221798021)) (node (lf 11208532105) (lf 1117019160485757030) (lf 11208532105) (lf 11208532105)) (node (lf 8486430125394151096454) (lf 9150620983040286703660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 9150639028225121796196) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 15033524248) (lf 972878686393663536) (lf 5436088337)) (node (lf 12819243183) (lf 128649974464536) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 1053942375476838454) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 16443277380) (lf 811059) (lf 811059))) (node (node (lf 48929945346057) (lf 123157382332427) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307680295) (lf 1035926880811532340) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 1026938369496236090) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 7969930263337716285448) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 1026926277217255488) (lf 123708011454621) (lf 123708011454621)) (node (lf 175926223028256) (lf 1080992563899269226) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967070927) (lf 9150548940839411433544) (lf 14967070927) (lf 14967070927)) (node (lf 3375413) (lf 96766955749396) (lf 3375413) (lf 3375413)))) (node (node (node (lf 900799099506311300) (lf 3391859) (lf 7674728328156437577760) (lf 900799099506311300)) (node (lf 58827831861283) (lf 14631010328) (lf 58827831861283) (lf 58827831861283)) (node (lf 12101460473106039078920) (lf 1080962874132086836) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941739) (lf 1103500665089097736) (lf 1941739) (lf 1941739))) (node (node (lf 1812127763) (lf 98966515908619) (lf 936856486981271620) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 1053952271081603096) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 8855337975369133785142) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 828743704423596040) (lf 2007221) (lf 2007221))) (node (node (lf 981871590588432522) (lf 900819990092513334) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7010591510958326464662) (lf 117658213859386) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1053967664244621370) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 8191048000041778364428) (lf 3293453) (lf 3293453))) (node (node (lf 11476967587) (lf 123158725222472) (lf 11476967587) (lf 11476967587)) (node (lf 869299194036617376) (lf 1008906383632285740) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181475939) (lf 8855473093253559795784) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 828747003898052630) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 7305631311597431685142) (lf 286725)) (node (lf 15235113123) (lf 1080973870792310856) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 9150404810258172526636) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 123159933796438) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 3375481) (lf 7969885240535582031904) (lf 614411)) (node (lf 129204361715875) (lf 131951865233432) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912455614601) (lf 8412580087702768582708) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941733) (lf 1103478675124649996) (lf 1941733) (lf 1941733))) (node (node (lf 10403094675) (lf 10470121530) (lf 999907981276201030) (lf 10403094675)) (node (lf 12953460911) (lf 1026938369496236056) (lf 12953460911) (lf 12953460911)) (node (lf 12396716465226540187664) (lf 8486466144289054965814) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986798679) (lf 81372987424776) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914386186389) (lf 119858982379574) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653868811560468630) (lf 128653330300986) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 1117019159478976570) (lf 8120901719) (lf 8120901719)) (node (lf 3260687) (lf 7305658327697637818380) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3178833) (lf 855785094336987158) (lf 1204363)) (node (lf 12148121765) (lf 15034171531) (lf 12148121765) (lf 12148121765)) (node (lf 13490495683) (lf 981894681472860204) (lf 13490495683) (lf 13490495683)) (node (lf 125909316706469) (lf 9150666042126304673878) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 117656804573195) (lf 828755801064947750) (lf 6346382602072256233604)) (node (lf 103915728511147) (lf 864790088797028376) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 8855401024664405458996) (lf 14698537163) (lf 14698537163)) (node (lf 132507192058031) (lf 1103500666028621846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 810742494416699403) (lf 8191246189211708604484) (lf 99516339626131)) (node (lf 3959873587) (lf 1035953265466703896) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353681) (lf 8634103147273783115830) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161176) (lf 7010501413119470108680) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2080595991) (lf 105557411708939) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814563866) (lf 1053952274437324872) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136354006221000) (lf 9150548936441364922432) (lf 136354006221000) (lf 136354006221000)) (node (lf 3211553) (lf 108861046964236) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 8191246163922941165590) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 128657893974122) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 1080983768879988780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 1035953273654001764) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695919) (lf 9060171800) (lf 7969786166841337839658) (lf 1695919)) (node (lf 3288719403) (lf 1035927976698888216) (lf 3288719403) (lf 3288719403)) (node (lf 14027366541) (lf 8855473082258443518004) (lf 14027366541) (lf 14027366541)) (node (lf 202317723467824) (lf 1103500667370799146) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 118209782210711) (lf 864790093561856052) (lf 8191327255104513048646) (lf 118209782210711)) (node (lf 99517816152213) (lf 1053936881274535980) (lf 99517816152213) (lf 99517816152213)) (node (lf 680005) (lf 1080969471201902650) (lf 680005) (lf 680005)) (node (lf 16510599358) (lf 12349145096) (lf 16510599358) (lf 16510599358))) (node (node (lf 8191210140627843104918) (lf 136347495383051) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732412989545260630046) (lf 125359359230052) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195735) (lf 8634112159970596012096) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 6272631656766815633428) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3457387) (lf 6125057710773940551712) (lf 319495)) (node (lf 12416491657) (lf 1117021359509012586) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453701) (lf 8412535051706494795828) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 1103463281693196296) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940557) (lf 126453166161944) (lf 7969876242132420296752) (lf 14026940557)) (node (lf 12819226791) (lf 119859652853784) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 981890284097372214) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1103500669920936016) (lf 2007251) (lf 2007251))) (node (node (lf 10330573011789929414664) (lf 1053941275965161483) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578646) (lf 864791194482769974) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110882003) (lf 125358956118074) (lf 122610110882003) (lf 122610110882003)) (node (lf 3547567) (lf 130851011411976) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079184) (lf 1080969473014235200) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421857) (lf 7379508371979579588652) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025179345) (lf 1080983770759037000) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 12349243412) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 7969732112650693017622) (lf 548875)) (node (lf 55528894275619) (lf 119861129830486) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235326147) (lf 123156845510700) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 1080983771698561110) (lf 15772475619) (lf 15772475619))) (node (node (lf 1663115) (lf 3473785) (lf 130852622024736) (lf 1663115)) (node (lf 1053936882281627786) (lf 94561892663320) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119310502109321) (lf 9150449850652492824628) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929895) (lf 1103469879568367636) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 117658214260822) (lf 999913478834339920) (lf 12013723795)) (node (lf 11879686289) (lf 1117010363385823256) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 123159933534262) (lf 16174948559) (lf 16174948559)) (node (lf 16712130791) (lf 6493929528659879837704) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914654638221) (lf 1026920779659116598) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526455) (lf 963875883843240000) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882073) (lf 981894682815037504) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 828759097855049740) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3391829) (lf 972878684648833046) (lf 1597587)) (node (lf 15369412773) (lf 126458467762187) (lf 15369412773) (lf 15369412773)) (node (lf 13490495621) (lf 9150485875051465343020) (lf 13490495621) (lf 13490495621)) (node (lf 9003074083391570215076) (lf 131956429504624) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187975) (lf 10470088728) (lf 972878685722574886) (lf 1187975)) (node (lf 103915460059277) (lf 123157382332440) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772377291) (lf 1035947773143072820) (lf 15772377291) (lf 15772377291)) (node (lf 131407411994831) (lf 1103486373048336416) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 98966516703378) (lf 94561892663307) (lf 7969930296323065118788) (lf 98966516703378)) (node (lf 92484965266054652776169490) (lf 1117019159478976536) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 680003) (lf 8855473083357955145782) (lf 680003) (lf 680003)) (node (lf 136905708437688) (lf 7969741112153366380552) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6375596055) (lf 14630838330) (lf 6375596055) (lf 6375596055)) (node (lf 12953559197) (lf 123159664885846) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066907) (lf 1053962172457893952) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 828744804740546580) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 122055857782806) (lf 11074084997)) (node (lf 12282355879) (lf 1035953265466703883) (lf 12282355879) (lf 12282355879)) (node (lf 118211393167559) (lf 1053965469650599980) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805189808295) (lf 1053968771675144294) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 105562444922904) (lf 12349423658) (lf 2214731789)) (node (lf 3154468903) (lf 105557411708952) (lf 3154468903) (lf 3154468903)) (node (lf 114362766885004) (lf 9150666023434607001652) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507124990128) (lf 1103500667773452336) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 963870386419851398) (lf 963869285364187188) (lf 118760812511306) (lf 963870386419851398)) (node (lf 103915996881045) (lf 98966515957812) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973254165) (lf 1026930672914726970) (lf 5973254165) (lf 5973254165)) (node (lf 3187075) (lf 7969876220142187741192) (lf 3187075) (lf 3187075))) (node (node (lf 10625612834976808763408) (lf 963875879145439243) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953575583) (lf 136354475507832) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162959) (lf 9150639008433912496192) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457325) (lf 91269397528596) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3375473) (lf 91270202834976) (lf 1368199)) (node (lf 96768164659336) (lf 94568469331992) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453641) (lf 9150404814656219037748) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690250) (lf 1103473177297993736) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11879587985) (lf 131950455947288) (lf 118759067680816) (lf 11879587985)) (node (lf 35737416622125) (lf 1053947873035026456) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448519) (lf 8633941017687197483062) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 16443490398) (lf 2023603) (lf 2023603))) (node (node (lf 10404224882845061103626) (lf 1080962874132037643) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101717107957927) (lf 123157517402166) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 136354072559674) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227913) (lf 828744804203675660) (lf 3227913) (lf 3227913))) (node (node (lf 3422855203) (lf 963880277192015883) (lf 3422855203) (lf 3422855203)) (node (lf 106115557171377) (lf 8855247897879028072492) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958062288) (lf 1053965471529648200) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506487) (lf 111060607123476) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 7969741119849947774998) (lf 1106053)) (node (lf 10773132750418740527108) (lf 1035945571099918422) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161633475) (lf 7379562415175108132908) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 1117015867252473942) (lf 15772442787) (lf 15772442787))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 7010555471708161441828) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 119858310512664) (lf 26941055131661) (lf 26941055131661)) (node (lf 936859236700815496) (lf 8412616116499787612212) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030076833871) (lf 16442884116) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7748434236364146507923) (lf 15033663627) (lf 14899675230) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 128657491050520) (lf 12953460881) (lf 12953460881)) (node (lf 16174948553) (lf 1080983769551077430) (lf 16174948553) (lf 16174948553)) (node (lf 2023639) (lf 7969669054559328321544) (lf 2023639) (lf 2023639))) (node (node (lf 846764701413228684) (lf 1053942377691824182) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 136902151184565) (lf 1053947876390813760) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426767385) (lf 8855337980866691924032) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408153) (lf 891813890684928012) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3359063) (lf 104463671476246) (lf 872488965)) (node (lf 125906229436549) (lf 131956026171504) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 8486466138791496826924) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 1080989269525135460) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302667) (lf 94560952975371) (lf 7969876236634862157862) (lf 1302667)) (node (lf 103915460010125) (lf 1080962874132037656) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478159274122) (lf 1026943872423198772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1103475378200330276) (lf 16040911055) (lf 16040911055))) (node (node (lf 47830433718291) (lf 123156846174252) (lf 118760409858116) (lf 47830433718291)) (node (lf 12282388643) (lf 819749700650844204) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 9150666024534118629430) (lf 14698602707) (lf 14698602707)) (node (lf 1941693) (lf 93467615510536) (lf 1941693) (lf 1941693))) (node (node (lf 12819112095) (lf 15033524282) (lf 12819112095) (lf 12819112095)) (node (lf 864795044384964764) (lf 1080981568782991446) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 122060489244826) (lf 1035951072483262528) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227943) (lf 6051225691885624573972) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 6272631660065350516762) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1117018059967332363) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 8634103141776224976940) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108012517094375590) (lf 1117024664016584816) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288473609) (lf 15032582151) (lf 111062083518506) (lf 3288473609)) (node (lf 7449600047) (lf 15032860696) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 119858981716022) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 16443228222) (lf 974947) (lf 974947))) (node (node (lf 48929945346069) (lf 119858847449099) (lf 130856380121176) (lf 48929945346069)) (node (lf 9002857884217955877012) (lf 119858848301108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 1117002666804314170) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 7969885227341442498568) (lf 3260675) (lf 3260675))) (node (node (lf 123708011454623) (lf 119859653468224) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 1117018062383415396) (lf 1581121) (lf 1581121)) (node (lf 122610245099727) (lf 8486466154184659615816) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 93468420816916) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 12349341728) (lf 9740205138888510980100)) (node (lf 1400875) (lf 105563585773592) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 119858847498292) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 1103489669972656136) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1204243) (lf 94568469331979) (lf 999903583229689918) (lf 1204243)) (node (lf 62126769446929) (lf 119860189790232) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966972619) (lf 1008916279908171830) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 6051198663690790535176) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407194820755) (lf 1116991672963498036) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 1080963976596946998) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 131956428636218) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 6272586616372495335436) (lf 3195149) (lf 3195149))) (node (node (lf 3422904355) (lf 119860190339144) (lf 3422904355) (lf 3422904355)) (node (lf 869299194305118384) (lf 7379517379178834346028) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709555343520) (lf 8855464086054305038408) (lf 123709555343520) (lf 123709555343520)) (node (lf 3440955) (lf 130851816718356) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 7969759134248457289750) (lf 1597573)) (node (lf 11611185315) (lf 1080981567642140758) (lf 11611185315) (lf 11611185315)) (node (lf 6778560579) (lf 8486367059599694495788) (lf 6778560579) (lf 6778560579)) (node (lf 195719848542244) (lf 8634112172065223917654) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 11611021453) (lf 10470088715) (lf 7674728330355460833316) (lf 11611021453)) (node (lf 1351106279510458380) (lf 1053936877918584856) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1663051) (lf 981902378591240244) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 1103486372377247766) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677893637) (lf 128653330571370) (lf 114361960628286) (lf 1677893637)) (node (lf 8855301943827497320592) (lf 126458870415384) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948497) (lf 1053965470321688630) (lf 16174948497) (lf 16174948497)) (node (lf 16577650871) (lf 6493974564656153624584) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846491) (lf 1116992772206690358) (lf 2214846491) (lf 2214846491)) (node (lf 34638576115755) (lf 119860190478408) (lf 34638576115755) (lf 34638576115755)) (node (lf 136904298930377) (lf 8412679173491640680512) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244315) (lf 12349177868) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 8191237156723686408214) (lf 1409392645)) (node (lf 56628540203047) (lf 136354072715384) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 123159933452332) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219110) (lf 1117019166055792742) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433735) (lf 98959536357387) (lf 8191246172719034187814) (lf 1433735)) (node (lf 8707709976289488486540) (lf 963870381587218456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906463941) (lf 1117015864970772532) (lf 15906463941) (lf 15906463941)) (node (lf 62129856716849) (lf 1103500666968145956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84022336846697872777953286) (lf 1116987273641295883) (lf 111063962566726) (lf 84022336846697872777953286)) (node (lf 169328347856932) (lf 963864888726962220) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569875) (lf 123158187737146) (lf 14698569875) (lf 14698569875)) (node (lf 16577716415) (lf 891813890416492552) (lf 16577716415) (lf 16577716415))) (node (node (lf 14966579355) (lf 128649974464523) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244511) (lf 126458468204646) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 8486529200181396406336) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 6493974571253223391252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 93468823470106) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 1117019159478976523) (lf 12416589991) (lf 12416589991)) (node (lf 8486466154191170060422) (lf 7084369478396991160372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076604459) (lf 9150666049822886068324) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 125353386082328) (lf 12349472816) (lf 5436219409)) (node (lf 16040468655) (lf 131948912001048) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 1080963973643714614) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 1103500669249847366) (lf 679987) (lf 679987))) (node (node (lf 18143619751945) (lf 1026919680147488820) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 1053941279321047092) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 1035945568885194810) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 114358336749576) (lf 3326211) (lf 3326211))) (node (node (lf 123708011454609) (lf 1035933476472012864) (lf 123708011454609) (lf 123708011454609)) (node (lf 1441187619047604256) (lf 1117021360918298730) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070879) (lf 123159933681736) (lf 14967070879) (lf 14967070879)) (node (lf 3391797) (lf 891813891221798932) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3424627) (lf 7969876233336327274528) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 15033663512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 7379562419573154644020) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726061) (lf 1103503963624030216) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422740499) (lf 98966516621364) (lf 972885284000301124) (lf 3422740499)) (node (lf 11216124835161333678096) (lf 1080973869248479256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040845519) (lf 9150485880549023481910) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 7010429355525432049672) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397525) (lf 963870384875814966) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651925158) (lf 14631010362) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1080989262411497530) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326221) (lf 84671790792716) (lf 3326221) (lf 3326221))) (node (node (lf 12013838499) (lf 1026930675263766600) (lf 12013838499) (lf 12013838499)) (node (lf 869298094524989600) (lf 8412535047308448284716) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7181492323) (lf 9150620998433449492552) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 7305604289999667413014) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 7969714098252183502870) (lf 548869)) (node (lf 8338730055520019054755) (lf 1080973871060746312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 900814488306401324) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 1026940576170016854) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155211) (lf 3408249) (lf 8191246169420499304480) (lf 1155211)) (node (lf 783720904639398026) (lf 136349911810072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119310502125705) (lf 8486367063997741006900) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676909) (lf 1103490769752735756) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 105563586355264) (lf 13289062470) (lf 12013707411)) (node (lf 16174686383) (lf 1035945568885194776) (lf 16174686383) (lf 16174686383)) (node (lf 1513271052884049936) (lf 8634040096878999814198) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7986798647) (lf 5903633718300100444168) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914386186381) (lf 123157517230134) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288719541) (lf 131951865233466) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401625) (lf 1080992560946430010) (lf 5973401625) (lf 5973401625)) (node (lf 3293455) (lf 8191102043237306908684) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3244369) (lf 882806692101259286) (lf 1335435)) (node (lf 11611185285) (lf 125358956118023) (lf 11611185285) (lf 11611185285)) (node (lf 125907571876035) (lf 1008916279237083180) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260036) (lf 125359359737956) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 385041) (lf 15033491467) (lf 7969759143044550311974) (lf 385041)) (node (lf 97318390292621) (lf 900818886352863256) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772278987) (lf 9150548929844295155764) (lf 15772278987) (lf 15772278987)) (node (lf 16175194319) (lf 16442900502) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626117) (lf 810742500255236140) (lf 108864805060676) (lf 99516339626117)) (node (lf 3691405347) (lf 1053967664244621336) (lf 3691405347) (lf 3691405347)) (node (lf 8855446076609906933904) (lf 8855464076158700388406) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 25233924184) (lf 90169080578056) (lf 25233924184) (lf 25233924184))) (node (node (lf 4228112411) (lf 109960223064122) (lf 4228112411) (lf 4228112411)) (node (lf 1414162721943142426) (lf 1080973872201597000) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1117015867454570696) (lf 123159933616192) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244321) (lf 118756651761676) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 108861718052886) (lf 4630814725)) (node (lf 11745419427) (lf 131956428824688) (lf 11745419427) (lf 11745419427)) (node (lf 113812943986883) (lf 1117012565899018284) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941383) (lf 1053967672163516516) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7600842271574581133446) (lf 3892510731) (lf 96768432144426) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 1053942375476805656) (lf 3288719399) (lf 3288719399)) (node (lf 15906513037) (lf 9150620987438333214772) (lf 15906513037) (lf 15906513037)) (node (lf 132507191877809) (lf 16443064362) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 819742003734659206) (lf 864790088797028363) (lf 118760544075846) (lf 819742003734659206)) (node (lf 103916265447589) (lf 1080958479038808108) (lf 103916265447589) (lf 103916265447589)) (node (lf 679957) (lf 963880277192015930) (lf 679957) (lf 679957)) (node (lf 15973728446) (lf 7305766411889671651336) (lf 15973728446) (lf 15973728446))) (node (node (lf 1318945) (lf 136348770959418) (lf 1318945) (lf 1318945)) (node (lf 106115691372719) (lf 126458870857830) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195727) (lf 8855473088855513284672) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 6493992585651732906004) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3539307) (lf 7305658338692754096160) (lf 581639)) (node (lf 12416589961) (lf 1117021358502264843) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964805) (lf 8486322028001467220020) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407546245323) (lf 1103464381204840456) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10805715081) (lf 128651921014808) (lf 107763951239216) (lf 10805715081)) (node (lf 16040452263) (lf 123158187737112) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1008911881861595190) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 16443375696) (lf 2007219) (lf 2007219))) (node (node (lf 10330573015638421454856) (lf 1053941278180196404) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11437512780695877238806) (lf 900819991501799478) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748119) (lf 126458467762234) (lf 119311441748119) (lf 119311441748119)) (node (lf 3383707) (lf 81373255860236) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453062800) (lf 1116998269764829248) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691389105) (lf 7896017206044386557996) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179297) (lf 1117012567778066504) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359031) (lf 107762072190996) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 90170020102166) (lf 286739)) (node (lf 29140078338053) (lf 119861129863254) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624729795) (lf 1053936877918699564) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1117012568717590614) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3506553) (lf 7010528450110397169700) (lf 1155085)) (node (lf 1053937981793255562) (lf 864785690750451736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311039013001) (lf 7896107282434980642868) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856929839) (lf 134702523645972) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161207443) (lf 117658214293590) (lf 13960151120) (lf 14161207443)) (node (lf 16174686381) (lf 15034171416) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573321) (lf 1026940574022533174) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130775) (lf 828744803935240200) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386137229) (lf 1026920777309929483) (lf 103914386137229) (lf 103914386137229)) (node (lf 136902151184567) (lf 119859653607488) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 1008916280579260480) (lf 8120901705) (lf 8120901705)) (node (lf 3227927) (lf 7010555458514021908492) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3473749) (lf 999900282413105174) (lf 1597603)) (node (lf 15369281669) (lf 126458468065382) (lf 15369281669) (lf 15369281669)) (node (lf 125907571875973) (lf 981902378054369324) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820014244) (lf 136354476015736) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1302673) (lf 10469179403) (lf 999900283486847014) (lf 1302673)) (node (lf 103915728511141) (lf 1026919677798285336) (lf 103915728511141) (lf 103915728511141)) (node (lf 129206509461699) (lf 1053962171652587572) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994799) (lf 1103500666699710496) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 98966046916740) (lf 900814492534374444) (lf 8191291225207982391364) (lf 98966046916740)) (node (lf 12282405043) (lf 1117021358502264856) (lf 12282405043) (lf 12282405043)) (node (lf 679955) (lf 9150620988537844842550) (lf 679955) (lf 679955)) (node (lf 1121531563521802424) (lf 8191102041038283653128) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375858207) (lf 14630207499) (lf 6375858207) (lf 6375858207)) (node (lf 12685058221) (lf 1026938373254447190) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 1080983770222166080) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 7305586274501646270484) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 130851950936086) (lf 13221568645)) (node (lf 15503581351) (lf 1080989263955099748) (lf 15503581351) (lf 15503581351)) (node (lf 127007486189767) (lf 1080987067414872108) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846534) (lf 1117019166458445926) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288473613) (lf 109960223064088) (lf 7969876238833885413418) (lf 3288473613)) (node (lf 4228243499) (lf 109955995090968) (lf 4228243499) (lf 4228243499)) (node (lf 129756332376204) (lf 864791188308705334) (lf 129756332376204) (lf 129756332376204)) (node (lf 1085498367919390896) (lf 16443113520) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7896026205551422750854) (lf 963869285632622644) (lf 118761215164496) (lf 7896026205551422750854)) (node (lf 9002857885867424759972) (lf 864790094971142196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 565269) (lf 1035937872303685690) (lf 565269) (lf 565269)) (node (lf 3195139) (lf 8191237149027105013768) (lf 3195139) (lf 3195139))) (node (node (lf 1297054836638023696) (lf 963875882702389312) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12819292335) (lf 1035953269090599012) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 981902379933417544) (lf 15101321431) (lf 15101321431)) (node (lf 3522861) (lf 6494019607249497178132) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3408241) (lf 891813892027105312) (lf 1630343)) (node (lf 101166211170440) (lf 98966515908632) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166964745) (lf 864790088797077556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458690218) (lf 1103478674856214536) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14027071633) (lf 131948911722507) (lf 130853695766576) (lf 14027071633)) (node (lf 62126769446959) (lf 1080969471201902616) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966989007) (lf 8855301946572114755638) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 16443621486) (lf 1859795) (lf 1859795))) (node (node (lf 1270031589404983306) (lf 1080962875944468532) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 101717107957911) (lf 1026920781068402742) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 125359358771258) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 7969669056758351577100) (lf 3293449) (lf 3293449))) (node (node (lf 2886000675) (lf 963880280748900424) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171361) (lf 9150395803058917769260) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976446263456) (lf 1080987069293920328) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522871) (lf 114359142055956) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 91269531746326) (lf 1138821)) (node (lf 10773348927599370608674) (lf 1035945568885194763) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15235375299) (lf 7896071249239915102252) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 8486529212276024311894) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1206988890263601156) (lf 3416479) (lf 7969786163542802956324) (lf 1206988890263601156)) (node (lf 24741897609229) (lf 123156845395992) (lf 24741897609229) (lf 24741897609229)) (node (lf 972888033719779464) (lf 8633977045384704884788) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076833839) (lf 1103469879702585366) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1220629) (lf 125354795688036) (lf 15973417070) (lf 1220629)) (node (lf 16174817457) (lf 131956025983000) (lf 16174817457) (lf 16174817457)) (node (lf 14027399313) (lf 1117012566570106934) (lf 14027399313) (lf 14027399313)) (node (lf 2023607) (lf 82472499068936) (lf 2023607) (lf 2023607))) (node (node (lf 846763051944411276) (lf 1080963973643681799) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622837) (lf 1080969474155085888) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509769) (lf 9150485886046581620800) (lf 123709622509769) (lf 123709622509769)) (node (lf 3490073) (lf 936849886958714892) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 7305793441184017317910) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 131956026204272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 8634040091381441675308) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 1117018066544164964) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 94567328481304) (lf 107763280150566) (lf 1433739)) (node (lf 6936768500368374268044) (lf 1116991671687872536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027415749) (lf 1035951071677956148) (lf 14027415749) (lf 14027415749)) (node (lf 16040911023) (lf 1103478676735262756) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 1026915282369413164) (lf 122058944790596) (lf 30238650343447)) (node (lf 12282388627) (lf 94568469446700) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 900825483422728250) (lf 14430134467) (lf 14430134467)) (node (lf 16376496316) (lf 7969786148149640167432) (lf 16376496316) (lf 16376496316))) (node (node (lf 14966595743) (lf 125353386082362) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 1117010365802020950) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 1053965470992777280) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260711) (lf 6272586620770541846548) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 6493992588950267789338) (lf 11074183301)) (node (lf 11879637157) (lf 1117018061242564708) (lf 11879637157) (lf 11879637157)) (node (lf 127008023109831) (lf 8855464070661142249516) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720617126) (lf 9150621013826612281444) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5435957257) (lf 15033491480) (lf 118758665027626) (lf 5435957257)) (node (lf 11879702699) (lf 125351036928024) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 123157516599350) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 1103490773510832196) (lf 974899) (lf 974899))) (node (node (lf 18143619768329) (lf 119858848161844) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424645268) (lf 123157383184436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775720983) (lf 119861129429050) (lf 52232775720983) (lf 52232775720983)) (node (lf 3285391) (lf 108860778528776) (lf 3285391) (lf 3285391))) (node (node (lf 106113677893777) (lf 123158188318784) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 1080990364876013670) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070935) (lf 8634040106774604464200) (lf 14967070935) (lf 14967070935)) (node (lf 3309873) (lf 828759098391920660) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13490004101) (lf 3539313) (lf 104464342564896) (lf 13490004101)) (node (lf 58827831877675) (lf 109961632350232) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 123157382381620) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 1103490769484300296) (lf 16175177963) (lf 16175177963))) (node (node (lf 1543675923) (lf 94568470110252) (lf 12752191550) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 123158724673560) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 8412616117599299239990) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 6272559592575707807752) (lf 2040053) (lf 2040053))) (node (node (lf 711654513434574986) (lf 100059450884107) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 135802102669463) (lf 1116992773615976502) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 136354475212858) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 6493947545257412608012) (lf 3244301) (lf 3244301))) (node (node (lf 6644129827) (lf 123158725189704) (lf 6644129827) (lf 6644129827)) (node (lf 869299194305118368) (lf 7896026213243641315372) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1859683) (lf 9150611991234194735176) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 6051225692985136201750) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 7305703369191469744150) (lf 1204359)) (node (lf 12148056227) (lf 1117010364392734806) (lf 12148056227) (lf 12148056227)) (node (lf 6778593349) (lf 8633941012189639344172) (lf 6778593349) (lf 6778593349)) (node (lf 1603336999258325028) (lf 8855473100950141190230) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10537246853) (lf 98965106622475) (lf 7674737337554715590692) (lf 10537246853)) (node (lf 1351104630041640972) (lf 1116987273641295896) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1486230763019452426) (lf 1008923976355463220) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 132507192090831) (lf 1103489670912180246) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3556974613) (lf 136349911933048) (lf 118760007204926) (lf 3556974613)) (node (lf 1466419) (lf 128657893703704) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 1080987068085960758) (lf 132506252353737) (lf 132506252353737)) (node (lf 2039929) (lf 828750301493461000) (lf 2039929) (lf 2039929))) (node (node (lf 2214846487) (lf 1116992771199516683) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 123158725361736) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454570696) (lf 8486466149786613104704) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3277083) (lf 7674728317161321299980) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 107762206408726) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 126458870685798) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 1026940573351444524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 1080992568060018794) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695879) (lf 98965375057944) (lf 108862791794726) (lf 1695879)) (node (lf 8707709974640019669132) (lf 119858981683224) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624713357) (lf 8634103146174271488052) (lf 13624713357) (lf 13624713357)) (node (lf 202317723713616) (lf 16443015204) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84023517438318590189256710) (lf 1116987274916986924) (lf 7969930297422576746566) (lf 84023517438318590189256710)) (node (lf 169328347856916) (lf 119858311430188) (lf 169328347856916) (lf 169328347856916)) (node (lf 981902380672499858) (lf 1026926274868150330) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040845503) (lf 936849886690279432) (lf 16040845503) (lf 16040845503))) (node (node (lf 12819095703) (lf 131950455947322) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211759) (lf 128657491460202) (lf 35738356211759) (lf 35738356211759)) (node (lf 1576312102153994270) (lf 8634103152771341254720) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3195179) (lf 828750302298767380) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3359083) (lf 999900282681540634) (lf 1105927)) (node (lf 12416508041) (lf 1117019160754192486) (lf 12416508041) (lf 12416508041)) (node (lf 8486466157489772093574) (lf 7896026217641687826484) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1630363545429098570) (lf 9150639029324633423974) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9731940489) (lf 125351036649483) (lf 7969849220534656024624) (lf 9731940489)) (node (lf 11745452199) (lf 136347495383064) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 1116992771199549494) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 1103503967784779846) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48929945329673) (lf 1026919677798285323) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638307581975) (lf 1080962877085319220) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1053959967663112250) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 118756383326216) (lf 3449251) (lf 3449251))) (node (node (lf 864779649745649808) (lf 1035933474257109003) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 175926222913568) (lf 1117024659453182064) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967038159) (lf 1026940575230492744) (lf 14967038159) (lf 14967038159)) (node (lf 3424565) (lf 936849887495585812) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106507) (lf 3473779) (lf 8191237162221244547104) (lf 106507)) (node (lf 90068884478223274941366282) (lf 125354795368472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 7896071253637961613364) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177957) (lf 16442785800) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570224147) (lf 100066028216374) (lf 13154844740) (lf 5570224147)) (node (lf 11879702701) (lf 1117002666804314136) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 981902378725457974) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 7305577260705321746440) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397517) (lf 119858981683207) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651925142) (lf 15033663546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1117018059967332410) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 7010501415318493364236) (lf 3162383) (lf 3162383))) (node (node (lf 15235063971) (lf 1026930675532202056) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 8486322023603420708908) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 8855491107652069310536) (lf 6913024067) (lf 6913024067)) (node (lf 3309887) (lf 6125039690877872898070) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p37418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481c3df5267875645a292ec68909950f1693383c4a3d306dc2f381e088c301bc23047ff8d3a1d1a3cfd25d0f3d1fee42387fe8f6b0b440d3839f23d20f143da88830ff54a4e0d5813c90472004411525580fe033c14c803f01211ee600992550f714a4604481bd25114a3e0d980c6a2fb101c2195173811645ca17ec04f22f902a605486bd05f909060328240a4a7170c054925310894a36034928c8f0b1e14054528d8b2e01ea900c0cd24014a2e07884ed018d4a2607887b189de031a04ac7b101294a1e18280c6a50b0c1c06352838bce15ea940c80f0ed149fe31d887b10b549f6043808d099d480e16691e8903b225440e481381160b5c063477f80c202a43bf88930ed201d400291ec86270c4c06347838152480c09f400781521dfc3c1889311061da44098007087d49ee0719278896b023425a527980da0b6406352778a321b4a003c00700e949d61af813ca4df49bc25a5273806a0252938d2350f8149be01180c68f131e24054526d81521dfc449876900e91f463bf80a885fb1f4417e51eda3da0902933d267015121ee44b887b0dbd49a60309268a4d748d43ea5269807201c23c8c15701a60b1c09e478d80c2478a09ec061027a211c3dc823f001e00143c6413d80c21dbc3c8813ca4cf1e143fec8690ff91d4600980a90ea21d3a3e2c8470f894996081923e902f200440b47b18f6202a23c0c78101511d5e1cf80a90eae05b2412c0a90a0620943bf478b85ba1b2a091c03700c2034c039878b024548de92d83de839b48dc0e65263a46a1dda13ec39f04f94986041827ca4bf04140cc47f3912e1fca92ec8690f851df641488010ef91dee3e288470ef5486e04380e30562486a92dc889100d49665ae9257823e2a0a92ac8470eb1494e43487848ec71d8c4184889911622223c3c787015120b644b882ca4a3054419f47f186460cfa3b3c3d90ece1fc2927c25706f9474e8e9833ca49b076c1fc524b8a321b3a924c3230679491e1fe887381c221ca3c5c78b112a1daa922c3230746490e3f88899110a1c8a920c4f1018d1d6e06f875aa47f01ac0df8373028d48ce1919232a47b09fc05487510f7d1ef644987bca477070c063523991061ed291bc7a7246b220c3b6521f80ca487a0a0c0630152480c0a05233867a472c1d1523191321fc2917c0ef0bd60792916c40909a548ae03f8299012948a619e9227a3a61c8a912c51303c9488e3df920705f54886025919ca43f00dc03851d5a3aa1c8a3bac8950ee947968f282faa43b12ec36751f38dbe47cc426521b80a60292906c08300ca07bc906827f0f6622543df521983b60ff290bc065241948060ce80a901261ec63bf88930ee51d6e043804901491d363d887b90e9a1d6c3b48815240148563c180a8a403480403a5213815211043c192119106204a907c7b9108e2052906c1ef048104f603880030279482e04882f724131dd4903c8950fa5481604684eb018d1e3e441878ea4071e3c44187828faf1d6c3eb5201800e1102439c087031221ca8ffc0630072034c0ab91e380e202a48f18768a3fb21a43cf51f5a3ea1ec2410c8930f611e6e44a879a901f224c40747578f361d4644a8780801305bc3cd879f0ea21d5c3c088210152002424f4179811205e28fdc0a90efe1d348fcc7a3039d47de08181468f1b04f4038878d23eb224c3b451658646459444291f3913221e28f5c08b23d546560469194a3e31d6c3dc51ef83b617ca430c89710c147b63dc80a90eb61e1a8f5c2e1051547a60f7823ea3cf0bdc8f2c0a90fa31f448f1c8930efd21ce02880a48ec31d8443951e189fe132a0bdc08902f5477e28986ca8fdf1a8c3a147658eca1fba8e5d1cb0fe146de1d691b68ec71d8c44751dd8136134a8edc6ff0e4146fe8df87f0a3b30c8c8ebc72523ab0cfc8e9c8870fbb225c3ee48038df6200a3afc8890ebe201c1ec51d185d60f628e7c3b10e6d473638284390abd200e19783508e5b1bdc39647678ece200a3f3c8990fcd1f7e3ef83db0ebe201a8e5c8990fb54726190833ea38f04ec1b251c58dee0e64397487d90fa1b7a8e1c51d0d9d470638587428f2f1d8c3cb51bf913222128dec6f70e5520d644c8834a377222c3ef430986360c2406351b9805600b430b51b783ae026c0ca51b58dc645d28d9c2e1050d46c617a81cb07bd46be16f8288a35b19ec25684ca855307ec1548286a35713e42b4918ca3530234279840f0969469e37d839307520d3a8d2c4f9038215cc2f151a387561cda8d0c0b3018607828cfc46b1ead467603480e700f5466e05c80bf006146660fe81ff0de915de38c857700de13cc22d519780de13cc22c519589ea12d28c9c6810d12315a8c8c6cb0da60b748c7c4fd018d46360db85e2a317039c034848d00f520fe449883e83cf040c09541e383ce02bc0f151898dee1c2c39751878bd246162778526a307140c4078825912620922bec57d0dd615da8c0c6fb045a18ba8bfc4ed00de11f4203845aa2fb01a4075848b00f545ee34486e522f30ecc39b51778dca45d61d68736a2e70b8c145517184020a1a8b7c7230c3a45b6443884f912e213a8b5c6e522d31a2439b51678212044c0c951658bf61b7a8b1c50f0a42031a8b0c7010b1a1c92709c5851c25457e3818724a2bb0bcc362515b864a0ee41d0515984020b7c12a515785e60a6a23cc43908f1) (ReplayFast.packedGroup 6 0x1aa406353578e024d563929353a4b60f6a9a4c1d903a6031a526c1c70be5277e52c87f710be29343f98805076e1cec39b86cd075a0bac1ec89de94b3290452e88a900fa29649a48a2ca69f0bcc14e5349895a16dc9a785b294bb17245164a5994ba296437585b31459296652c8081010a020c3a28741076e1a2c33188670ff24d2252eca5914ba1d143a084f7267f0ba435c4a5d8dfa1c543858a1714ba161439288870fe6218499f53518f9e0a7a9a7c6eb0e8a06ec3a082e90d62031c28d931b03b217ca9a6c1bb0e894cfe04280830cca1b6c99f89baa6970edc1ed5349874a26ea9a3c323074d4d16042808326754d0e4448862a6830c2c1fa533f8102020c1d3533d89de14940634a4d810a020c33f8677149a296499dc5fb0cc94ce627b86b8902b019440a921123e248540058240a66f021c07080c6a66b1cd42655333880e11fc22c522da45a12d2998c77510214a06220928100e91ec60db80ef0f614cbe306866ca1cb11a423790e4a65b0b74363932b89e21ae22eac5d5265314d42d953278372042c0bb53258d121342991c11102ed4c8629a85c50b654c7e08281b102fa05da98ec0d100820242907c679241d4c6e0bb8179022616ca911c29303d6488a10dc7ad04361d4a98cc6e10e6d0dbe2b7848302960dbc967529b81460652422c03900e91e1630a929a8c8f190432386f486ef1e1442285be85670acc1bb53178a2a0c7298ac2db06394c4e38b8740a623173c2f643778d020c721b7c36f06ee4c3e20984110de94c3626193088eaf020c16787568f5f0ec41a747598f5e1d62985d1f504814c261f88736a60f13b422d53058d4e1d02977c0ed25dd110e2218242a6070cbc1a7530189f2118297fc76909b61f4297ec03501254bee03581bf018d4be62f481e4a5ef0fb439b52f58e2a173c3a252f38ee220a428252ef83664bba978c1c1028d4bbe1f981dea5db19ec33952eb8c0e189a974c67725cf1a7433852e58ee6024a947c06b251d4b8e06081de870700d41c146c98d921cda970c0cb006a01c296fc1c307a54b760da81dea5b70b6c0e19288a5b31a0439b518f8386463a44bc1eb04fe225c10c52d7880210fa951c1bf00d64a8a96ac149005a11623d2c1cf01261dd43d252d3881610ca8c7c2e9231d483e30386728437107410d4443a41e110a1c1c38300e14b4619183a0a59f13b422c52cd867a1f74965c80507b14b2637b8736a58f1fe436f52c5824a087c01852b3a5660f4a961c6730c0e185411b52c1880e118295bd2b724914afe8fa9202a57b48d403a52bb89f6101c22d52b98df61bdc1cd52b78eba1f6a95ac3d30e2a4ace1748740a563100422052af8e2a1d02956c5130da54aae33e82b8857717e48b742b785761cd415b52a98a2a1b4a911c2c5244609fa953c05301c20ad4952c18d01494a2e33d8736a4e700ac0868351046d49c62158685236a189a922c2e907a5483691a8070a4171d9436f51ff8cfa0af28f6d27100e9102e206840b0de9467e1e982e911331c542e78740912f1eb43e04895858e224e067803f053221fa445c34b1107015c09743838ed61dd4049437b86f61bb41c14881a41e11023fec7fd07850026042800890ff01fc905409580fe025243ec06523d921e638192448e9b019c3a64875833e47fa2bbc5770af11ed603287b484fb020c13e412381f2048a435c06f25151e460cf879090d301fc9394865859a4832428c477233d01d6030807480e30184038407380c201ca0b6c08102d908fe032823e812f01fc04b427f810609fa0b7c08102dd11060338440812301fc04844a1810a128221fc067087d111603384448887019c221424380ca090a122c065048904fe031813e893f021424f409380fe024a2cdc6f70b35212e445887c8fd7222c3f5481b911621423e4c8970f911d4e44187528f5b220c3d647d191261f423a5c8930e952036449881a9017203440547f9901a1fe23f2c80d0fc91f3e40687ce8f3320343cc483b909620ea418c84b1061217e43a886490bb21d442e481990ea2062429c87510a51d7644c875c90b3226442f484991322162400c80110d5211e40088489053200441447af908e1eba422c86910891ea643487a8865b2254196474f912a1d3a3d5c8950f551b7e44086de8fb321fc36f475d90f21b7a196c7d90659004e3ae80128eb31d6400947558eaa004a3a9c75300251d3e3a780128e971d2c00941cd81a601840e6520380ca480a8d7c08b235d46ce04591b2a357179c8d551938d0a464a154c08b0551461e07791868c531be431443538df60d4a1aac6fb06a909560368254851f022c147428781160a1a144c08b05110a2e045828aa2e3022c8b8428d81160a3222dc06f08b5051e0358146829b01ac0a6414f80d6053a03dc06900f5029604380a4829701ac0a5414980d60522313c6f90c4d18be37c862e8c571be4315462d8df218b21a8c6fb06a10d5e37d8356869f1bec1a7472f8dee1cba0bbc08902ed1176037845c88bf01bc22f445980de11628cbc40f232d462e027918aa2b301b48ac52a385d249023b6c76d11064a863d381cea53f1a1439b529d820604ba0e6c1cd00e147de0d9806b23ed4a6e3098030a5330a7c3f087cd90ea1f3290fc0d5243d4a5e39b8685072608da94ac3af0e571a2415c459b8b361c3c3955207859203641eb82f68f7f)) (q (ReplayFast.packedGroup 6 0x187448ed37310ad245e3ee8340921f46ec19e490192021cba118c08701161a1c11882be9203021c045830b044a0ada397c72f1201242e985807491ef43347ce829521b922c641a85608e5f262480e8905125623dc47e8ff9120a505c487872f123a09dc04588b102764062397cff9121e023401480170116483c38589170e5e1674458890b086604ec20f902692574074495941d14794076495901d14951fbe38987eea0b30edc3a1505787520d3a829c2cd0fa14146386872ca03b23f4522c70b0e59262652289889ff316649fe4a45a83a2612495c92b11fa29147fc4f7f811a022c90780870052005c7bf4ff99ff224527bfc67b1efd3fe6a0e89129fef1a2c3a34fd38cee4b9a522c90511b6164c1d6871f010e009400b8089032e04bc37d8fd3251629127e9c08b04ee432c2d1940514493ede33f87369f6b0c5c3694935845a18a2495c8f7120a24d2493c8870fba1fc247ec39920ae23f4480941512560e4c49388b7064a1c0c7d4c593023e475a7c7c68128413dfe26884cf0a2610ca7bbc8530fc13dd644387229ee7021c044819691fb23f44804905875a021c044941a920324141d693ff03b626d247ec8fd07260eb49ff83f307d2076c480808701163dcc7c58299218d3dce1c983ad27fe0fcc1f481db1202022c8498291002e009c11b86f9075a4a5a480c291011a021c00b808b004e09dc7b9839f1f1e24047bf4f7384ee0a4404680170116009c7bb8f73120308dc9078a4491fb0e4c1cc9057282e3ea41f983e9010e022c044890111fa0c947da8fb7074e3dd482c87f505323eee8dd92489f6f0a4404680170116009c13b8f77123a3dcc90782369f6b22c405a80ab03c2023404592f5121e163409d8fb704ee0e7c48e920f1f693ede055808d0116022480e91e90b6e244a7dac8fd0522021c00b808b004e08dc48b82111efe423a7d4c025002e0e4c094839920ae505c046808b120223f44588703064a3ed47d48277073e24749078917042249243ed87e706ca04ec48a890f2642244a7d4c8b1004a005c09480ab01164ee47dd8fa902ae056409d8ef71fa6243c94689149f6b023404580891f6a483c48e82771ff23edc0a890529f6b23f41488017004e022411b891704223ed482881511fed3e3e14b82931f1d3dde0438089052e0a4c7bb4f7f9efe0a5484a5421811a021c28c84cea83f17ec30e541d811a02242e485b6a837076c0ca541984ee19829dcc8b1023e23f28e3c709238d415e49183ad010e009400b808907264ee282ac7e510653dce043808b01123dcc82a829520ad505e05a8025028d5056344940b8756021c045940aa8271a0c15e541184ee0e9c330940f90be1fdaa06c4ff09311d961b287650e454b9e046808b25cd502e18582bca8131c0c1b287250ecb1d9444853678df64d9aa03c527099d501604680890b75500e37d91cea803144c2fa53ff810e02240ca53fd8e1e1cba9fdc5cf0be14fe634e86ce8b7714d42eb85baa7ef1b5436c855e8407080c10286f4a7eb020c16287868e9701940f4874aa7e7138c202863708894fc69c184b4a7df021427087d0a7db07a410a53eb81da4fa60da80c6897b12f439b53e781da4f960db80c6a7c713ec22f53e185ae0a8c9efc1fb050d4f760da93aaa7b706d416d83eb07a54f667ce803d1fc94f5e026807aa7ab45548618637228d4f4e31193d1a2da1c8a9e7c44900614ef603593bca79b06d48cf81e4a797089413653c98bf618829e3c6ef0ca94f169a18660a7871b049e0c76111194efe9a9915ea76f1c3c9db48238bf217f469240139046004a9dec06f0af90da627d874086c30d8436b8368882715a420987410c82116a911c6bd0cba488a3bdc29501221dec93053bb8c9609529dcc12f032d4ede2cc91bca41300fc90453b5a41a1dda9d9c6850c4d4bf606592fca763022c17080c6a75f19ec33753ad8bae05ea9d5c2db07a54ea6088817aa74f1d3c3b553a5900a0f6a3c1c0630f054e8e02d8030a743183c9cfc71b0de94e7618883ab0d12027415e47bf858a0bdc3df9260a7370b140f5829304fd482614c809124120bea0a7c1b90216053a9ccc569272f13e422f537d89e64df29cac32f07620d429c9c1bb05c20f4a9c8d1bb100d4e3e0518198a71b17e430e538b909221329c4c5f90eb94e1e1cc9188a70b08941a753838a6a16d2098c10502ed04b6098801902594e0637b92d885530b8c154537f8cee1cda9bec40f08b54dee30d881b10c54de61a086db0c414dde33f86d2a6eb46f43748628a6e71f9419e5371895a4c829b7c41b23594db61188354a6d71c742bf5369875208b41ab536787521cda9b2c32f06a54d8e1d48350a6c321643e3535f895a16e29aec7f523761fc27bdc09d099d3de6303866c9ed3076c1fb4a5d895a16ca52cc60b0061290639a86ca945b10ac2694a178df24a7a4efc41b0c3526ee305860900610c4e37585b286070c0c18948a9915228b248dd3490be522a652c8a4114ba246c37587410d4e1aa43a288a900fa020403f853b0a6a14f42308a17137614642f981b5266e3dec7bc855d02923da24ddc53d0dd61d043a281bb26b605da48dca5914822974454807d123628b42da89bb02e24d6c3a349bb876e246c52c8a4114ba22a403e8081010616d40b889bb26b61d0437089df07494d6e35486a7018e4d2429285f2a6b3) (q (ReplayFast.packedGroup 6 0x107c81c503d80de01ac00f80152952450482085e7025e420c1a580d302ae067c897909ea06f42cc45394550bca118c0378023002a40dc8f8948121f540de45390b328aa17942f39079207a40da81cc68511b940de069846300de01ac00f801528d204bc37d834b0e6e528481c846d206e52bc84d503981a601ac81c909d295f067c89754a1804600543428432a0f3118c0378023002a47c483c846d20f55156231913724d3008c00a91f0a25f1db4934503d88c6008c00f8015207a10cc097812b20ff1be434291cea07b01bc035903d08da449481b85e7294140f681e912f2072179c0ab907aa07b17942f5903d02ae41faa1ed4b9210142cea579453149201a42c790b31ebd438e0348f5ea167514c524858f2166229c2318023002a438c8f8c4330d0a03fa871c469226942cea298a4908c6163c2d4806f228d3fd644387dd23913f6e8a18477228d229e4538e9380de3faa453c463017e02b4036806b291611b4234846f1d263fc47f78fe71f9a3ecc7f985e5114e149ca3184b7098a3fb47b384df289e00d40658a3f0c6e07ce7fa86c70e6e3f6c163945483e307cc0f8875c9f3f1c843c3c75d11091e0630286288c731bbc374857a81ff007c00a812f280604aa07ec2c700be1e043c3943d0e9e47c431c863501fa03fc11f875d2906221439088f0912b02ec056806d20f642cca5b81e107e6062487183d5112a3e7aa5fc81d0f6552f60428874a9770b4493a54b9a8ca1cdaa2ad45528ca3f0aa2ac05f28aa067c8f146578fba0d0a329c6570dd2194aa5bc0bb015a0792749c023002a1be42198e92a96b00d48f154b380de52c6889846f220d52be23194ada8a616a2a55d0ff08d2441aa54d10108d243eaa53c18f014952962628f9ca94716bc25f8190a943055c83c549f895a19b2a4ec6890146134aa4dc35f07b5513e389944ea933101424f54978176007c0bd54958fba0cf2a49c5f90c35249e4938726a9230844311548f817602b40f2946aa91b01a47a2548b80d23c12a44c39114894a060359008800b00440029280a90f01ac0348f16a90b19fc313546b80d601a4a355483826e04cc3a8548188da11cc87c547f87322912388c711071e1cb2a3ec46d1ec551ee3438736a8f301bc0348498a59b0c849665477923a4e327b0c06f00d23d8431b8f54a4d749ac17d547591ae28442c589f6a8e71c2c8de54718cf61ae2a37cf4102b23c3aa35cfbf28d63bec035806928db0544787546b80d63efc0348f1ea8d3007c00a812b076204ba7dfcfbf02ae05747d64fbf9f7e054c801546782a640aa839c15720e5519605d80ad03ca0eb40f05463817e02b43408526a8c3517c39b5453a8a6235aa2fc01500421a143448236a71f0ecc9c75453a8a629141cb895900d2007c00a812f023e3c12a2bc0691e45514e46b8a45072e1c2c94b945328ad51763ee833ea8b70824a2cc2eb04d9515e00f8015025e02ec05681e512b2047c7e15453803e00545228397025e01aca29545580d65142a29c8d728a3055c0ae8fb2a0ef0d7c83b544f80de01b43518656a89b510c219544b917649244625421a84222b282ad0550fe1512609d8990a0df01bc035806920523cf40ab906ea88f238c467843911a15116036806b065e0e02a21c06f00da51063028654a87f01b403583c906f550f6163887c8e9b1d34120543b8dde1bcc10352bd8222041c0c9482785a6090206fc503257a209a024c04901be01eaa1cc4fb08b550de3068674a86b1ab4306864e8ef71c5c3a1427d8b5a05ea0b6c39f052a09f40b68003001e1dea13ec7a123fa1f143bc827d000a02423bdc2c50ef550ce070817f014950c629b8d83882e1bd250ec4a50ba927069a9872693371bfc3818a1d25ea22642e782e91336360c4e089bf19ba1ad41e880c70a3617cc9a48b86a85f165c2f693bd22c5371e6e383d29c47031c9a480e5146b0ecc0ca8199020a05ea4cdca1d11324bd41db85cf0dfe1c0438186d70dfa1b5451a938302d60e8c3fb87f310be20144cd8e23149a0f6a711ca1d0dfa507429a85cf2706226499084f725ea06ec174942f0afe01bc711542f943a226427b92f505d2146c97d542ba69217cc711c51b018d28d61748d151c7628d451b83d10d6a031c7118bc09c3f14d4a164a1d8dfe1c0438186fd1a12286c50e8e1f1c1a17243a28741079e0f4435a942b018d50b636b86d50b6a16cc0b5849d0746503c32f542b976a388e28d891a9b9748b426749e590b21f6a4cdc99b1a12368c50d8a1d1c3e4c2c1e485d30ba21d0c34586b70d56031c711866104ea4e7461c82771ac1266e97a88990b9e0ba44f2930b079a34b44cd89990d6a371e0638c2183ba146c2f949e5a5ea2264174868b13c6371c4f28cef0d6a1aac1e880c71b96351432f8661093a09dc610851b2853027434484cea84f127432f542596b2047c53f54238a3217d2a10c11f11f1506e0358149004a031aa0bc887109e186aa0ac6a327fb1c4c3a053798e3a1bd2417c41f105e154436c86dd0c423ddc19f482f905e20cc42987e526f14dee20f93738bf6186a985c71707921d12973c5350b664df42bf524d8e6a493294bc3990e590aa6303920f055219b28f4c4ad09a142563028626a11f1c742ba50278bf64dec32f501d8d1a17f432f501987661a2405182bc884f109c21780309313206c438492b8bf6) (ReplayFast.packedGroup 6 0x3c1cb80fd825e3c12007c141000601a47a880cd00fe04f41698003112a068ca43855d09ca1604034805f0802010479682611e720b1c3c480fd102e003a796c041019a3b6427281a3017a01a402f80211cfe3c9c39b86890cf60a2479a82cd052e025276cc06928d23c1244ac0030f2701b40348f3080071e4c001806f01fe3faa3c9c793007611cc00182d3027a118c037806b208e450c0d6881d2112034c423c1570ed920762f594628f270504001806f224d14be4468726800711b42348141226211a40a0838305a611a40a0852f0bd6000c0ab90808a5f000c23684690282118c035852f1fce1e4c408c157207d1e4e84d8793112a41ec84e94c9069651823c9d09b28c650f2297c06f2955000e09e814108d211b41c1855d035a13942979131113601bc036805f216e000c87386c70ca6531489c452f828211a423680bf015a118c09e82d309ca0e0c2ae852f0a4e44c2297c8d1035a16042cc88f10e4e221c41685510a5e04fc222c5bf108e1e4a1c1c06b207d0506231926905a63cb40a081f329163fbc26285eb1ece0e0c7e141f380d63eca0a0ced9027a01ac0a0855d1f650506796813d1db2118c0f9400f888a003c11d814083e7522c272909f017e02b4036806b1fde3f347d984c3096e131429381ad1fda3d9c0428405006a032c40893f303e52046065808500da3f3405e805f00422044908881d0eea48542508869059a196c14882891fa93cb676c806908da3c1276cc06f1fd6118c9344e9384ee456a3b1c7630e4d1e0e037806b0dde1ba42bf438382ae0e0a364c8330fca0d0a2abc7010e490e0e069838285a740dc231813d05a63a4c7968f3b0aae11a42378ed90b7a44d4a688ff08aaf01bc0359047027a0b4c7498f2d1e7616f4037855702b61b222abce93027a0b4c7968f3b0b7a4ef43c1855711a11e0e03786c99fd23b743648737098642ca001c0d5058e1f443c18769000601c279dc5bd277a3cec036806b00be3d8483e90ed2186412c25b84c501aa0b1c0d6914d1e7a3e9a7b0c5bd277a3cec037806d00d6017c8749043217642cc06a81ad058e12dc262913b1f463cf69f7803525c93cee23194749e5b52cc749c0691e8a04f42de93bd08c63a4ca3a90e29d2701a47af813d0b7a522c36484632982427c81e46c9a99217c22aac73707de17c2169c06905a63c141698e9308de3fc2169c13d0d9240dc0378555296216f49de8463017e02b4037806d00d60984a6485f10a4e1b1c32982d308de430c82591550aba18dc50a42d380de42cc25b806f00da01ac8a590a1217e411c844913d09d20b4ca5e45558b7a4ef423180bf015a01bc0358069291a53242f885270d8e15547aa8f130aae28422aac06d00de194c2de93bd00d601a42aa8f151e5a3d842ae8a148aab155450846c980de01a436490f929663cf47a08e7108ce40f479d50f980de531c87c846f08da442a87cd10308ee4402867c069114e532a364c6c9027942ce8938475228d1b26231806f0d92427ca40907d1dba11d476b507d88d211bc89a46c98b7a118c39b86c90be2518c81b48a788de229a81bc06f00d240dc428907d299e3d4a83ec46f1eb940de87194cf114f11b48a746c98e6e02f405d80ad07e607942f686c907db1a2418e413d914e42cc81b9455027a11b423783ed229e118c234846f1db201bc89a84c30e6e41f486794b0a1cb007c00a83af23e1433e03582612146422c82590b580723e860698157033e1db63b6807087db515409e846f08da229c85990371f420fb488594c90be9421e0f7887c87db229c859903728aa04f42378fa120fa02f405d806f00da01aca58908b2186412c87680d302ae067c3c882c724ea0d641f6911ea0fb17a4a649110a0773ddc3114fa188c611a42378ed91f4243e276cd09f1db13e862378469017a01b4035805f00421cdc2619133207642d487285e909720354163907d2252067c344867b098e137c1448fa1210e433a87cc46f08d211b42318ee5225a528439b413da06e51540378fdb206e01bc09e91469dbf0b3490b413d914e5154231806f08ea04f493490f8827b515423a90b3114e40dc76f85e900de42248938ee1027a130c39b91452282446a8a2c06b00de411c0cf815701a601b4a5d90bea28302f405d83ed87c20f4a09ec06b00de411c0cf815701a63b8403690bf017a02b400f801506b21e44875813d09861cdc1a483ed27ed04f6037806b208e01b485f86c722960b4c09e5087806a421a892ca6b05e6279a76fc06f228a441476f847508ee44948a094d18be2532481e54cf80de3f6aa66c1ab24e9515681b806f00d251547ab806929973d7c034846b1eb9532600f80150692062c09454c780de01a479e8f4108d63cfaa62c63711c51f4e3d587d2a95352a47ab54c38d061cdaa2ad03700d251547af54a7815a0054a535455a8aa530603780691eae52be03494a988ce3d42a40c06f00d239ec73b84671ce9515645384c301fd4fde18e91f1876604a2897c70321f7489c8e4509f8046005437c8432a07b130c39b5037a16601a481b903d0bca3d8a843c295012940f64539037207a118c843846500d203fca508f50a137007c00a86fb025d421e81b908380d23d7283cd3f70c7540f60349037207301bc7ab5037a166229c81b846908e6106c037806b207a17942f59045210e3b7c0ab94690e6e)))) (q (q (ReplayFast.packedGroup 6 0x1540524045808a086a1f6c6ff0bf2505c39143838b0a2842169c5f905671e1c39141418c6e209a038c0bf017a1a04a38400380d60acc0388003290e11bc825400380060b4c03580710566118c222846908da1d2c82494630e6d000e03882b300d601a400184691e2d000e03882b300061114035846d20921ccc035846307da0e0c804806b098a00dc069815d02823dc2169c07100060b4c39484448e9701ac84f8e9e8e5317942f5806b0e524a040d1904c8e5317ac035900902ba034c01b876c888b01ac03480711e2d0b4e0389487056601c4035846d209101c615982d308d211b40389131101a118c22283ed08f717ac37b85a8888b203423194ad00060b4c0a982b308d201c440685e52102034c42342d380e2203400182b308c601a4222815105a611ec27f85eb1cd21ca225ec6e50dc215fa23dc0711db10b4e23185a908c601a437b82d309fe1ca2222c80d08c652b4038880d056601a422288f10b320b4c46885e50aba3d8a222c80d08c61c7c2d28071000603dc159847b08ca13642a9806911a617147a781ad088911ee40685810e4e223440c88870fba11ec20f88dd0d0a1be403885cf0e6e1e0c3d2862c80e312f4231880d00061e8c03881530e951f462da84b48e97427c394c0691eba0fb4791407180e220343a5872908c60acc01180150866510ca23859911ad1d2e231880d0046005421985a50e9616a23d2c20900e20d1ca2547a38006054440680710566118c011801511ae1e8c3948599289a511a3d1c00302a2235c231880d000605442d28023002a10cc3a5c06b0e2a173ca2192e711a512f600184bd02a2226c06d819f056611b4038806d00d21e947798f31097e3d643d18f390e96010c1308f268f47054416387a28e970acc202806908da01b4798800302a2067c06d889b01ee01c479c82611e4e1d2c8fc47a5807a1e9225ec2b308da118c25e87d128ae519484f80690e6e132477947d1897a0acc2368463213e01a43e88ef3207a13240ed8fe88fa311b4a2b47738f66090225ec2b3101a000c038803d08c6427c23694a1011e1f4451f80d100fe136405e80bb015a01b4034805f0042515c79885e7097a51f41f781ad03be0ecc04982870ee6414c79a4a3fa972515a3e8c4ff08c6528426747a381b6067c07b805f0f46073a3e2c75f0e4d1e9e93087c527e91e8e3d387a30f1e1f4421b813e908f067c07b88470f1e4a82423ca3f226d203615990cf0566000c4068e9b08de211c8454e9b80063a6c2f482b3101a054c07b8ef1035a13942ae8445888a28fa778c2b308de454a74dc003101a054c46b480d8566433c00190e302aa0acc2ac880d00de01ac468857d0bd2235a406c1550ab201bc03588d10afa235c2e294af098a525c08b81911159128637586f3070901c6001806900e21284406815302aa3d02406c4a1056601ac0348f0f08de40b2250c003022e01c4a3580690566118c03584a11e1e3a6c23683ed28cd1286038800302a65232038c0691e8a0acc037846d00e2032ca5594a5221d01c6001803700e20acc2368003006e02f4037806d00d6017c01087690ed620343ba94ab216240c488780f7096e13148848f9d09be10142508091102e196c1488289219928fe0d6855d027d0ace03791071de228fc001806f056643ac7d18003147e3c640378fec9e333c640a9806f00da3e9485f921f0ed61dd497e4fa388c63e8c84f8003147e3bc41f69038a0f70a640f482c7112648ac1ea87770f5a48e49f6823f06760d641cd503d817602b400a81df014a13248d1503985663c640a9889b20720fa4a5b85e702a601bc036805f217e450c8759149058e035c90f81ad25fd40e678c806f00da42fc8a190eb22360b1c06b94cc9f473bc451f806f08c63e8c85983ed206d207617983de87db20742f594b885670fb47d182b287db0fcc1f65037a24e11cc8a143ed817a02b434083ec9fdf098431442b385660fcc05e80bb015a00840ef873707660a1c130806f00d6411c85090d11f4a054c14b88b285670fcc1598fa31fd10ace05e80ad05653fb67ed84c521653fa605d80ad03be3f9e0c687369f4701bc7704ef19de201bc8444f6582ba00dc7b0c19f0399211e0cf80d3006e211a79dc17b0b5e133a796c0bd01760f4a778cef1033e3c66035806f208d05069da81409de328fc001815d01a600dc778920d0f4d3bc651f800302ba034c0e74817810607bc3a74141819a024a09ec6810c51003e52987132885000e09e81410006003c7788f3b102e28fe0349038902f01a47a8846309ca3cb405f80ad28c6149c036806900be007c00a8f0529723c8c7988a3f0d8e3ce416387370692205c0948ef3030a01fc02092011e3128fe037806d00d2194c7b28637147d3cee001948c9de305040018ed980de01a47ab82d39ea211947ae400f80060504169806f00d2003c7ab80691ea201a476c85eb1e453b662329082801f000c0348f45000601bc034800f1ead205e87294a6801f04f42de81c700063cec2f98069102e131c0078ef0902f000c09e806b00d2205c2ae8f16902f118c1698141000604f476c88170b4a007c00a812b0b7a071c79d85f30176131c25c8195264205ea79ec4651ea13cee0018f2d1db21cda796c069003e005437d812f1cc922569e086be902f01a437b85991ea2107c94f8a12801f000c034801f002a) (ReplayFast.packedGroup 6 0x1262a9fc24b0ca9543e0fd950eaa7b1814315553b88a251c2a9cc5bd0e8954de38d9530aa6b19fc3c055338cfe18baa98c4510ca91d568fe8754aa5f047c57f552d809e09b29cfc6f90c0a4e7aa95c22f0c5d54a617994d6aa47548c59155278b1e164c57b53c5a78a1c8a94cd29906791e1e37f85fd0f0e476aa92c42b0c4d44ee342809f2275548e2c88df08ec71d8c2a855218b1e33d2a8fc06900da09c2a03c4a509954a4e043808d015602e4a0348cf8006233a879d51f0b0a163c6e850ada05a42b47a090db1fc243cc168835f02a60354949551f9be2160c70a551d89ea13dca56551b8bfa1a3433055198e061c0462f551787ee09841fc5515836a064a9ffc0ab016a07949ff55138e061c046715125a24a24eaa88c193032e03840f25461a8c21342a87c2d70511543638087031a013ede37c8fb6aa170964396550983ae0fe2a83c71b04a2181432855058caa1944a81c4fb08b14c4e3429312a54b4a943e55501900a0f7aa7fc68b0d8153f63ad8494a9f713fc24854f98fba20daa7bc2f304224b32a4ad16f110e1b6ca4a53d384224f4ca4894f58dae2472a79c1470afd53c634586cca9df0c1c13454ed8bfa395aa75c71b0c221bd2a74c05101c60292a73d4e10c3953962c08726a9c7106c9e854e1a2da1c82a6fc60b044218a2a6ec5fd0b113dde7bb93c8a9b7092c3088206a9b319fc36554d78ebe1c8a9e8d3d126e552ee17594baa9ab14ac70754d380b610caa68c3211f3d533e2c08498a99b1b84371864e8b1310e42c48725111a217431d534b838e4d2aa65c211299317e437f916e94b318bc314843114b147461db91d0a98f0c5c1fa4f779eee0d0a3c5c78b0da5531638d8380a98716848de519ba336457a8e9c32123a61c92a60c725110e213c3ee93c90a9e0d0aa5ec5190be552ee0e383dea97314642f654b78a321b2aa59c58f22bd4a1618c9284a9631c642288574a95f145436554ad8e161d02a55c6ff0e45529e1088d8386420cf220ac4151b051eb63d68214a94b13dc06354a18dd616d2a40c3212901525e17582b8a91b094432a5467861e519aa45c4170c2d5206104833ca8fb13ac27b86cea8eb0c3c36954718e32193aa33c229057151962958e0693ef000c4fb519b8642474a089c4150226466c25a54638e2a1bd266cc7f1067e0c8466c52018756480232bc6570e49518625a84eb09a5515e1c6837aa8ab0eac964544d87724efaa25c0031411272600189c89407000c50154478fe650f60b59346a86300b400e812ea82f145c06353f789fe3c9a9fac1c707b54fce29b8030a7df0bac1ef5237a46e1c92436c85910d94fae3818722a79b105c25a53bb883652729dac3030d9d4eb627f86be856717f437f82b2a72346fc968536989ee0b8c9b453898e2619627edc68b1fb54da6147802f09693ce637f8f3920394d462c78deea6871bbc3748574a62710ac84a52ffa3a61c9a97ec5130be54b9628985eca58f50c425a52c590c221bc35f52a98e1a193a952d1bb0685195e32b8886a54314e437a529f8a72050c9b54a75823e29d293ad39107bd496e92d8722a4e71464916526988a23b6291fc021017a0a3a915c0c103c9487e9a391cb2491485e2fe92c6a41b10e431d520186160b028fcc705271147c6215862ca35f1f9419f4ff59fea457a119c431046618b28b8c515228b10ac24a51419096218a89ec1b1018d44ee21884d2a2671fcc8ad512980062522888c2290c5d442e11486289213000c48442df84020b7c14751098906194a87cc0b1015e0a3c0158176a1d31c2c3a250e7890209b2872c30d0581438e42f901c8adb1b7419f40df81ae037a0b6c2c902d9104e2b68412a1a308ac9624757834e1d5a867c10324e521fe067887ea16706f49d64a3f8e0228fa453c4ff114d205e0328816a0fb41f485942a98e6a0aa285fc0d1012542ee16d93eaa16f1a04954412382ba048a850c1b30291427e17393baa13b0e4c9b44869819621a27bcc6791ef109f60de827c84630ebc118508385be45c2829c9b9207b02040419346a07313f417180c6a06f13e42b4933292cb084414f495b8e5a46f4328864f09f215a499982590c55252e9a2821126a2219a44fc89f12961a1433d895f12ca4d14431881b26f5227e4ad889f0d0225b4344892505e6251c4aa88fb0a263fb60ed8fa58b9217ca44fc07f0106227c4b686830cee19fc492896512be4d1443387cf0539227e44f807d010a01fc041867b12ca3e944548fed0cc64d14332868b12be17dc38993fd0d0e19443278743049e1e8c27c81c3018e431c0718f8a9fdb219c3e7807f01060a7434489249f4b19ec4b280850d1a3e9480e4fe987921dea7edc3b70ef53e96430886f0d813e8e38a87429eb3006401684329e9f03849524f39a6861c9279ac6f10ca93cc630386790c513c9e36293c10e4d001606a80049e331bcc1c04ef387d24f32778c293240d1d3627b82e30cd61ae2002c0050e993b6638a85350bae15d274fc5d727053a6e88491170cba433251fc5850a56158a158c0e305620c72453c46d206d21464538f5d10a23d7a453c8a71fb515ce38e8573070109f6089827c913707a4168823e908f012c0f34827837a04c2406c61100611e9620392ce8f4708048d7476da6260f4a3a5c10b247d1ca633d8613095619b2222c3b3298507e60fc82548437)) (q (ReplayFast.packedGroup 6 0xbacb3f966507f20eb45b9567f9a6634c46839161111a1d8444387dd19da59fc8ae8c012d1e1fc466d568f822e4e3c5b9568d932a264c97a889905d256ac0dd92a11a255a2e025807a90031afc9e091608d331e244008698a70b0ebc9c256898e261adc3a15687a65a1d1ab42c67f2d0756543f756818c4e537c213567f9a6231a437d915d180259f61d79168acf70ebc39b567986660d42b39c5d30be559b607792409a5759ccb368d2b2cef1d14b3ac1b5256559c637d9168a9230bccaae9490acdf0774b324d2bacde34c469596710e8e59ce2e48d12ace326544c986a70d524d245b9566f8e1634ccb368ced0dfa1b840e387231122202c40e8c010d121cdc1d98b72acc74d4c3914d2b876e1c2c699966d19da1c4c6958715038e598c9a991da87bb0bcc1ee566d83b62dca9acc6a726b159ae25285b2acd359943a1874507ee0fd4b33c2dd27cd59961e683cb018d598e2c28d06926b181449a56619fc23d040a9902cacbf015402c8190acbb19bc8418658acb7021c04684d0acb3022404685b8acaf41f47af5655a6fa4c1c2655653828618e2b13c1430af6589c2bc56518e3609440a18380ac33583cb0c564f87720f62352c3070d4a1b42b26c6eb0dda0452b25c67f086254aab24c71b04a254120b6c0cf02d9591e0ae81511e19591637886e906fd192632486f4ac870eb40ed81988bab16cc2dc85d5037a031aa90c71b0ca9182ea908d208447182c1118628a45702c49155641836205eab1fc199032a0414441563d80b204bab1dc33702f558e60da8190aaaf1c74aab54198bfa506214dc277053551b62c2858f1b154a862e293829f7f3efc78f946d1df543164f28660a12f0a4c1ec509185264b427e0c71925413e4686590db052a3e627c4c08d1f813e067c090c51f220a5c84b4f819f020a4c14c8f889f033e0414a9090ac6f583c9bc55478dd6551aafdc1732bf54de629a9378ac6b16a4847563384ee0e820dcc1b9029142fe02d86268083010485f563183f60a32b17c1b90216051ab16c1bb02f53f0620480309e033c847e08f0102ae3ec209fc0f7027d3c867908f1502ba401a790c15102a63c82b15c38106fa06fc0a447df8fbe0cf2b14c06b0061589e27c845aac4b0cbc9bc56238952132ab10c1710b69587e42c8660ac3b0e04b0dc10f0de9586638e92a0ac2f19cc3508286ac2b18a437886090c160d54b09c1250061584619883330061583e19a83370061583678b855d1ead0e7e86b911f073e418aafbc1730b713696afb8da4ac171c7429c83370de9582605184ceac0f1bcc1be560582e216e2b01c14526d5580608381090de957fe05980c303c957f619b837ca217181c33e910a81334d240638099146957ee29e85b4abf319f48d155f78b0a164c57155f58b0a164c58055f390d61952af8c5fb042245bc36b892a961316142c98b0895ff2bfc2c885871bb5389659885871c4936966d2858715e156feadf84ceabdf163c2c98a90abdb163c2c98afaa41b009490655eb8b0a164c54955e98b1e16146eb55e789721cda57fcaff0b062c32af2c42d099930ee61d8587153d40ee81d833ca5e315ec9788574abc733b4576813b1b415786001892eabbf09d424e8664abbb316c1088cc6abb7082413455d984920e02aebc5ed0bea17449a455d5880e1172ae9c5fb0cbd49be27b926eaba309c49eb826aab9f147c24c55cdab3a0d3aae5c52b1b31572620d83ecab8f173ca0a55c58b2e5002906c017025e3dca779c5cf1de64bd27fcc68d241920be08f882e9de716647fc85f103b23bcaae1c5f12b83144c2d255bf89ea48b2adec5bd23dd56ee38695b98b3a46f2adbc63706c156d68f9938cab671674a3955b1a6b61d02ad7d5ab149956b62898498ab57146c28580c6ab5317f433055a78836125aa7ad4f50c39569638c86f5101b183c406553f8c2254fa7bbc2111eed568e297861cab4314aca604fb58d0214547da491d923a4f2294cc3212531567e380870319fd567610f822b0061566e38d82510c1e112c32a55998d02134a9d0c53727411df63be8502ab2f183c0185581ab02455aacac6a3282a1b3496d86ca8a5f214c29755938bbe1d02ac7c22b06a95346ac787268f4f0b143d351e581ba1af416591e4a9831c0ca684f77a98215242a58f768a470c6429186d0ab231c84ac7d16d283d56362c985851605562e24e933aa9f30cfca7c8560aabb215c427880b10de0f64aae86c0ab13027c0cc55878276162c21c9042a4df0234937481f8642047c19f47538ea6138c40f849eab0b0e64828558393124dca94cc21125314a962fd8660853f0844952829eab03507c3e78856aaff0844495557d85e64574abdd56707b155e62ed84a50b6d55de2ef844d0af955d627b84150969505e2849416aae7047c108882eaae30e5c522556f84c61252ab6c193032a55ae028812eaaa7554c6e8858715ed55a62de8560aacf1d844045549822e5522ab2c439228d256e302895aaac73e8c2f18746aac3043c0a5555f8e261d0aaaec68b076e4702aadc53728c5478624e91e0aab308b431555578a6e1bd2aaac49d0836132aaa9c5830b222c0a11ac127046a0d52aa8c48d04dd553e2de83b721d1553617986c0aa971bac2dc554988361d8aaa3c5352a095516446885d0c7954ee302953aaa871a9c28886caaa631c64a98554188a2) (q (ReplayFast.packedGroup 6 0x1a2c82c4107ac6e2c6ca398b230d122a5c0838aad11030844a4a41078d121cd4b1b871311b60d2c083825126060cbc440838106fa08ac0df90cf0291041ea398b232c6e2c6c33d8b1f0bf61a2439a871315821c0cb428a97163e0d5c1a78ad5020e1bcc1988277051a435cac6952708a24bc2acbd637163619eca688b1e9103094439a87312e1e0cbc401821f04560e04081959711015cc6306947188a21aaca38572f8b025634a398b22ae571a041a588db2d055a16104916eac6f181434286270f020824218842926260d2c46d968516421be4b93822d152e2ab4b1b8b232b0a52245738ac105e65cac966563791b60d2ca93919b15822c3cb1b9648ae5b1aac7f4572b87722b52b94d3eb15815c9e11486870c51256e4ad94acac9f0cbc560964f15a95866b0c8030accf13f4b3357258d5652b2b91c7150bc21d12b90c39b04d55c7e38986ab0ca1307660e8dc504ee3502b8ec6f909923f9ab8dc0d5058a07ac01c829305ee1f4c10a57198e6a0652b8bd4ad25b647028b8c42b22e2098c3175715a6f6163ca7052558eea4952b89c6850c5d5c4608281090b695c3e1c49302ae1b1464265570b81160b8cb3657099c42161c596424585a20912b83c4a90831581e3759606a0bb020c040905cae0b032c03a47898342036c3c457038d7213f43a2570185c60a3a276c4ed08bd5bfe8ad83b90ecd5bf6b328744adf717b407785f094af26cc362497594ae24fc1088974a8df51bc0b0815720593cde79b816102ae408279bcf371e195be63cd816e9e6f056479b56f781f605bab7ac3ad03295bce1018286ade306ec98d45039052140a7f9cff30aba3faab77c20323655bb620284df08815bae19283a298232fb43f88c10add306f40bb56a783820532b23d6a72c8e3be2b73d46b1159189631296d081530b2c05447bf83d60a4c3df56e5805e00b419c840aa1e3020c162829323cd42ae855835f21e15b8e1d9867d259106e6a8881b30325042e08581b8adc3012c09756df81ce079240ac14d029602bc00c807a802313cc2078460801b2054220800d002221f2b52c6792d49205e031806506cd1dce40b8772adbb1cd436956db8b9216d2b6cc10302955b5e0df814cadab047ca2e54f5a2c617baa4ad4950daa53d2a4ad4950e4549ae06a926b00e95b4e17381f8ada3016c11b46a58d4a0f4ab67c22d0c0a0d3c39a8628ad9b183c22a8654ad9758bc2bf56c98de61bb42bc56c78b262a5a61dd5eb18755b1633d92c89313262430d469fa8fa1a7c336523b8a3a48eab5bc3a92d6d5b0e1d4822d2d6d5b0625985b2ad7f1f9492456bd8a7215eab5dc20f24915ae61c38802ad6f0e1c98156b581ba136c8f356918bf6214c42f96910c394b16962865e9f13016c7c456b38bae4ca2b58c637220d00161638004ad5f06c40bb526d80c249b2b56c4df080a10fab55c0f9033a05ba102c28b050e081433656a987ca1cdab53c15d02ae3eaab52c6070cdd5a8e34e86ccad275a4c40256978d3a19baaedc2eb2bb5474e381969723a55a862d18f00aa730edca9c569f846e09b2842c0d500e9401e037806b200e1574842569d8e024762b4dc01f002a04bab4cc70b13cd5a5e104826cad2b08f431e5073a8b20f627a1d02f20e63d0a0a0c4e703d20502b49c7f32065410e05f80bd0cfa1a0c35c503386460e8a80ac52b0abd403643d87e906cd3ec620d84ff0925288e2349130942310ec21e875086970d2c5088a2314931c54037806b0a6a29227b7c3b106a929262eb857e93af145424c49b3a7821c8a4acc71b0712511248bc6070cf254921a5c34b122e275ca298a4911ae458444387dd071a0e244ac80ad017607941a580691e461fc44d94f2382a6054479149d7a8a62924380806d00d601a4138837b05d60edca1f94d713ad3c8638b94449e2b01b403586f10dd20e024c3c3230eb9245e46b813b130d224e01c80de8697514c1a585530b450e0e06b80db02cd0d6e26c80de8697514c524806f00d60d2c821855307050d2eb498003202a514c524870100d601a446b858d1e2a0d6c8038f0101a6224c1c9834b13ae40348b081c90072221403a88350ed220fc295856109ca170a449c06b00d2514c52488d70b1a4054b49835b1e421c044ac91d7064626ca1adc06b11ae02ec05681e507d207841ea8393071a0fcc8198959130e40841ad82d11126047c7d84893838e045c0c481631ede1e544498916ad27514c524855300d60e0c816501580d601b4a298a490aa6235c2c685a320294e9e9d380749dff01bc034855d02ae3bfa1b1c32507720d8ab48d2a5041209d415c568d80de01a48b8567f80de01b4035871b2a421bc41c25629883613fc24a52738d0249caa41c203051d1ee60f487b911354c960519324846b0ec411a42338d1208ca9b4c66b26d149d63439110a3d319ec8f442238d0e088a83dc0cb20f54716031948292b71c344ad48818e3a58741c095572c51050631b8881028134c693a87f09a570c4418080c6932734ac4c98fa51a2533b63078458932759fc38589932d1a2656385874105d243a24c9c5191a6259fc4c989952b56174c8e28ced21d20edc27f957d18022dccb47c68907664b22b46c5e523794716b3f870b0a36142c4ca89932cca43a42f291c4acff2b1cb468d070a3234c428d850b09fe34ac4ca89931a66458444687610d8a) (ReplayFast.packedGroup 6 0x5e46bb18a32af1f09dc17996fe926b1a1449a51bfa2be46fc8ad49159f1e2452bc6c59311c923862c988e0af17005c013830f046d52be34094aeaf13089418e4fc7852e0a547e351798d1245e2a1bc08d011650dabc3c6ed0de2193ab0fc29b04ee587c3e3578584ee5bfaa09c0870116504abc1c3ab0e5d4a4e34292930856596a4e3c277138d5e063428628aeff1a143c0577d84be1952bbac8fd2ee95dee185872eaef302dc05a872f07a53cd63768f34aeef145421957738e365dcabbac72f26830eac9a0577384a21954378837c91fb0e3447e5771811a021c28984ce94b31a1452c54758e6a51d2bb7c5150e6a45c621584d30c5e486c85b459b8c0a1824342859b216e11848b8576d805e00b419c576b8d064b2291fc3ad1f6d46be9b993d110ae1b5c8d74813857e0b0491f8812aed300b429d96e98b725ba42d954e1a9c24dcabb3c4a50b8e16cabb2c689060234acad584a5099d5d8e045808d241d5d861d7822505715d562eb92aea4c739fcbaa8ee690d3498c434575f893a574aba2c46d08e65d12baec59726215d6e253866caeb31bdc2d2548d8dc61b84228948caeaf1cc43695745ae8a3b82baac46d1dc15d4e37d88c1023e2502765c0d701aa3b2aba8d2790ca1090e0f48242a44f1c0c9138d82ae9f1b6c19e574d81ba0bdaba5c30f216d5d260ed85f0a3e747cc30d5747a5ea226498893fb07960f34b3657459db6016cb27574388ea3b6aba0c4d701bd5cfe26d80deae6f4cdc269572b8bd21262b94d3591131598e3819662ae3f177c9825717809e45f2b27c6f922f958de1c6837cabe301dc216849aab2f1b8437281b7036615e258ec5931639525e08f8b609643164c5904307860e1aa436653c581360662653d6670d952c36653811f16192c162c98b04a7232cb408f8cc68153037405452438e360e12899c32315ab09dc1d348d98cfa183433746998cee1a7434c86ca91ab19fca6c8699ae2e1b32221d0b120620d7c87b43bf8bfa1a349e241078c1a1aac3374101ae6e2c8c080972b164258dc58d87130c62110c58f860d0d560efc54b810715ce1a641d7874307360dc4b8f4107963e1aac08097371646041c306866f04ea2b54389838d07261d0c55683b727225ca234cc443163e1aac318963716365cac59081012e6e2c8c083860d0cde09d41df8a9715aa0f5446a83890d322b04899880491ab110c58f81012e6e18341cd82512e3d1a661c48225158241643819242877f235446c8881155a0e241c98ac115ce1c0c1798723111a22443b0880b103a457436083d90342036c26e83bf0d3141661dc915b07b209d4a4b4443ac6e2c6cb9b8b23020241641c6839308862ab282cd63716365cdc5918101020e5cfc1c48251155a57c454b964f0e661b8c56a973716461c4c32890590fc2565ab9fcae716462b041cd87030df61c8c39b8887075e1fcc54b973d9d262b52b9cd58529121c4cb9c573b8386178ab9bd58529121c4cb9b8b1f2e73183435597252e3e1d0c12792deae6f04041cb8aad29122b04083963716360c84abf8a970dee593e39b83b314f941663b0972b1642041cb1b8b1b0d161aac3608b1f11b70bacb4845ab85e65572080d73902022c7c46d8aad20b216ac5605303ac0200c22d5c60d0df61c4c19786f5020e1aac99787410b562c3a82cc8db155a041c0808b1f0d56183433797370e0609d439188870fe6456c56a48db82022c7c355860d020e19bc13a871311b62b04b948321110e1fcc56a90590741236e0808b1f0ee70944355860d2e75110e2fd8ac12e521c0c1908772820358dc58d85fb15aa0404556832308862b04b9487030ee7221426ad3d10a8a1d72221c101155a2b549818a972c6e2c6c2fd972b16421c4c31888db06b2593c30e8209041a0944b978ae70ee65cf41c0837d076e0f3c9bd8af704d642c4175830d29ae4bec38084d5089e110c883573d8bf6094430e82090de2194434586c105d609aa3b9c86f10e21f744448772ae771c4c328572f87560f249a0564f82022ab456a885710a61f94acbc88d0ee71fc4201c54b0e4d04069818a9702022b04197938482034c0c54b83af0df62b54b1b8b1b0bf6041c318959710a64dcc30e8209008e0d3c08091a315cd0406192870307721c8c443888511221fcc43d87e71016456cb75840306c6593c16281ef02021dcaacbc703111a1c8a981d5972c6e2c6c2fd8ad504ee1524b9d86d70e061c045608b032e5e213430e820904222ab498183b114f95cbe918972eae77106cb1b8b1b0bf65cac59081070e425644443888d042221843b08aad0cca127426584ff22ba5cde9b38ae6ae5f09dc1d3816b1d3e2c3aacbd63716364dcc429888d109a21642fd8ad504ee199424e8b0f2d662c0cb978556904f16e441385b2820f041c3448a970cf62c7c39a963716361c4c2c097372e762ab4b9e8b232b2e0824981834f15822b5418f870304ee1c8444387f310c20e84b4292a4ae7b5cdc522573bae6e16043448a972c6e2c6c10895972e73291459157378b021a2454b867b163e58dc58d9737155a55fc1918ad4ae6f5cdc1cb8b22ae6f1a2454b972b16421c4c393888d11221d84405839315ce5cce1799732820f1a2454b972b164258dc58d871328e62c8c0838881155a0e241c98ac115ce1c0cb9ac2f30e462234448876110165cce36083d92d0b))))) (q (q (q (ReplayFast.packedGroup 6 0x3816b4094df1376109ca95433f8dfe283c71487031a1a1c04702833f1456377470494298b2a0402704ca0f0e0238143818d0d0dfe38a419f95071c4e28ac6ee86d50e4e221c427841f0c35283e380833f1132283c64e870319fe1bf437f8e090e82174c1288389065e0e040a48103272a2eaa507c33f11321c0437f8e090e0633fca838e070dfa1d0c3a085d30ba20f3c507536d861a09b2507ca0f141a220461780991755493e1d9819294571144512c2510ca526b639381630f2e223a2bac3af26d90cfe34597e314561adc35a86a32fba15d471589ad144a1c0c686834b0dae1b541e883c9018e369c92782eb05e630f4be18e27013a371c654892b04120adc13a866110be0cfa927c7031a1a0f246d383b72af61b024d6d7e314561a8cbee85751c561c0c686868b0daa26b492786c110de21843308d6304ee30f49cec6892fb5493e37e8dc7187a388c1798da69b8f0ebc112970e935b28ac35b97e30d465f742ba8a2506961ad43808e052e46031c715868b0dae32a46e38da7249e1afc36084ff05d60bcc61e809d2f86389c4d693698d120adc9b484cea49f1b5c3b0833e9b8f32a43808e052e461b5c6e3833e9c470ea419796b7070e493c1fa4dc7944a0d2c06386d510be198413a8d6304ee4e7461e44038b26040219fc88d0fc2100c19f49ad841224aa43bc409096915d638186fd10ee26b4acf8cf30b9e4bd422885970afa15d40df8539028d26b635b86b510ee26b46e385cf25ea0edc1e88e2315ea27d44f985932b5e2702711c6fd08a2165c2be908f06f24f1a6e3c68b0d6e1ad443b89ad0e0228345078e0b1b9e371c39f83d1018e458c6ab94290b025bea6e3c701141e283437e86d50e8a174c06395f50e4e22343b086c105d60bcc61782512f8601e470389d584da0824ad149ad8e021c0c4d687030b9e4bd46e3930b07a22754a178d8c9b8f4bd42e78985130233cc6728597079a59bca7a4a3187924bd243bc6b50d6e1c043818877146628c47058d130b9e4bd498583d1076e36b42c78727138222440e3880b0be62efc1ec8e2305e6310a43bc6b50d6e1c0c43b95670b9e4bd4b948985130233941e68dc6ae534bd42e7930b07a227544e9972912362e3ab94c9d313aa56aaab3c8770d6a1adc3808703135b33fc5068a0f1b320f2498585d3018e26b40ee83fb07ee03c407194e58e6a372a517c277219926b63808703071a33fa43bc6b70e0221dc4d692f51aad26b63808d570e7e0edc4d685ed145e17ca1eec2f307ba559c36049ad8e061a2c27f86bf10e2222466a89ad13620f44b3694e490ef1adc34587010e061bf4b9484ff0d7e21c443b888910165f94bf3934b29cb53949fd57e799fe283450783d12b555f963a292f50ba6283450795aaae531ad435b868b0e025ca42e785d3141a283c06394290b2a2c02a14c7010daa1c9c44388610cbe198424e8277285230bab94c6fd0e8a17b42f983b7145f1604bf04a2bafc61c0437f8703145e34447148e090b9e4bd498583b705d236ac51586b909e25ca46f0858f0be65f860e389c0ae534bd41e885cf285d28ae37f87031a221c0470485cf25ea0f445158a2f2e521494bf057e38e021bfc38186ab0d661ac45178d111c5228ac70485cf25ea0f44063851b2fc317cc0ec8bbcafbb266c71656038bc2580aa52c11f16bd4f9608f8b54a127164cbee4f93811a01b417394a49f17023427a93e49f07424c7c98f8305263e2abefc73507e95f762c38e14acc3144c2694f3fa0563f7c0a98f3ea8df5634591415f875a06620aad66102aa3eb40af8f0e82ab056c0aa8efa9ed30eb47b44f559e9a11cc7aa490b859a242a78fd46f1e3d5f6e37d967aafb31a3435f57d78d0e18b2beac68b2d495f4e33e866cafa309dc66b57cf8bf65302be6c3212daa221c8b057cb895a4bb2072c0a5016203948d68288af93132c26897c781ca0292b04c6892c115f1637886e906f9587e34685fd2c3d5f0e34382290f014fa617493e88f7304b47df40f781ee0d7c3dc5099875a0fe2849d093218e0a5c84c509385320a548495639837658e2be0c2dd0d8e0c72b5cc3a92d715efe34484d2af7b548c7f052f3807611cc84351f5a5e6421a121c243007247d2958c4d908ca4ac2920c6070c591dfe07892408017002c3bf57bb86be08fa39cc7390de91936322864d0de9192633d932e8c87190c32457b98e821ba4336521589ba0b5490a524185ba4902039c0d302c201cabdbc01d00f55ed623292d6af6715bc2d257b189f61182b0dc10d2c3547d68fa8074a74701a407480c68817102c9d157af83820522843c0d700e90bee14982fa9217020c843400b8002002c48557ad876646ca941d2830afd44b60639359260a13bc3674f5b86321b4c07582729e9b3d6c7a6846d22593d6e23284691eb5548ea939522af570d3c4018057025541c6341830f2ec1400e0fc82729e3f41c478f815b20055ea60d885b4ad8f5b1c62857a78a6a2972bd2c1452f471c742bc4b3394da047c59957a18dee17cc2d4579f8ba24c12bceceef1dc218dc760564f80aa593a5adca81023e2d6a83bcc6317f6084468c506da01241dc836579b88d24202bccc0eb2d155e5e19196d4af2b4d9c1d6812c9e7b11b479e529d80b24a7234cc67728e63f4c34e8699295a1b2c2f29452af1302dc055826f2f1209c2bc9c25104e1) (ReplayFast.packedGroup 6 0x8741138030adf75bec0ef85f0b07b0ecc1d5983d0b9e5bec2f881df308306d4b91583f81c2077ac1ed83b07660ebc5aa83af0b320eccc1d8bc314f62df419f93e523b160ee1d983ab3055525ea4b8a86b06b0454406583187725baac15c5d71d3e1c543a2841730695dbe7e18f2320115d5629a98308c830c8c49544178e3a14d439985d72eaa3a7c3a2982b079e0f44c1c85b309ee4c9c20b866902ee4dac01584130c82185cbb786b8b06360c42d958398a6a175c74f8715264e15e2c1bc25f070960d60dd8ef6859f0b4416790a4b06314d49c193270aed60ae29a85d71d3e1c543a29463305306ec9915825af824b9ac10d2a10b8a5abc2f957c18ad65eee993938286d3177c1b457b58de21bb4379820305be5c04328576b8d564ebabb4c0ef30615cbe16897baae3f12a4bb45509875a542297cc1b725f11a7e33b869ea8cf1bbca334a2d8d0a28b2891d1230fdd05b60d3816ca933137ca4c570d8dc65daa4d9c68913655c1626c97b4ad9b03c4be0527b810e49eab4bc6812e1918961c6972e83ff07fc3125625806a5c12b0ec7192d99585e33b9696a5d719e497556158e2a5c7aacac3b12c29175629a85d4aa8f0cdcb0e54eb8cee585a8f2c4dd23c90b4e37f82d2a413033c90454678a76551a891d44f2b29433e00c90cea2431becb124affb0122bfa7aac68728cd3d4e19a94ea822716c408947a5a32e1e942674f4da00609c27a5c1fb23650f8e1f187369e331bac78c4f499e923d34237846b08ce3d2a7a4cf551e9211d42388f529e93448423b8f489eab3d54891576b8dd21bc4acf57478d0a144cb8ec42b09955aa6a0a97e50fdd542e17786930d8151ee3459506a7870bac27f86c4a7170ee4634534b8e1e175c74f90e90e964b9a960c3b7238d497e1c697eca47b04ec4d64ccba4be58b2664c31503ae0ff2661c1fb2e0132fe2ed930499731c343c08259288132be3e682a09947126c9608498992f05ac2dc4c8987665daa0fbc1f7197131e621c914a98d30c948e34b5d849a094435c41f7b04a07da559d3c30e4526ce215911092cf0944a2b49638e1a18143c0950b2a091dde3d6877692c31c348de483b827204d43a847ed8df251ea0fbc9b30b0260ac664896112c6259c5ae8ccb0b3a43a44ca8599192e2acc1db8ca30a5632bcad5819b07a20f346348c8918f21c2409d832506ca1fa43f687eb0fe621ec41d880722b607dc2b191b107b20b1421b82f3247932be4d98b5d1996166465194ad0d16167464b90e90be632bc5ae8ccb132a258c4b39828995f1bdc05997a32a3a330c3828439195e32fc2fc841f30424e2c30d4caf836a1a14b5484cb099e5c740ef4b5da69613fc2f98b5d19464bd465783b7038e26cc2c0896312ce59bc4e08c88995f28746574b5da69613fc2f98ab32e8e26cc23181c70b024584442888f106a1e5c5ae8c89306e31a409d9834b06f1c5c3a283b7138160d651f816302ce1364c19c11d01bd2d760ed8b5cae8f26cc2a9871f0b494d2e4d9934b18d21c5c3a0868b305633242c088950e4d4d2e4d9934b0d1660ac6648581112a457a9a5c9b30b021d1c44c93fd1986476c44287e71566328c1db91c7064a31e24d9d82b12c6259cb7d85f10bda13fc4d98c8926165d1c0ea8ab318d2328c09d934b076e0f2cc18916318f252b464b832519961654a04534b999243a43a38ccb0d1620024d9c5ed09fe60ac4d985ed0be25bec4b1896730624d2ca568ccaa697259c4b196fb0be217b4c1887410dfa496c9a5583189e24fa29a5d34b0be126ce66490e90e8a1d1c66586fd0d1626cac17d2f527d22262c15d82b304a52f428c868112c6259c5ae81d903a64d64ad887470d9e1c5c9d5483d8ac6059c3cc883cb05760ac5ae582d82d64a82c15d82503b652f2c14c91b16b9609e1b1886522b560962e48caeb047038cadf58218bf218ea89fc09d2b7d3d567aa913eb03f1724a5654b5842251da065c07f00c2032ca5a581d8bba16dc2d981bb0dd61d22c0dc0c70bb6606698d85b6b02f605c06385dd2df9605e2ed98158d621d02c09c5d92c41604638b962ab01f043419c580dae020adac05c5a30a3e1692a42c42b2909209e25688270a7a04ac02c805123d160262c785930b0a2bca653cca70da548f6041923cb00f0164219580581da0792c01c57b02064bc2c00c32306815ffe13497fd85ca0952711c3c91c455fb6bf68744a9ff1d84a7f52418cf24902bfdc32510f55e9e2eb97a6ae9f1bfc4d9c9b30d7d1876108884f0fba5d3c30e57f9af961bbc9af57f7a54a3eec43157f586124262bf9c31507f9073e0cf81ce9ec3055c7b057f18ad65a9a81dd58529125f9432946df8bf21c1436f40e5864640ea029c6072f961a1492091e903f6014c15580e4afdf5994b919358af471c4c2e893cf8d6a1d02847c42b2e2541e6bd1908f02864f3a424c705106a212483c57ed87ee0fd4b33874290ef13d443b57eb87624b22bf4d30f08b15f9e00d802b02555f9617292dea5c702c497157e3805600bc52c8432afbb049c092880cae53016496952b380aa4b4a77cc7130e893bde95987449deb3bdc77c82931de95a0613b951aa7e704249f955f58cc2503c1d055af8666052aacfd30f08b9559e2e59620a93f19eca4f552b8dc2499aa7ac02f050e0a341718728a5d312b4974542f937618aa704c69d0e85)) (q (ReplayFast.packedGroup 6 0x276e1a5944b000601bc0358069119e3c7c2c985a513b6221c3f989f32542171429a816b134e4dacc18897a93b7000c8af8f2112f527264bc969b139125e6522944b004602ec05688cf03be071c001859313b625ec8af8979112244a440586fb07622774af0881d25b228124eec3b12ce1276e036806b06f63c541db800300de01b41ed88071112548439286ff1401272603580691f7e233a4bcc7030e4a221c3ee806d00d20c8419e95db246d1e0e2fc852b0e0a107c8f940239392008c3c18a4513cd1e0e3c189e312f2277401180bd015a01bc036806913c209c410482eb063a08a44ed938d10a6213c446886f23b61b142c0940c92f31e0c4f1802300de01b403580690ca63cd4345827105d629144f39441298a25e2a20c70315651e0e3c1944f13b9278601189d380da01a413749cb8d065f6a4d1c06f00da4f523c1c783004601bc0369116928b0edc46448a38bf255123c1c783004601bc036806b114625e41bd8f1913a6251434e873f134627849b5832313964e2629582b29f3f14ac7cf49d3804601ac036837b0e765112451c9c908c6008c451806f00da01ac034805f13a61cfc13886c7271208f488a910f220e40c47a281ad0aba139406b8006a71301b485849d380462326036806b08851e0e4f380232d321cb2011c9c90046278ca2789dd0f06272403780691192276c4e995c90929274e011986b13c5232601189e32d1a2722011c02313a617241a540bf8a260d2a011c0bf277a272c011855980de01ac8a991490ab2413205fc9c9135a279c46480be935b1674a2948c98b02008c3808557110a20d4464852b0ac204ec4bc83891346251408f969c920f173c9de40239392008c3c1c9e70e1656e41a5436b80de01b430686ab2711008e01189dd0e2616f4037806d00d2194ca2086550d16276c2fb878313961c048b7945b1565008e2de86ff0e4622143f3883500461a2c1a588990e821d1c4e58717076e25e4464813b2b6e28fa011c023017f61c44e540238b0a154c31886bb017a02fcc3986b90dfe1c8c446885d110e1fcc2de8023003e0d2c46489070aba04ec31d89790bee1b6c2fc871713b6268c3a286f90cf20edc1b586f5074209d433984ad0a7d241e48389c90a2601c42f99403038e251408f89acb0e716f403588c9069622643a089cb0e2e25e409d904eb0e329244e9586f892a61b620d8550b0d714544e456f38e021c0c4be4a238e12376a453c8a71eba288c8a14f3d8cda19cc17196f2914f229c79e8f56b0d31aac4ad5867afe25b5c874586588564ecac31c209211d61861e89722afdf5fbcb328fa2a27b161461850d1805a007c5bb90d12e1d436672382771add3e5e044913c815313740544f8da1b23e5c06e8f8ca1b3033c06890d8b0bf5dfc2194465a26a451c232914eac330f5c86e55578d064ab2909c401242551beaab9618a127424ca375023a01240d41eb9022a427019c2739212b0bb1bd4c2dc53d0a7600c2c1ac6ef306961663449660a1a7020c04290d28a0b137435e8504b0af03b41f5831cb0a717d40db85ecb0a31d142f897690bd95c16391888710c22acc14986608f7f1bfc34694ab077e5324559888d0f7e1d8406e86be877f1bfc1df4a878c0e2a1a13fc5250d9d07be0f782cd04fd4cc6b068f62a63b5c14998931ca073022c81c57d7815e030c29356b18dfe5382b33d7af07094c0e034804b260517660ba85d92705588e29a8578a22f445cb5890b0a94b52945425475a8ea2b2c2c28abca8eb161c2c98d0a9f8f3f1c7b3536f8b8e16da871c7432cce1d125dbc4252c45038e28c86d3099e038c10d4b7787124e52156c6ed0de2194210dc4cf0436132a029c3b300a62f3428c947500a70eccb648bb70a560ebc5ef80531752160c15686d521c62ddc5ea50e3883e186c42a8831292e15425bbc3b32d922edc156870530a10ab61d98bcd07660ab45e14a8784525f5a156c3b317be014c5d496c9176e14ac1d78b6117120c8c1568bd5083e47cc2fc8bd9076617dc2fd8bdd0fb31aaca4f42ad8766247c49187d90bee0ab4c298bdc855b08cc1d9971f0e6a0ab425697cb099e0a0c14080312b5614f40ba935e8fb30eccb648bb717be014c5d4852b075e2d845c483230e6a1f6442e8a8717ba181c25682a90c512a1e5ef8ff930a11f8e27f8fa480a70eac1d996c9176e14ac1d78b6117120c8c5e68bc316ee1f8c5ea842b26266164ba3805317b21f6424e90e317b91f8e1d583af07665b245db8b8916ee144c2958b610646525c54385870fe21f6c3f1875d106217ec2a8936f17b92dde2898b6106462e643848b771f4a615c0e38a87274b5b549d2585987664c4c5ec842b0bfa2f740298bc2b0af0edcc2ac7170b921d12c29c5fb0bfa2f54c28d7c317b1613e1e79688ad2705acb4942078c2a081a315c7350c5544461c88b6a8c570c3c1148f310d9a1cd4114911126ee088cc2442b5837a05e2156c2ad056a18ac25f92ecb09b1c54203836908b560f61ef9237100a517636b945cb0771aac9975693ad260f6ab64d6c930760ecc5dc56c9875660f42c096c9308d612e114830f2a661b341118f3126ee6126262980cb08f1c542e787452cea4feac22c3b92cc55e9604382b6ad931c74c1e858107660eac2e785ed0be25bec0618145036a5e942be96c9070a14dc128851308b5610e357932e844f) (q (ReplayFast.packedGroup 6 0x3e05f89ad01fe003c1a5824302b603fc05f85810b3a287c48f88050c3215642c3802300da01a400f801500420e6c097967f076e0f6c1ec81c705d64e3cb4f45598a5623c441b80bb12b22674384813b0ac21c4c2de8ef68487056c036806f01fe3cd405f858100d2213c416834b0b3a23c450f852b0a26125420d93c90aa2082408b811f12e23dbc48f415b939202fa07fc0ff017e513c036806f00061c4c32a85f72886056c4fe89c91425056e2c0824300da01bc329868b02b6286c2cb8a4682b71c9c443888d109e1d840ad4243800627ac52489f281ff02fc2c0800300de01b40348557111a1d84329868b01fe513c3898a05288619544fe85f70d820bac4ea40ff80da01bc329868b0b0e02fc2c085571122202c4468761110e1f74427944f0e26510c32a85f701fe0edc7968243041215640ad89bf071249244b54559936e0e24924895c8487008c036806920e5056e03780690c3658a435f40ff80da01bc389944f0ca61a2c2c385810046155c44687610e3e01a4b3f839b01fe23b436082f305d64f2c45940ff8b02155c44288350e02154c38f85a30e8a16f42e4852b0ac204ec4c040bf925e03fc001806f00da01ac03480bf0ca61a2c1b587132886195431c898902b612644678a0513d6280c4fe858d0e02564482590c31ebe2acc09d80d50485056e4c4806f00d601b405f892f0e26195431c836b2886194c345800300d213fc4d1815b0ab220044f58a191426125c35f841b2b05200603780690e02200446788e711ba538c24b480189fe20022acc003017602b450288ed1436275c2c69225200d056e4d180bf0e2601bc035806d0caa18e42ac806b00d2454c826815b1ec515662ac88d093af071c2f8834a934713fc4c4806f00d601b405f892f0e26195431c836b0ca61a2c79a800300d21cfc9218a0113ae281424b841b1345275e037806b00da195431c8f3524865bcc329868b000601a44eb89db2b4e27aa500d6f314c2275c50c49a380de01ac03680bf125e1c4c32a863913123cd492196f313b64f444d149db80de01ac03686550c723cd492196f32886194c34589d727a2284a4ebc585112a1c924c4c34b28e601a403780032b5a282249dc22d1e6102fe07f8003017e2802497c0ff000601bc034944f13ae280207fd473125e03fc00180bd015a01ac0348a0911e2294c4c4893b0696276c18e91251e6d2626034806f0006282424c84ff092e106c2fc806d131209b4104822512e203944e1498985d60c3c53589890d8924ee52985f900d201bc0018a09093202f4056806d12764c5c136493b94a624ec034806f0006282424c84970836008c104862110ae202c40e851514d524be0378069125e03fca39944a81ff161c00186ff01fe293c4d187231122202c05f88cf13fa3c0413082291e425782780c06d00d23cc41368f0114053c86011806b00d20bcc79b881c817f01bc03480bf09313c061758f0e949f000c1a589db13e61724a5c49db80de01a4ae749a3800601bc0348a05149e24be215849681ff000c03780690bf252ac443884f1346276c49795c901fe125c50249df8772425c8ad40ff817602b403580690b261a04a0180ff03be3c02497d5c90006277c5029129110224bc790949d12113c8628c834a93bf01bc034849693b701bc03488cf13be125a4d1d4ab110e213c0368069271a0824a2c94ab111a1d8437f86c113b61a2c467859313453c3e37f868d156528e61d980a313cf1a2416049e387661a1c96446c38ec213fc36149db80de01a41f68fb114ad25e62e78bb891a71b04346868f2425161e2c38a4511e2161c4bc89db06964bf42e488d293b7161c1a58979004601bc03481c713b624a446885972e564ef24edc06d00d60edc1bd88c107722312494c58526ad0a9e153831c9163034c06a92368e7b4ef42e7834a8b0f25e45228023017601bc0358069003e00542c3812f02aa3efca47922f0bce165c39e8971143e047c7d68fdd0aba3f8a39ec06b00d2005400f812f02aa165c458873d023e3f9239ec06900d6005400f812f1f7e071c036873c916301ac0348015003e04bc79f81550b2e1604231806f0e06457c44388850fba20d440f894d0a5604ec2b090291e1e3eb427298328e7b25044a6837b22c20edc9a945879252161c03580691e3e25e4522806d13b63d0c39e837b139222c239ec58700d201ac4ed8f43017a02ec39e944507a522c62c085a32de617243928a0d110a2604295813b1161276e2c3806b00d23c7c52289db0b4616f497e897893b7161c03580691e3e25e44e4c597069524a61a58587148a25e451c89078a263e922c3ca45017602b40f281df139205f44838587143e4a8451c4587948a241c05d80ad03be27240c4858702763c844ce45878b0e02ec4bc846300de01ac03490291e1e40b47b6922f006a0d6c81549079392045c0e38023120e24a42c987030e4a223c3cb8163027651344d54929817602b40f2897900de01a42cb93bd25f21262483c0bb015a07944bc89290b2e241a494c0bb015a077c4e48189022e07941d881c70df625e4522802300da01ac494837b288a0edc37e859326a924a6b79897d28ea1c942958887112220b440585510836616496c8929103a26624e4c0bb015a077c1d881e500d601a40aa939506a2179c3768ef692f32914011897913b627224f0c35f277d) (ReplayFast.packedGroup 6 0x5122056c7250aae1bfc50a4091800a000406b80bf0b02161c011838913c225f2006c4d9087d00161a58001017e02ec037806d000a48bc2f2879302ae419c048906a800b000400281570f25002e1778f0e800b02fc000800506d6161c001806d003e003404880ad02a6002c8348fb91116224c832400b80da179c8608fcb0312002c7c340ad80da01a478d85e71e5d024605f8001000a03fc2cb802301ae003c2c08587000606b42ae8a150dfe1c944438885105a1f9c01a811f129a0e244be8363135500d62df884324224b5c21f852d0aa10036037806d00d242e4794906702a63f240c48f85001700d406f400580de01b403480050016136426d8f29217a055c2f39066801701bc03680691e5642e40ab84e520d2179c8604005817601bc036922f0bca00140ab906709ca41aa002c06f00da01a479784e51e510006036806b202e035c07f800f017e160400080050696165c50a85570e0214ac4428835147e13942b0400586960004006800b001e008c06b80ff017e16040018597142a155c3808885106a28fc00292368017008c06b80ff001e02fc2c08003039607241a5800b0b2e0b441638a150ebe155a006c00101ae03fc00780bf0b0201bc03580691e2602441a58597142a155c380852b112222143cc883502ca158408b84e50019024606b80ff001e02fc2c080bb015a01ac03481671e0e1e640f288910b2e155c50a400d80d601a4733806f1e2600041b58003004602f40568021038e072c0e4800d12160b441638f0b1e223c34bd692d9054e0662000c06b00d23c5c05f80ff004603f41a581c90396071c2c380d70b021bfc392888d0ec2221c427806f00d6007c0ae800106b600e401d80911f5e222c80540918b2e01ac31a843d0122187c80789310452284a1adc0bf01fe0d2c2cb800300d601d43b587710f5620a41ad850709ca10f450685c92099141e2c3806f00d6007c00a8faf111604bc805833b27d90d6e07f80bf0696165c06b858100461bfc392888d0ec2000c037806b0a26024482084dd2a9a141a048c637087a55345068a1b0a3e3e92000c0bf0b0e035c2c080230dfe1c94448880b0e3e000c035800106b602443008f7100fe41ec93682d107b11806035900e8123161c001835b00ea1dac3ba802300d6007c4458f6704c201fc0488fab05da49b21adc58700d6007c01c80351ece222c7b54001817e035c2c080230dfe1c94448880b110e20b41ad8639000200ec30080bf0b02000c02f80070a56154231cc0bf01fe0d2c2cb80d70b021bfc3928885106a000c03a8769107e18e493688a50a56170c2b04639817e035c2c080230dfe1c94448880b0c030b4416383d886b70dac2c38003017a02b4037806b003e3a847d794691116060c8058ffd0072020493682c7059a407c80d92d9054d03f606b80bf0b021bfc392888f0f2e000c05d80ad00de01ac0b18167006e03f4802882b03c903f606b80bf0b021bfc392888f0f2e058c0b38037000602ec0359281245e0d6c82440d78b0e02fc00780ff0c721d444788023017602b403480fd023e047408d8971071226743ca80d703ca3c8c94040d7804602fc07f8587001e18e43a888f101fa047408d811f12e20e244ce87950e0e22ac00180bb00de01b4035806900be165c50f852b027620048088fff1e1210ec917901301ae4e9c3008327201920062c380bf001e03fc31c875111e203f408f8971071226742cb8a1f027614ac011811d02361e543838581000602ec037806b1002401441e882ba45e179c820973f208920062c380bf001e03fc31c875111e203f408f89710712267411d813b0046047408d87951156000c05d806b00be10ec3a7876b290e421c804922f20911e56455806f00da01ac034805f02ba05440e581c91e263c241a5823b047a165c5088a1e8ea303fc4d680be8c7326b452d40fd81fe02fc4d6863901fe02fc2c38069003e0054478834b0b2e287c3a88157027626741c480fc8ea303fc1a5851301fe02fc31c834b0b2e287c2958705038e16043a8882b106a15842de85f28ea303fc05f8597143e14ac2c0806f00d261ba31cc0ff017e160405d806f00d20d2c2cb859d11e2287c2958639245e1d444ce813b02c61e54416986e8ea302fc1a586390bce161c07f85970b3a287c4788581003e00541c4812f12e21d443ca816300de3fca3a8c7dd0fe2270a31cc0ff017e0d2c2ce8597143e23c42c3801f002a18e44ce8389025e3f0a31cc06b0ea10dae07f80bf139203fc05f836b135a247a1b5c8ad121a003c48c80bb015a077c2c3806b22c2221431c942106d60e2447f87518276402231cc90d115a4584443882d017e1c7c2d1852b01fe160403780690ab3154420d851309290dae45680230392072c2958705113a161c037806d00d601a402f811d023650840ae815107123c4c78488ff087a10ec0f8823d0ea103fe07f8908848712e42d940ff81fe1bec1d892d9017e161c001800f01fe0ec41cb8a090b02008c1c4897b22be22343b086fb140a090c2d488990e6e1a2c821954d2bc1090e2c383970b4907ce38a85a481ff003c2c38003017e03fc1cd806b0b52169438e89f30b8a4b9a07fd129119e000c00f8015291225ec097811f03e604ec4f593b728a5003e07f800f28965224386800301760d2c4f9815b8b923bda007c0ff017e003c4d6836b14c9)))) (q (q (ReplayFast.packedGroup 6 0x16010805f006a000401183ad02660e4cb5c946b0332001426483e28043017c0018001004604cc037806d07e60fac0ed802126c63cd4a0181f100e23e8c2d14021806a000c215800102660fcc185806d00d20054010816280bf04cc000830b00da01a400a80210df61be411b805f07e609ba02fc0150df604cc000830b00421be411b806d00d2017c1f3826e80bf04cc000830b006a008c1d68199097e1be437d841b00da01ac034945700be02b406980bd11e222cc46e93d31175034e7468ead06be5d4a056c0150df604cc000830b00421be411b83d500da01a406940358006000401183ad02660f54037806d00d2007c00a803507260fcc1f3838d04c204bc24a849709fe16040cc8135098e12ec97b805f015a0d7c069cea91cda3acc01c8f60815b0004099803507e60f9c00a801f072604bc001806900de125401183ad033212ec26392f700be0f547568e911eca39ca02fc06f00da01ac034805f1d463a5c7458ea11cce3a7404284df01a600dc0ae81a123c60b4474c403580d640c40348f450252000c01a806900de125427f84970b02055c056813500da01ac221813300020fac83a41358266000418b82eb133a3c9c4cc41298006000401a8133062e0bac037806911e223b40948703092a125c27f85810d8a4f043904129815a230206bc5f923b6221c42797fb0a8a524a01ac0150006008c0998001061601b4034802104de49c411b400591922302001c34b119e008ca2581350002076c0358069003e0054a358f1f022e04bc2c085a501ae154c001906f12f6457c443888f13e620b43cb85c5006a0012011c0230e7a0d2c2cb890880470bbc0368015003e0a9c094802300d20aec137402385de247c1538001287e2344380802285df247c1538001071a5bcc17780239182008c45d83212842475a177c91f00020e3415388ff121a5f3447c42bb8266000418580150042098411b945f28d61be498442a7826600040358393054e5ae415d88f1143e2674a35813b07d6251481a42bb826600041c983a9054e0d5c036806f26c63cd4104909d2d725bccb7383eb21ee25144c682bb13210a9e00f8015025505062008140847b163491e41f1800201bc0348499261a125a0b1c23704dd04ce1a581330a26058c0f8813300020a9ca8f838d12821c0c11e8885106a51e445d834b00021c0c2c08597129a14ac09d88f92b7a1582153c2a70002547c1c68001069623fc7f68980854f04cc0f8806d00d251e42c091d2847b01bc03494cf0e4907c611e81f114a508f6099806f00d245120f8c13302c60004037806d00d2007c00a80210c32125413696d1025e247c9c7816983b60d2a0b1c00100da01a41c98270826f19ec9b340d79e2a035a099d44b026604d60008003071a0e4c467897b1292164c381811f23b2269a099c9f70002242407fc3ad243103f608f91d881af0004036806b070e3c6489040bf8d0a5c7205ec15702a2399201ac137205e068c0b14005800201ac034801f002a00d47f180051e8500d62728034815b00041c3943e812304ec19094f88047164c2c288d0800b076c095400180020014462400f84123cc2002c001004622ec00288d10a56035c05f8581001e238c37f8725110e1f749248323041221ec2fe85f911ce3cc446e402380020014468852b0122161c06b80bf0b02008c00788e30dfe1c94448880b110a1f9c44387f3000602f405d806f00d20cec1c488c1118a0f4c1b183b92ff660c41ed863502463d1a048c001000a234406b80bf0b02003c47186ff0e4a221c416871f01fe01bc034852b0ab2168a006c68d2a99001600080ff017e165c46b400181fe02fc1a58597001e03f450a80050b0e160406b8023015a221c3ee80910002054409a838912fa08f41ae835f02661bfc0ab81c90396224440587f3000602f405d806f00d2007c4d583d322b60e8c77e8f4707b205bc44586370c6a1e743d08f2510f648443eb82fb0a5a0034ba7413585de253207ec587000204ec07e80ff069602440e38389120e260207ec0d70a5602fc2c0800f01fe0d2c2cb80ad110e20b4000809102a2154420d815700de01a400f8015025e3bfc78185e50929037e34291808123000404881350276035c38082a70b0e02fc2c0800f004603fc1a58597015a2244405888f0f2e221c416888506d60014001805f0a5603f40a9811f023a05a437d83b101be141c0f8972f0f660cb421f874f08761cdc1ad80bd00de01a4010831f073a0d54799828f0cfa4f7a21fc38911410cb6b9787b3065a01bc035806910f618cc31a843e8a0f003c07f80bf0696165c011858101ae4d4c056443fac1a21220b4c023017e160406b800f01fe0d2c2cb80ad1122202c0b483da86b717fc43d41698046000c05f858101ae001400780ff0696165c0568885110e20b444787971122202c0488001027603f408f83b712a6161c06b871f30aa0e6a07ec70101fa05a2048c0bf0b02003c06b80ff0696165c05688870fba02444a6811f05df1fc44d542a78b0e02fc2c0800f01ae008c07f834b0b2e02b4448880b000a000400f8015025e0a9c1c4949b12f90a9e06b8587001e000407f80bf0696165c00a801f025e037c37f81170b02008c056888f0f2e05a4448880b110e20b44428005000604ec07ec9290a560b440f88551047e0f7c01d88210ed2421206fca150712) (q (ReplayFast.packedGroup 6 0x524c5d18df90d62246a424d1ad0d721294abc84cd02fe4c6a421c68b2ebd200616988011bd227fc2e4930b184220845d081352e91208600087132f465bf2400cde900020c244008c9505a627fc2e48ba10d8637dc6c88df519ee0ee4381832323aa21e4a6b9663022e05ac17981c7249e30a2400cde900021bec6c882d31bea27fc18485c9273a30a41798ba107624a2c6f982772dfe33dc361c71705f60cb43a285a505d20f4450e942a86131b0c18482d31a9600043858cbf1352172428c899512362de2361c30913520b4c3618d4b00021c2c2e4899521d230841e696fd2b5654749b791ef26351b0e6a9830905a6352c0008d370dee1c2c4d485c9303e2654874868b076e2de48bc8c0705e61b0c1e888008d87000469b89a91dee030c1ec891b0d862022184cd4d05a62084184483f8b925054985883e904335544218d4b00021c5c65f86810b92146441082fb297a1d1420d86a907a25cda421cd4b0b92505441fc135297120862e482fb065a505434e85811a9e5ac46a843099aaa353416983091042334498585c91a952086381882118e20c844408c070d122de40519229107b0824900482b80021b8437285c92ece3084b7e48218726352c4d485c916f2000461091ef1ed2142cb324309800235346aa89a905a60c246388881292a301c6a58b7904121a2405185c907660b048bd830d05fe5d9cb1080c6861334dc6a98d5505a60c246688d4b00021c5c4d485c905f61d149ce868b05d20edc1e88c0710030f74ad58799838e3e92184c7030e46223444887611016352c2e4939d180e457440e84ff14990b4e184870b252e0b4a3c9c3ad27010b4e3c98bb900021e4c184870b0dee0b4c34085190e6e5e7c3cc83b5100252b44ca90e9297a1e5434e83d1266e5392400c0011f1e146434085d306061b3c34e913f26b11e66ab883088f2b1c2c874967529791e4e18482d31bba000437b91790d02500c7c796831a92377ca398599184a373c6488de1042214ac38283230bf24ada362c6ed0de20cc470491b32c2d0c265ce82d30d8a37747c780010d020eb439b86e10a325e7c0ed91ef0ba60c24bfa873f0d9d1e161db90328d8b1b146ee469fa2f21b841878a39203207ec34f8751851e5c0417087428d3f00041d99179061e504c80c86e30dc21a0434e8e090d3e0a04367923b0e811b1616986c50ea21e146ef8de7192230945078f771bc51e16340940317391d7e28c8681297217d4adf80e11e9e086c00e91948ea300047c785190d021a7436787510ba6174494247518d3a17cc3ff87410e2e4f72362c2d3173a146434080a32c120c3ca3e93f924590b4e1698de486830eb4b6242d38ea20b4c3628d490f0a377c6488c2515ea0c8c08f821106821f84429938d0ebd1e1616986c50ea235246ef8001072a0ea43858e230e5e5fb41db8c2519e60c943c296c51bc51e162fd82772bea1a343afd5851bc11d4636282d30e7b1a24a2a46c585a635246f295710dee29146c68c9107222e746798af522f20ee440f8c250fba0bcc965466987724b3231cc67b307518de3f0885f254918ce00083c924bd0b4e1698de68ab30c941d095f50fea1a2c425889914450b4e1698ddf0c6632444fa88811bba2e74612952b0146156231ac0551e9d18ce00089f5072637745ce80ff1ed20c5418283cd2cca56ac300c5d123dd156600085588b0f1c5c711455983b628d405780c30ba65bf2169c2d31a92377c6f28de71b1a378c2ac8cf3067e2e742ff8c9107622bd42c985872b2117fe19193d10a9e47522dfc68901460afa2c6c76111b61b022c3c2092e1d150620d849d26690b4e33d8ddf1a9237946f38d8d0ab233cc1698de13076129c00086ab3076183438b89f51bba2e7444c93fd0ef6465c2e983cf01325972169c2d30a8a1504a49916d23b50b4e5ce940319220c8c169455987721c0c3918b9d110e22443f9880b22b60f6413a82eb05e64064612452d80025e7c99e93b48a0f000433b869d0d96058c7e997b90cda4b6c3748e088987000438993fd2f461d1434582e9275a246a258c57d037e3bda21fd85111310f8e29591f8878b1c4c3558742874719ec256873f0ce10e762d09472870f12b4b7885b686d70004c2d96c100610d6e2e486ef0dd216cc33482fa869700043c2432d80021724a0e985105f717243a042ef8002573215dc001043e5674309985c854f12c4c0d41f1aa9a0bccabd416984ea5f520b1c6772d4504d62d28715270658bc97341338e6a5e52094c4ad0cf629742db91770a7a05da069d25b103902f62e485f0817719f439b40ad8e1601c6b108ef680df1c4c77c8741076e1a2c1d086db0cc101b635593fc80d759040cc406983422acc52b82d509ba036c1e2405f8b922bda01ac1890259008e2ae931c804300040939612803f03c493c401582060522001d61b0291000600080030732291400140058bfa3fe2001c021002a000401183ad2a2e008401180350002007c002909b026602ec1f184c909865c640018fa502f5000e034806f000604cc01a80010046001484d83e30986126426480212e32007c05d85a3149205ea010c02302d2000200ac0150002007c002812f0726274a002c0050042017c01a800100460eb4099819909924bda002c005004200d420d800102660c2ca3588f1116622ec03593d311b901ae01a842b0005) (ReplayFast.packedGroup 6 0x4b3248dd800259ba46dc0012cd9235e000935891a7000470245d580021752468c0012b29233e00095b091930004b0848c5800256aa460c0012c1d0266000809891770004a0b48b380025672456c00114b1109e0008426915700049f348a580024ec2450c001217522760009336912700049a4488b80024d6a3d8c0010f61216e000918e90930004948483f80024a22403c0012321031e00080c68f2b00048b14031800200c234cc86110b510fe37d92d88723000438585cf0b3210fa18dc6132ab50c262e48a5c86070004aeb42d3ad7e215a02fc3030e164a5c184805f05a6212402f82d306060e742e494890f290c26181947f00be0c0c1698309063637a418d8c891b1e309c34c8ded04ee5224ab88cf51926456c8e594a686371724a0e85590f290c0e169805f06360c0c41f8b9e86370004181805f0d020b4c1d691770e6e59643708cbf06365accbf784a90a3a075c04d91dd300e066218dc2d300be0c0c34083ad0e6e0c6c34f9367107e0c24879859f1bd237b46138c9304ee084476296311d790c0e169805f0722201c5cf42a780021a0434e8fd3095a4ba41538879303a0a0418191c33035201e2e49415297220ac2d2439185a60c2402f86810d3e500c1c888791bd2201c4458df0900f14d438a85d72d665884a0a937d100d222e8798dd11bda324c445852b0e024592445c5571ba121e6340869d095a4ba4a4f82050dd20b8470443918b920e442d294b89093175ca0a882a863700041d6869d0cee3f4c9bf86e10dc632fc70487410cda59942d7831b03ae4874b7a42a78002031405980c3054d20ae38a982530710c4e18982fa900f58d477b455980021c5c3a283d12b610e46000941d0b9214d438a95672b610d6e29a92f52ace467a056c69d0b920bec1ad87ff0dd61c5cb0b93932db501c61ca8a4480bf017ca3f8071173e0b4c02f80710ab229146e885350bae0e44056455980be01c42ac48018bf21c14ada45598aa60e721c5c4ad0b6d01c602f8a4500be1c2c16985c90e8a0edc1968599061201c457e8dd9174e0e2c64c83232daa1fa4a448c6919f501c602f82d3061201c42ac41f184ee57d2038c70b0b921d1419685990d860edcc0f868b00e25c7c5c58b9b14ee540c0f88b3b273a04b45a8811f0fc73fcc7d946c386e65b5a038c70b0b921d141db981f0d16507437b917907161b0c0f8807115211b0e60a8c7d0646084430e947710de130c6c9407183e22f9419180712daa071c43787e2871700042e489950e161d14a0e940307163bdc06181bb123612e42db45598e1617243a283b7065a166437b8df51b22374c57c8ba122f230a41798a4507b2201440387eb18d233dc1c59797192901c619193a480bf0c24169880100be01c42ac85c91be115666f88001261633f41928a0b184220ac4108dfd112617e428596652dfa499c3a386eb185a1a2cb6d8a5d02d65044700407180e237c209cc277269d01c65d480010b92282c3618d9719fa0c941dc8071185a156470085fb04ee04e4afa852b0d1622646ed45598b9212b41ad8a5d0b6e5f2c37593930e8904e62fd82770ab101c62e4917922f61b84038405f85a6017c424813900be200418482d31bde00049858cfb064a281c610882b104237ec44985f90a165bf4b3292670dd61d1c61596db14ba1a2c0b594111bfd04e602f82d3027221262e48dee82730c2402f82d3100204e46f747d987b218ce13a82eb203104e609c85810b0a0cb438a8dd8827300046ca8a07027221e467d41399336457c44387f33062456c0b582752db65fe42948dff01af17ecbfd405f90020c24169884900be04e42eb90f313f62e7c6e883ad0a561c0406b8cf50abf1c5c31940d78e42221c06b97fb1bd617dc2fd87d91bd904e6a91930b19ea1c0c06b87211bd6221c0368ded0bf653842a297fa80bf212440082d30612548c44e8b9f1b1e175c6e887010e42221c3f988911016222c67a852b0b7a221441a855f0ac2017c6498927023e2bda02fc5d71ba21c043908891101622343b089f90df60ec4450928b00be37b48d8813911a6538244ec84905a6227418448a185e6371c613489daa46227437e86ff0e021d043a2868b076e37ac6e8806d0a6a50b46f6489d80021c84443888d1122363c5cf87f30ec2202cafd888b19ea1c5c3a0868b0d7e1b04aa684ff05d6309ca4e8a392c1208747c4488b8772456c1ec827505d60bcc80c8c269093000440082d30b9250744248c211042224c285888b2dfa599443788710dd61bf438a874710c2222452e85b30d161c8424e95d32bd1224e2e4930b026a17b2445c001184213fc28586bf2cca3fda43cc71705f61d141db82e907a256acbf08fa490930b4c18485c9109216042c2832d0be21c5c38a81c728da6114678484985a60c242e4880110f2212419685ed0be21bacb6d85b3263e12dc7f8854f226921e6000941d0b921bf437f87030e020bec3a2868b076e0ba443c83d12b56222cbd186ab12362e9470f8b9a911700045d18dd5143a246a43cc5c91dee2d9c67885352acd21262e48721111a1d8442488790e264ff477c8ef70d1606d43f1c7e30d7d21e62e4813490930004390888d0ec250742e4871705f61d141db82e907a256ac7d281c71092130c4e08b8a90930004a0e871705f617243a282e907a256ac7d28721110e213c424841b29c2))) (q (ReplayFast.packedGroup 6 0x1bc447f818d1f93061c0c785f32d4e04527e1d7cd1b45109e37883310666109caac4f018b2e30525edc22d211d2f4638997a31e012e5e09d8a3e970f2dbc5e88b43175e2e4c5c085851df92d1e5ba8bdb168e2e5c7498b869f7f1adc3284fb98b0a164c5854fb38e260cb27d8c5d72d964e0a64fc585193d3ebeb4383f89f5713bc27887409f534bd499f88988a43148422892f50b9e22642cb92a30af93e5e24782709dbf3b7c1b281a501f65be43d94f8b8bc24aba7c4c7030dfe348a7c3d72122b20ae2680c5851a0131ce1cd8f4c97cf07dc63f8c7317ce3a4c62f45118a221a9c3684f858bfa5042781c53d1e053dde33f851522e13dbe69585d71ded3c8637f8f209ed7164c5604f6589a60044a7e4f5589ee086a7a7c593163533f618b827304e207e417382e519f904c6c1481bb02620d427a3d7d117f53cce799822b043e3cba7a1cd2b0a6a57eca794f3f9262600a79bc6f306664bc2799c3b10f5e0d5c09388c89e5f0ec401088c906a13cb60e181bf0af91a963f794150386147c3524bf397e608446744f2bae2610c44684f298dde5b6a792c3af0d0641c4112830f22b20b04024826c9e431c043818d049e3f3edc02f4f1b8d06612a72cc229147135f62e48f1a98af39646938c571afa3bf46e04f1bb0521d12501c39b009209ca0adca0302e2056a78ac5c52ea93c4e7288db91a3e313c77e8d749e234bd42e78c2111c53c36a40977e9e171be434291749e130bac3458cf49e0f2634781c1750b713c064ac899911ba5fca77fc52b2f9d3bf613b91be99b333646324ec58e060c847d44cd99586047c66c4e998c123a62759d1950e813ab62e482fb131a4ce42d94ea9821658ec1c245ef942217ba751c3b30fd918ae3158f549d17399cbcf8e8b018d3a862e880c69d3b5ec498087409d3310a49d94e97ac0204aa748c1c107093a36139837104d93a2e4a68e6d8a4a4dda733c3cf0d521dea732c5cf0be5388e9d997470bee509a70fc22d2e1d381611782210061380621585132e8e4bac8d484909bff142c2f94df9821258f21f0c3e10e6d37de50885f29beb55bca994df38b2e55026f8d3090be5172e2e585f29bdb088c3178f31309137ae0108b769bd31be4303960a9bcb5ec43654ddf8b0a366a6cbc71d2c4d36567c88b329b27147428680c69b2346e4b004a018e2e0f445004d5198fa1a046a880e2960b16145824d8f8b2616145834d5587a217743a24d518d16509a6a6d1b92c15352e27786ca9a6f004424a4ba7974e32d2695c535302533f6bef86cc840b08143384cf7879e031a67ac7350d990dce19783730292040c1a84ced8d02038a668c09b018d329e329865109f233b264ac4cb2566133a649c68130462bda644c5930b1e2a9a63ec681296d31c628c891a985b016ca9642ad84a21c6c15686510ca61b8cbf44c2b8b0a164c5544c29861e555a613c49d2d6513f698584fd1fd12e2e5c5826e982b173c24f437988a2165c97a85cf268615f41bc952097cb07741c6831507f52e9e6b780fd16352e9635b86b5018d2e8e45d8494974301e49b645718ae21bd25c5ca252b36094438d807700f223041be8381079e4bea512c44f0d6a28925bcd5472c552d9e128953696775f042bf492f8a6e24ba57cc1dd2fe52bde340927694ef1714b114577a70614d42bb9328896712cc3364a6b838e52f22bbc5a92c5e15f42bb845526f903f62c980fc94cb1a04a014a618616296e0ed909890cb4dc40fb46af85e62192356c6ad0d5e031a279c6ad286a13cc9974a5984060a32529c68114a507c61dc81f094a71c2c18386d30a3a2422527c68122451d7e3af92d8949b1a743654a4984ee4a92523d38b22b6308c13b8dd6946b5c0c3a14a23909a2164952449f93021d02009c013093d287e001837a943713fcabe482b8bae20aa50cc2ff061a031a50ac07b04d91db63a381b50ed9284e0d9814c8047441c7ce9115221e40c401190fe942302cc06181de941b177c0634a0b864655fa504c3eb12f5281e07988e2940b0f24bbc88e2940758b40bd8a018ba61d124ffc9050136131c8f785d10ba6031c4718305249927f638a85df279d01ae035819693f70eb42af49f9ac5a5c8c0bd49f782f65bd24fad3c3293927ce6c191c90412045c4eb49eb9122082408b880b13ad278610880e493b709dc346951b10da5532048c709012118e6256863893af4e3ca5d8a3893ab53440fb45bf876616fa4e9c31d05b60b743a449c99dee58e43a249c38d721d22074c0e900f506e6b1781b8937f5db4bf4426b84d64e8c13749bba31601240cc49b7918a246a4d6c0b50182030c0dd81b51236131cb8c49ab837654524d4c0c30d712006295880091f30c5447c49a783ba031a4d1d4b912a617d2000c001207126760008f9693330004b344991800261724c6c00130b52626000983493030004c28497d800251ba4bdc00121c5089e000822692e30004c17496b80025da24aec001302d256600097ec92a70004653494d80024a124a4c001285d25160008f8a92830004bf1493180024fca48dc00112352036000880c925f0004ad2492980025f7248fc00120f12466000920488170004205490d80023e223bfc0010efd242e00093e892130004896490780025d9247fc001137523e6000928691e30004b7e48d580022352476c0012e15239e0008d2a91c7) (q (ReplayFast.packedGroup 6 0xab422887132a7e034c12c83790c0614841d8982b172a2ee2301c4510e263cdc2cb8f128a431bec1aa842100432e5401044218c1e556a1bcc2ad04ba096412f87a308a2034c2c09541092e13145908f8312721482156c4510e2619543778f352c3a54fc06982ad06f20ec45ca8bca86f30d54c01859700432f2c9ff8020855b114438986550bee034c10482ad2b46315a156c6ef02731604a5885cf1641035e197871b071209441c086fb02864e84459406980d20f62069c71301ae04e406983792f460cbc1c4825106fa0f441e483810e3e0dcc1d885a52df61cfc15643798272035c1c4825101a60cbc389837d07a20e0402f86fb06e6604400194290762040c2fb93650412568c5e2413981ae0cbc389838904a20df41e883cf07920e0406986fb02864e8409c97a311321a2c158826b065a4c4427f86bf10e22224507872084d709ac00b80ab251a5e22135c8b304d50ac62c7805e82731bec06b832f27420e24128871306fa0f24069871f0b520ac4098c3b127fe3cca06bc13901ae1c4c1c9890107521c7c5e880d30b4e017ca14837902623ccc254853b0b66176c664899882630e4c1d4895900be04c4b8f95791332116418a83fd01de039c7a48433045601641ab437987261c4c1d4895923d62f44168c4032195035e09c871301a6017c38f83793012169419680d71a26343c21095132e29035e38986310e061c84443888d110a1d843f3883505a226c4705971501ae30fa168c7030e4222143f382d11c162df2210ca0f17f2112c39042d18e061c844438861110a180c5c985fb2b2253849a284210e06366469d8ae513a20c94bfd853305a1180e3818721110a1f9c7fe8b3708972244405888d0ec25cca1bcc05f28520de468e87030e4222143f38e1102010de61bc8d192a1a5c521bcc7030e42221c427937b1b660d9e6248efd1add04e638980d30e3e04e41d4839312022f444ac89fd140a0c541fe81d70b520ac6c1c8bb88273034c09c92f5233e610444c868b0b9e017c2c785f30e4e13fc44a41398e3e548c2d4880d21ae100c2eb857681a704e4069832f0e360e24128837d144a0f3c1e48381037e118c37d833b0e3e2de408583733022506c3778735004a040c03c826b2f2603c415880ed06ce048c2d196db1b95048e8318ff12116048c7af43678b0217d4849413981a60cbc38d838904a20df4515873f04a20cbc38d838916ce18441bc837d0792566c09c83b127fe37aa09cc379065e1c6c1c4825107025eec5dc40d382720ec4069839312023ccc307844b0e26256432783cd07961cfc35a80c703ae180a069c71302721c7c1b3880d1862144c7ce80d328ea343c4c985fb141e261466a8ce517f25384ac882f304ee153cb8290cd218e3f54345825d12521942069c7131f3a1c0c0698721110e223444287610fce20d44d88e0b01ae3064617938b1529382e7058b15271636b24d8cd5715a626c42958f3e81af1fcc74995cb01ae36a279fc13b2ad2130a069c7030e3e16046d295eb0bea071c0694c31901a1c7c84985a321ae30c47a38d1c98631c7c2d19093101a435c3818721110e2234442884f0ec21f9c41a81011862384479f8277086a2e5c6ac4e119b6e38449c58d729863306c606938b18613cfe86c827726e634f420d94fb22b9100e2018c3c901b1e8c146828b0c223efa201ce2b04ee358a1b3c367172a343438184030e42221c3f9880c972b165cc23480d987a38ac6b18e931b4d100e2c09847080504e64068138970f168c889480d87260ea4389890112b204c41e583cd23d62f441ea833b0e3e20345e28b6d17721c0c45d83672af21c842d18999110e435c03c8315109e126c7af90ed08365c6c311480d92020ea45e887130b02424c228953f1e7d1abe1798c4c86cf1c4c22885351f6104e676f871f0e26144cbae83671f3a2df43578d0f132651d45b28727110e213c3e4880d23521334047813916691abe38985131f3a2df41b3975d08c618c43818723110e22344428891109e1d843f3880b170e3ffc2c083250d5e203424391a9200e15143ae85fb1729401e89886231ea244ac01c9740901b144c389880d21fe186c2fb90048d5f1c0c7fe91bf07720d8c35783d89f3b1724b3b8fa4901b144c2318631092a1d6cb3084cd0e6a2034883910f1f3a136495880d123052036046849500ee5e8c389900504ca1bbc37893cd101a0d5408296daa00b5df424a4367aeba1c7c20d8367132651d43938887109e4dcc5c3436788365d7438987030e46221c4468885109e1d843f38fff08fe2e1c9b9861b0bee1b6c32a864f04721a2c1b395e306c655346074fff8e3e0cb4c2985f516fa05e4971828b07a61d0c1cf868b2bd655346d24edf8c622db45c88b7f0e060ee41928723110e22143f987e722b660c476f83629ffb3bf41dc8b3d18d229b27fcc229061609ca7fbcfa30bbe238a43fc1db2c860414b7a474f858a21fa301c7130e8225641fe86b5062a281208cc11905a31f9c09d91c706ce07a416882410f661d3c30185310eb93fce307844b084a14ecb834f3f9e6e0e4c8d3936304563cfa7f6c71313213efe3898fbe95ab0c9456a4fcb8496439ca9f4fc9980609dc66e4fc39f86322a531c5c914c52f461c98bd094c75e8c9fe86b712352946531934514a123fe39b8fe71f910636289842b2766285c89d8a2d0dde) (ReplayFast.packedGroup 6 0x338c2958b6501ba00841cd8c5d2226047c2d186570aa2082420d953d0a2652745f940dd8232338c29584632a261c84446876110ba33ac2fe843d05660a3c67783bf0d1a3c3cbec82c503ea18f406e823f0a061eea147c11916ca29941474235846a2342147c1191572544c62e80fd199d046608c802105f204644c08021051e4c4c1e08aa51dfe2ba21e0c71f0736444c2d195130e4222343b0813b1f8640c40a596a7004a130a147c71f00420e6c76984452626122a08cc4632a261c84446876110ba221c4308119051e367c6d185fd0d1a407478797d90c76135cb5680dd23050a3e14781192a262f6c3908887078236f429585fb2ff635021e0c721110e17f454787d1078214acbfd8d3e87831c84446885d0bfa1a3431e80650ec25f6478780dd077e10f444287e72b221efc87883c118d11f4639088870a565fec6a2428f82321c7c1cd810f20620a3c17ccae31d8a31fa147c13b05f1043e0a5814d029e5a9c015802d021e0304061828f0fa21ae474d42f78bfa1a5c1df868d1e1e5f640f5970501ba0bdc3e98216951f17f45778ae90a5635823d6c39b22250be6552852b06421e1c575411985f230a408c8bdb0f5928beaa891128f5b0be4614951302321eb4390888710c236f4a70841b18391eb62fe95130e42221c4308a651aa110be0a696a7036617ca08cd5130e42221438f839b023217f4245867f29be28bc21795a11549122e38f839b091610bc60b8d9d110231fa245caa515d22204547442f827640c4b6c8fe5023e2f8a17cc71f0b46444c1cd82f9045a19fc8c0842f0916412c3d689cf11a22e323d6c13b15cd122e116813d0de219fc8c0833b08c605340a796d90366048c1aa848b04ce5b7217cd5130e42221c4278db505f2106c9b98db285f31c7c2d18d9b0e3e444c1cd91352a261c84446885d0d2e0be42fe87ad086a004431f863b229a197486b8fb120960d749c447ad8a2a124217cc33b0d760a44112830f20e2428c8769159008e0be486187d504761eb2517cc171a720a345174b87970e1c825f1c1f7154a2f8c637813b04ee40c47d890cc986730cc7498d5a9ac35fec3df4695827608f40b281c9039649b221ec5fd0d2a10f431d46978bfa1a5cb4a4a918e42223c3cb8885106a04ec11e856302ca072c2008df2948f22143f388870fe63bf45238a90980f301c0068d52987330e47498d6098af1d8442e9009000a315a804cc33001a386a61ac8870fe630d47498d5c823322a46438aeb0232367a319c3bf0c663c3a6bccb251c2e4e2c6bc500793e607da6c0ce1d16524e2c6c04fff8362253208cd19b02323fd27d8c14b029a00ac060828896d32dd45b4800516e13076b4b8c1d2b153d8e3b0885d0d1a0014aa68b3c970329fc5d78b9327162e02692cd271a4634940028d0288270da42094a63a83a298a780c7151e01305638a8c149e930ec4868450581ba14127a3d84d2ba93cfe37397b49283009c4a04f3788c65d12456ce991159183e376860e9e5b1464acc4e1185b6615a1b4c71506d1382e07792f89077018c41d400780ce001a07bc06501ed37ce03093a69b970cbcbd5459b8b3652124a0c01b1281363e6c79708800b1c140024d7dadaa2bb2368c30f0d06507cb4882090d1609cc24786d0983f1c9c44287e7110226c460f41b9adb206e2618ca891d262a8a600c727170f221c430884f0bf64dcc5a3d41f166f106c527c20913a1289669288811801268e10487810e6a26ec4d193ef04e5046602187e70642205c08c49d18b7e577c99249b1953a300461b938b181d268e0e3819903260124b178f45216a40c24c0c0210e3e0e6c09689811fca4964989871f073604b47f294250e4e221c42793730e3e0e6c096854f1fc9260601089398e3e24a61cd8372912b1c7c5c348718b26163c570480d8b0a164c56847a38d1202748724777a26e45242348f628d4b0b0415f82ff051d193e14880a31f4e00fc3bb80968c23424c889460f8de635f4b6d4021a73a24d401045738d6a2662291caff06e71694889402186e6008419783890e3609441be8381037e1a8ca0a8e670ca615cc27c8ca70a46506a301cf8f13451356104835289631a8c38994152d521a94653437381a60082135c09f00b904c637d97292b1e4b4a069c7ef2ef2293a010c0210e360cbc128838906fa0f24010832f0e360e24128837d070206fc06986fb04d60dcc0a48b79076200b408185f726ca08240988fb91336539c5e9426b865e0e2437d93a102621bec197871b071209441be8381037e4e840a183cf2f4622642e7826b13020cb451b413182622f2a1bcc5fb09a90086069871f0e2600841d4839312022f444ac83cd16422f2c799802d028e2e1c016871313fa14dc22a88e30afe42cc8db402181a6008425883788a4316942fa44b19f721c4c38f82ad08433eccae08f9c86f33ee478942ad9c7e36bc68a8d6b1dfa3112010c02100be0ab42c780d313361c8444383790fe60ec45a3437981a61fcc97a85cf0e261bec39b8ef7135a2d1a156c02100be034ca148f128273054c82540218e26034c2288379004204e42e792f50b2e12c209cc1390c061ebc5e54021855a096c01085131be50086069842100420ec4c158bb8884304e4301402181a60de422887132a7e1bec210802106a104e6228858102722c8429c85cf25ea15f4796814686f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e39088911016223442e8a8b18062ffc5f891b1087a002c1958df302c9048e034816700423c84390888710c2043c11281230b7e08ec13a8d272a36348a0b2c8911016223c3cb91b1107605920b3c06900423c843908887021e059c10a821790c22dc42fe8d5116d90856532806882cf3c8419d871f05220894614830f20e2168c8ac90a3218643b40f482c7047e1ecc3d58217042a108ca70411d8d1652ba034c10f0e4e221c0b3810f00d229c43808b4b01fa2d8a034c701023a0374393888d0ec21c7c1cd810f00d22a84564828f158608d49898a8b001a2b12147c727110e218411d8881151501a638f839b00d21be488985a30d0a423c2158e990a26596cb3093b31c0a1bbc37888fe80d314ac380811d01ba1c9c448880b021e0a3c16c8d27131e262c5fe8c65103a0bcc07e806885b31c9c44687612b2241dc28982d917c23184635800d1f3a1c4c63342d981fa22045f8428f8e4e221c430882d014608ec6328d19023e61b4c2c423bab2217ec59b94e0846b5f0c11483b324ea1a1c1118a2f1f0e06ce16c8254823b1c9c443810f023a059e55e8c5f023e51748ec8cd2823b1c7c1cd91130b4630a4c058727110e2184087811d15422a2c4408ac329b210ac3458e22823b0374087871f0736444c2d1980b0e0214ac39388911016221441a8887105a04749bb82eb07be071c2f985bd202a158421a815130da37d208ec7010e3e0e6c7698727110e21843ee92d918fa1a2c66c95d30a825382087c0dd22be22343b0811d02ce043c0108b0714f206cc585823b001a048c549410f823a059c06e915f110e1f7438f839b1552472453c82350a8e2c0c58082f7021d08d68af88870fe61c7c88985a318522a4c7498ad082cf047406e8167046a0a3c5ed802122be22343b082f917622ed40068b3c85f30ebc3448bb517622ebc17ac68d0b190a3e06e811d02ce008411a8bdb0475048e11682310d0e048a11dd15f111a1d8411d8e1b1c2e18cc804423ba2be22343b0888710c21fcc44287032b2217eca7082090836274461c8379064a35740068c08846b059c0d9cbdb0042047406e915f110e1fcc0d9974b186506ce8af888710c21c0c38f94e108361a0428a84cb093a0044ae984910d1631f42d1418d864a0de20b3c11d22be221c3ee87030e3e0e6c40f894f16a6059c6509113031a168a0b3c8610fe656442fd94e10412106c4e88be6823b03741478021023a06cc0b38bdb0397457c44687610e062a145408a7f001a0efc787959114da09d417582092529059e2958bdb22be221c38181cb02ce2c920e5d15f110e1c0c2fe97fb15ae17f48af888d0ec2221c43087032b22538420d8a4f15ba003454641b394ca2f6c295915f110e1c0c53983252ff60acc2fd8b2482cf17ecbfd8ad88247109c11a411d851e118c08e8bdb01ba0084454816722be22143f38d78823b048c147846317b604720b3c52b22be221c38185fb29c2108c43d854f06520c9c548411d8e0604ec06e915f110a20d42958561147e1394033888d10ba221c430869704760acc21d8a5106520c9c08e81c90396494a08ec13b22be223c3cb8703047a059c08e82f882470374231915f111e1e5c14787030276221441a852b0ac228fc27285bd006e1f9c9c5802103662e0a01bc13b006e048cad7904a83671c0c09d80dd22be221441a852b0ac216f451f84e50fce4e2c147888f0f2e118c2fe82b3063e048c5bf915f110e21846148d5082471c7c09d82f506760ec401b904b029a053cb6c81b306aa099409140378d761c7c2d1980b006d0be64588df2806f04ec2f981c703a608f40b3814d006e41241c191f485eb444c81885a3301610ba147c0dd0e3e0e6c29582f5051e043c4c091130b464c4c8af88870e060be455785fb2ff62a8a17cd4c10bf62c4417bc51314c5043e8af888d10ba1c7c17b82f92226043c2d1903106ba23940c68a8086bb1c0c2fe868d05660d7431e42f985ee457c44687610b125f6427f82f88b132ac4be78b2485f3457c4468761110e21842fe800d203a530424e8a892c1229ba17bcb2b156a0c84159428f85ea1c7c1cd80dd02760bdc4c0828f20610bde09d810f20610bd638f839b01ba457c44387f32226168cc058c29221e0bd417b85f70bf617f417c85892a6a08249138c308b13457c44387f309172a647498ad685f3521459242f78a56457c44387032ff6530455142f5a2be223c3cb8885106a04ec51f90310706019c26c814b029e5b5c7d880f520c243dc3ab90cc851f05340a796d72db206cc06080af21ee41d4927831d2c3108ee09d915f110a1f9c9c5888f0f2e22343b0885d0e0617f434b843d001a0efc3468f0f2fb218f417a806504761e9c93081c90f8208f40b39235006e421a06ed5130e3e1c84443884f01ba16941478ce126f633a417b8ce119c6544c390888d10ba33ac2fe8439000a162431f8cef0d1608e47db8a4109da4f52147c71f01ba169414782f780421eb2147c71f2a261c8444380dd0b4a22343b0885d109e0a3c6c58d9f26f6367417c833b045a122c6d182f72145122e11689cf0cfe04f4378823517190a3ea89872101ba221441a888d10ba0a3c5758ae1088b14ac1e0c5fd056610e431f835d147d0a3e06e871f0b4a07d609d8119a0960534b6c881503663fc47af815d21150376a898721110e20b438f81191572) (ReplayFast.packedGroup 6 0x2faa118d6c90fd9085e37c8736839716a4889418d8e0607d4390888701ba1be4005818d0042072c1d88715042e4bd42e78737135a3bda10bc8611e26306c6da96811a7906363818721110e1f74005818d06b6320440f8ae4831b085c641416781ba1be400586870461034e0b3867f29be0a341cd90cd22260c1c069818d04aa085497a85cf076e4ad41ec80af05d657420fac0dd0cfe500c38f800b01ba059c33f94df051a0e6c86681f52225085e40f8ae683eb19fc0b39615060e063497a85cf2ef231c20f4c91b015e1b1cae8418d8cfe100c2d485d72bf65014469416784525f0c0f496c90415037638180dd02ce07d4390888d0ec2063411d802117262f4c5a1800d179d07d606e8167001606340fa87030e422244405836725ea0edc1ad83d91c6a0bcc61f41f59b82085c0108dbd1e721274b598da8831b03740b3870300160634b8a805f22be22343b088870e0653842fd81f50042046c78985452ff635c40068c0c83eb457c443870329c207d42fd8545172a5fec63b418d81ba059c381800b031a00842fd872129a2221c427937b00be046c7898db518361a34b82418d8e061c84443884f0fba4dec11a8b9500bd059e0c6823f047600840058bbb02ce20aa11dc7030e42221c3ee823a847f0634381800b2e2a059c02f418d94ca063210ac597222506363818721110e1f7438f839b001606345d392f50b9e0edc10a8a6b138106363818721110e213c442937b00be444c2cb81f5031a31da11acc83294e306a06ec23f046a008406e800b051e2f1416cd2f50b9e3ea406192b4851f277411a423f939608d211dd42523922d6211ac00b0e3e0e6cb648ed322d1037600580dd0d121bec118d6c90e6d03760fa915f110e1c0cb8a884f111a5b2438f839b01ba2d44344823116be1634345889916ad07d68af88850e0607d2118c6d12225085e3818721110e1f7410acae9103e3212105c30f0d063e1a0fac32106f107262d48bb91db24df4b5941678e2a2454b0a8f01177242dc2eb8e9f269a253208dc5970233305405c8fa881bb1c0c5c340458bc22832009c30f0d06280c160400b8026002c01bc9931a39004e009800b006e011483f8bb2808b004c01b800b008a41fc54140458e3e04ec5ed85a5023100de00980211e42002c39088911016221c0b380dd008a00dc10a871f0b4a3c8439088871122202c0fa80458fe6387461b8e190bf2568c4ef8d5e806f002c00980211e421c84443852b006e2ca459385f92ff62b6a01bc00b00260084790816708c6037419d80371e421c8444287e7271635ec7908721110a20d409d8a3f0a5615842728067110e1f9c9c588911016223c3cb888d0ec2213c4d88d811b0e26f4a4994c92a162074179915d2a9a46c4211820b0d2a07241ec92150236011201bc01300423c840058721110a20d43f3813b147e14ac2b084e50b7a03749c58463111e1e5c01b8b8481bb1c8406e8886842b2bec5948b27083e0fb20b3d39d002503766e28da11b7e17e429597fb1a85004e00581f700262b1c683811f0e02476466d40138e3e0e6c1b9800b03ee1c0c39088870fba360c104908f001607dc0098a2503ee1c0c39088870fba307c034c81f164d004e49c800b0e4e221c41681f700262b1c683811f0a562dcc68e85510a264eea009c00b0e4e224440588870fba07dc1908d7d25fe4724104811713ae495a005c0dd001601a400980211e421c844468761046208d410a81671e421c84446885d20fe2da210acf210e42221c10a8216846b08c400980211e421c84446885d110e2184034800b0d0e3c9411a822d03d22da211accf919f63c3ca8d82eb04ea5d82118c01300423c843908885106a223442e8887109e01a438f800b0b4a08c402f937b1a06348c29591cd0b7a52e468c42319e42017cb8a8d2482cf33e45fa800d19f501a600580dd22be221c44687f300d2004c0108167046208d411d8c390d0a30d437d91cf1ec508ee8af8885106a223442e823b047e41fc5c1423fa2be22143f38efd27162a6a11dc52b0e060f0211ad15f111a1d845238c071a9d08c60098167045a03748af88911016221c41687f3075e1a1c82c81cb230218a420d86f10aea045c2a8852b16f507a611886871e55072e1188687045a3caa0b3c013004201a406e87030e3e002c2d2805f2e2a059c0e58b2503ea385a0e5c05f22be315c4464167a2260cec8af888d044a059c0e581f505f1059e8518a390c9e09740f490c282cb457c44387f30fba0c848e4881f0a8e1e1c54d8e9315b101a606e801300d2059c0b2821587623eda0b3d15f110a1f9c381800b02ce017cb8a8b8082cf01a4009802101ba457c44288350fce223442e88870fe61c0c00583b11e3e5c546bc844518650596116813d0bee457c44287e7110e21846a88ffd16fd043e971889c80d3272c009c71f1252002e06e810f00d200847908721111a1d840b3800b0026048e5b88b35001a2dd2009c00b02ce01a40108f210e42223408783af0d122f6c5b88b7505ea2dba005c16701ba01a4010810f02462f6c7908721111a1d840b2800b002505966848d05001a2fda009cd2717fa0034691400b9e421c84448880b111a1d8442e888710c2221423195910bf653849a2841d08460de40f6854f0016004c68d8d2d1a22144c3cc881c802710f4006899719ba09dc19580130cc9)) (q (ReplayFast.packedGroup 6 0xa1a31fc66f0ce202341a5463380b23a5a316d057066215022f0c3cb1211176687a902f06be42ba2c6d1351ebe595c23984ed229d101e20388508b1319748aa457588e64b3c8a741e1816203040f041e7865e079a151c2a32a1d153613897fd07e9150e26685f30b9246522a0d7ff07e9140e83e94a88987443c7a2847321fd11b68aa90ed0d7a453a1cacf45221e11b4883407180e2160457f8395231101c61c98070888b5b5c1b9d6a70e8901c60388372869f111487e41e7869e0d4402b81e689170b7435c44459e8211a4881443d80b2601c016812a872f1c341cb872c88771c5c1964427a84614642139853307d10d638b82fa885f213c43093732aaa574a213c5192b7e52e21e0ca390b7e0b5ca414383ad663a7c254817300610de638094dc86cf09445c5435d8e2e0944a0a86a3194d0ca64408b34864f0b9c3a142f9834247ea17bd24919a90afe10494948573022c04382be855b106cc2c428f8bf62d1c9e8423f8e2a3dba11ac7150b9e3bda118d42310e63cb210ac6051fd9082e3788333066218b42148431006107d629497fa83d314647d240e3929a1b3a06ec5c927f9034e649880680170374069800b163e57b407188eb1e01038e06e8b090015037606980dd0016163c55d8f6b0e3e51d44618f0081bb034c07187030016037439188870fba1fcc0f481f50416163c10a8e930a9647245678bdb15450856af788b71e01082e00580e301a603743818723110e1fcc427854926e6122a0fac7030e46221c3f9871f2e7a5b1a0f4c00b01ba1c0c39188870fe6038c38f8c3b1d2620320c6d8631b05038e9ce80e30016034c53787030e46221c3ee8321244e4724104818d284a1a1c3c0854305662a020c6c7030e46221c3ee81e92391038e4ee83b30016160406e80d3031a48340718c151855038e07180dc83d315349e8418d81c62ab2091c7030e4622143f3832507720d940ac966281c71c0c39188911016221c3ee89f281bb1c7c00580d3119a21c46d28f0115cd034e2c9800a80d3140c3c440378dd61d12009c9f51471002e03480370016034c00980dd01c6048c010823e824701a4009818d01a6002c39388870fe62cd45b58b4b254205ac8998b6281c701a406e801301a6038c01081e90e4e22343b0812283d301a40698b6481c71c9c4438b4b16de187459a40dd8016034c0c6801301ba19fca6f85191f1e592c0718af718fa3a643c5831909ee00c406385d9096903760348013031a034c0058727110e213c5b78b6b0a324dcc2e292a13042106ca5e801928663cb2009d39d001608c438f839b00165b240c680d300d21c9c443884f10c2037400981e90e322dbc5b58a710d121e8c99092a1143a1274b17933b14ee09d42cb82b9057e0bfc024899d0f7107a6393888700d221840c680d300162dc45b59321093a40745ba40139852004a0c6c06901a62db206ec2090452507c5b740d381ba002c069818d00420b620c6c0d3004201a406e818d19ce1c9c446876117f6347c0068d1a831b01a406983b10016089468680a30d1228743d18d2b1025037653280d380d2002c38f839b01ba034c0c681e90e4e223444887611016226497a85cf046a45ccbbc84c31f9243320f4cc5d1572047c4938cce831b01a45608cd718c6059608f892681a7037438f839b0016034c10a81650cfe537cb0a95c711324bd42e783072ef2467cbfe81e882cb002c034871f07361c9c443884f01a608543ee805f26f63362069c16501ba01a40c6871f0e4e224440580d3001506363938887109e346483b941e82cb01a40058ce706b6339206ec00b2d921fb40348727110e1f746008cd880d3002c38180dd0e42221c3ee816500d206340fb8021055a2f220c6d257239101a610580dd02ca002c147806900420b6438187211122202c7288d7307721abc1ec4069851e082c06e81650e061c84448880b110e1fcc3ee800b0e3e0e6c0fb8d8303ea529c4ef80691ae608d4889859703190a3e14780210016082c06e816505b20894b6487030e42224440588870fe61a2482c8d72851f082c06e87030e42224440588870fba401a11dd1b928c5082e0b280dd15da002c105802105b236da105cec503ed059600581650393146497a85cf1cca610495a416581ba2f2453281650e06037439088911016221c3f987dd03ee0c8419e81c903ea277c40f8ada83eb207c54e41c983ee207c5764165939605920b3cd910255059600596c9061e504c341870301ba1c8444387dd0e3e07dc6c182092246082a06ec167039207d4010816501ba08fc00541c981ba07d4116802102ca002c09e85f70476457c44388611aa21c7c5ed81c8847726cc79241f582ca0374381800b0e3e0e6c390888d11221d8440581f502ce08ec11f9113025a3f94a528b332a9a0bcc34583d92a760edc97a85a8847f08fc14782ad91323ea42788a111cc90a3e5e38bb9184e3ce211fcbcb11323ea434280b309e23d5211dc16502ce037437c83b525b107d63818721110e1f740b28b4f14ea47220b2c0dd20fe05920c6cd832392082408b89a32a7905960b3871f0736063438181f50e4222343b080dd00160594889823b25ea22641db868b06b627040e38e6509fe1afc156423b8e3e4c4c2d4416582ce063438181f50e422244405800b02ca08d697a88991f520edc27893f51cc905960b28c771dfa) (q (ReplayFast.packedGroup 6 0x51d4406812314f51806005838716fa2dac5c78a7b237e51341dc915f064a09d4a04889102a2055c40583d905d62cfc77a875b1f8d0e1e2e48309070e00da2e6c0570712002c33d940316fe2e445b68bcb07722db438195291681161e13a816b2ff115feb88812a88e31234238426b80ee09aa2b9c60d275e420c328454d9f7238922a1c9c1171d090e39b85e5048504263d386af1e0903a69be8109005e03a22a0c22d027a1bc41a945378a2a42dcacc83190eb6486c052801b03651446a6f8f5b00f606ca257d85303be17d224cc1750b6911c624784d2884b10940184465881212dc43b8df7096911566bf827718b1114e3ad979909a50c76a74831d01e2134a227c0490b522142224cf33088f184c212d4f508a503a630980e888330b7418e439388ca0e4c898846b224d0e4e2388467228506ce13981b304dd098e33d92ed0c9e19b212bc9c7127d08f6289867b09a507e6058825483cf168438785a88213116ca1c937d018a0812074c67729d619b2038c0c1015e0c7202bc587075201341c9890100ae2be40388f6907960f3447187950c0101c61c983a91202015c07481e7045622cc464835102120414b6d8a7b00ae01341c983a912022f4457c8449026e079c116822b01d222cc464835102120414b6d8225219e55c411e8bd517be2be422480710a1e17442f685f3018a07e4061820904ae38f41318419087e0bac1f584431326337cb0f8c0484c738f44268859093a40745df4257a83e4e3472f423d80ae01341c983a912022f4457c8449026e01c428785d10bda16042f981c701d2079c459822b11920d4408481052db608b437d82570e2a1bf408b820917762dacac8823d2992387212bc9991d2e1744c0a91b883cf03a41c983a91202015c57c8bd10df60d5c8d386ed0de20cc44cc93030a823eac2e88a090be503a61c9804d0752240402b8af9005a007409583510de61bb4378860f12b2266425783cb079a1744223874124de079a038c8e307ea0c140384057826e240402683a9072603a410f822b00ae1bb4389835104ae00c4797810504c633f42a68305062a01c4abc8bb884af0ea41c980570e2a1c4c0748901009a55c421285a304ae0f2c1e6845488930c5ca63851111c51096016839300ae0ea4376835101d208ac095407191c6031c24583f7036e1d1a02bc39301d204dc10f822b045a2404026957107521bec4ac83cb079a015c03880311e5e23242d1826306a23a5c08491b911761264227864d11c60c54138407180ae0e4c1d48901009a55c40388cc90b4626642238fab084a1242038c05707260ea44808959079a0f2c074804d2ae2098c2d184251176126a02bc393120203a409b821f045608b4ab886fb00ae00c479788c90a72518c03891b880af0e4c1d4890112b20f34026802d089214dc0a3857f00ae175c6648bb8895f184c01789990a861ac425797d28a8725644cc91b30a85098e03c82630f5a238c1fa425799920fdc1fa830504c6095a2a1c6b1095e1132261c7150d62564a255c1ad20bd128eae994ed0cbd11de1318ca288ab109445d84910022111c66884cc88a712ac976444d8c2619d221fc48d04e1106645d866f0999101e5e2959117910d1624684d284af07440638447084a2e8a074c6fb07260ea41ab90570dda1bc419896b7120203a4981804d00f21bcc4cc8447084a128c20c40e9872603a413941e7884a1062074c315060a0e4c82b86ed2d6e240402683a90f6626642b9844f2f0d01c60108bcc80af266422685df0afd01361c9805700e2098c02683a9233a0ff2038c05707520d5c91083fd00ae0ea41ab804b01d1015e02b878907263da437d91750da2015c1c9878901fe3da416d8071120a0ea457c80c70b9a23148f74131880e11da02bc0572d86015c038871d07260cbc098838107521bec1288dcb026e3532098c3a903cd015e1d4843f0c5a08943168789072601c41d4872f02620ff40ea87ab00ae0d4437986ed06660cc4941839300e20ea445984550a99015e3c481310e5e18b402b83a907260ff40ea87ab00e2087c498854d0e321912098c72f026201c41c9878907520d4457c83050c5a0ccc459834507d6095cb0e8e65026e1e621a2c6ed0de60ea41fb81d5018e1eac2299282826318b41a28071075208b426187150261130e3c483930e5e18b426183eb00ae04ac01683a915f2486c09b85430a16238a261c30507521e241c98af9045a015c03883f723ee075406385cd025600b4219805f09861a542be44c390d6130a316c789072601c43dd890120ae1bb437983a906ae0ff431691f70c8b191494147bb860a1e241d4890117a20e4c3d94789872601c43dd870f8e1e1cb2322c6fb04e6015c1a2821f0f121914138462d875218b23ddc3930b521ee6a9191128f67415c137833104a91eb68d083fc8f5747dcb3c8146880f101c21941399fe204e47af4589a29a162486b47a7a8a25dba281c5032cad05b6876906321ae447c0b68fa68ce319c478b4799913213c47d447978cee1b4a3c4cfc1125e00c2363d37d28723de223bc6c708ee11d42388f5c88ef3d4423b91308f0f57bc2c88a9e8eaf42044088f508da3070c4d646c7a26a453c2398f5e8d5f3c8c78b4575a26a595c2ba8f5e8d2f238c7d746958bd6229a338d04908e640fa337d21b248d0fee879911283c307841fd464f85c6) (ReplayFast.packedGroup 6 0x284497186b90ed91e7e19685c9017a1bacbd496fa8f13265435c4395872a017a387c6591f4904ae34e812b1c11115672d8e5d1cae546c22a8e5a8da31b4469446d589ee1d02368ce5b1afe3a4c62c46c58ce619b435993de8d871c5c1bf97af0e891abe00a8e2e8d374c548e046959c2a10e45e3423b8a7208ea33ad7f11ded19662e4817d0cb259da259c5c92bf61bcc37684b2864f0954bfe83268cdf179cb3b46598dd65b6a31fc5d307a518ce8b991eb0e8518461e98a348c07424c2d185790c06054ca88817f1f023142301d5ff2c824634a8880c11356270a2efc1b50e8915e60a590932d4114fe56f8b31153e2b2c578978f165d143634e86cf097619b2259c15b2db5105e14391b30d661d0a1b9c6c306e5104e0bc81bb037a1d12118c0311262040c2bc40158df6005402b8dc7001619f4b3d41538bba5882095d2df0e810086b238fbd1e3a054c8004015802a04ac49d8020825700541188e1f0e6a46041188417002a1c7c08cc429045a0e249b28059065e0c6c38b8bdb1c3e1cd43d786fb0c6604ac012810306fe0f4425984132c2a0462259cbdb0a45104e37787170206365c2d484130f324a0c732441792760052118c015045a015c798800a81d33f1c7e24015802a03a4010869b0cee50dc89141239b26132a074c01514ca105c00a823101d2048c38e8681065e015c37d8e672c2a61846a68dcb30564b1c10d8c951b26005c1a7421b8d02145485b83190435105e00a823101d21c7c20b85810a1a424a20bc0150d021c7c25985a5082e1464301450d8df6299421d875e8967005434080e9082e3e3c95691df0632109650088d6882f048c44a440b88c2125c281805e880f168c308434f80520234055965b2eee086a1a5c34b08490aee31f808b069612cc0184231802a19dc07487171cce1a747e98e0907a2079e6c986ca82333d6c06340e98246005402b800b02321a7433b86cb04561c7c39494af0a321474219805f01d24f5ca9181e7069d046600a80570016048c36283530f5e002c33b869d02321c547d18f8b0e825f941e994af29de10f4229411980161a7438f8879295e169421e8231177103ee34e85190a1a03ecb0b86e91c125cec3a040fba7be46cc06085e30ffd005607d80150ee6008200ac0fb0e2e005415d8581065e048c38f86fb080e006c00b8019003a3ccc30b82ef0dea105c29f81191771101e00a82bb01f60cbc09180570cb21ebc104840708165e34a6488e088171c7c07d82bb065e048c3d7821f16ee049418d87170b021bec799840b12fa24c498793432c06173c2ef9523018e145c248465981f61c5c00a82bb0b020cbc091871f00ae1bec32c816706a608245dc8119080f1c7c4068b09160a369461d84071f7119663268417043e5c3a18dc717079e09341be401581f60cbc37d80150cb20c6c2b8871f01f60aec10f822b0c9a160402b866f015602d40ef93fb177119be38f80fb0576087c115864d0e2e160419786fb12fa22cc377814312f215e232cc71f057600541048b052992363a326c7170b020cb484995230bae14d4a02891e802b0aec2c080fb065e048c38f805726ca5c3c3d78417002a2ee450085cf2df5005638b871f2126369461d8fb91b1e280437f801506fe0edca9444178e2e160419684172125184e1c0884704d1101e13b9580857703ec1978123080e1ebc15d871b04a200841be860d1e965daa15dc2bb01f60cbc09184070f5e082402b85710e2e184c6d48c3f0e4e112c71a46138c261b54ad146138e425644443884f271a38e22b8c3b10df64a2a15dc0fb0e2e0cbc09184070f5e087c5bb8127024a1c7c37d82bb069213569bc948b2d650e0ea02838286931c5cc08824d2226168ca0e8eac85771ebc1d880570df60d249ff82ba86d70cbc37d8827095a0d4c10f82630dde1ba49af8a5d264e0dacb22440781f60cbc09186fb0e2e101c12894c500421aac1be81bf0c1a19642b88002880f03ec02b84070e2e184a203c0fb0246101c20b85d710065c446e54407880e1c0437f8bb0880f03ec0918721110e2234427876109aa11242038bc9178e2f1410494e12e1e106c39a8bcb0c8b5f648f08f3889ab13541c38bc489ab0cbc1c38bc7271a209c26a462d883613fc8d646138e4e2e3c59f844b17811126c2a8a010b9210d41e7933930310daeb7783a281f7015c00586fb01f60ec494543498b925074afd8f33005e00741b540fb80ae002c07d844d06921122226c7130d56183430986508893015c07d800b070e2eec5be8b6b171e0ee48af888711221fcc40583d9167e0bcc4ef94c917ad03ee09180570016112407d43c580ae1c4c355860d286e184c7998659005e103c22691b3078911261d8805727fe112207dc0fb00ae3b7a309c6ab0e2601b4bf2874281f7015c00580fb068f5e9c5dc40fb9e4203ec6ef8d011c2644f41a385cc81f71c9444388850fce1fcc07d4587b062161c8ad460184ea5fe207dc00b0cb62dfc5c88b6d01f62f2a2e6c5851ab115ce37f87031a35153638986ab0ae5048e09180570712002c2a68a6510f22ee2091c0570712048a2a6c38900ae048c2e643498b021c7cc238da52bd61534a3a880d0e060d1e1dc952881f71c0ca268325237e0ee4c188363281254a40ce80fb02de1e7c0f741238df6002c38f867b28064a2c1a38349070e18042c098471b4a)))) (q (q (ReplayFast.packedGroup 6 0x3041e88a34843f2314071889d0be9086e35596a484175d8c09341f98bca23140f3c3cf0e8907261e8877a837313c42778746804723dc01141759446507a0adc11b0e26056c35a81751df223c41f493c482eb17742d68167a36e031a0adc7410e86176c2d691b71409049e35986b1018d049602288f082370f2cb4441198e060c943b241018de2262206bc52b1755015e02b8d0b0e0a34ba02bc7070e123882028c4ad0551007650383f8802b01441cb8051003a1bec0808119002a14d47a9940500a20cbc37d93a11bd6015a00ac05102020cbc37d801d07124e8400a836b147a3cca02bc051065e1bec02b838904a253149d081432d9e371c06b82ef0e6a1c64128861306360d9c891843d06390466028801d02020e2400a939526ca248c06b410180ae007408081190bae014408d87191e8611442bb411b8202007402880570232175c29a8719307216a42288b3a82334bd495081bb233d0406357801d00ae014444c86ab2b8e00549ce8118803b01441cb8125003a0cbc0288251298a1c4c1be81bf002a049c0a480251e922f3200ec0510e26059c093812500ae1bec0dc83b127fe3ccc017802d003a14ec080822502ea0f02080c01500ae014409281b9024e0f14729811b1c9617ec0ad81008373049c3d641758d5619f415d4167802a38bc093c16700a2049c38d832f024a0944a6286fb16f2042c794416780a2049c38d832f024a094400a962b004a3d245e1412780a2015c0938051273a153402b84b1002a046209cc6ab11b201b4aaf82810c7d049637d812522f2015c00a8139071204945328051126a392c2a68e530a7e17ec0adcd211c2a35dc6dd870902cd04e6092838914ca01441d8801500ae1bec39b928b0d120464093c7130841049600a8bcd00a20e24389805708420daa08dc93500a104265e3868d17910146ab8805081f710ccb2d40e3918a133a028c01501c603ec0288a6507621bec084832f16ee387cb878127043e135471787150f32046c7d48e6500be4b4c1b49221114d042602b80fb01c6014453282d9002a08fc71740fb80a20ec437d916901c6014453283b1002a015c07d970f0412042402880fb16ee0494197812707625c3c10f80e3071229943268348821336c47218e3d1ada311c72082f32c3d03ee00a80e300a2299402b80fb021204e429f811902b6393c70a8d771b7634842fc870702cf4e2c29583252415046608c8db082b71c3c2e486592b8504667218d6d1a2e311cbc78e40821341fc02840fb802a014453280e300ae0ec47b9811902120d441ab831f0666082407d81391c9e200470a41399b861b44a07845481f71bb4259815b02ea064c0e380fa821301441d880e314ca005402b853f0212168c84981b902ce099409c416780ae00540288a6501c60ec429f81091c5e314484985a30df60d5437986ed0666054c52c81670af2099c85190d7052643b20b3d6df03ca03b43014119845a1a1410583548213015c00a80e300a2299429f83b11ee6285c08c8355043e08ac1328109131a17242d995fb095222ca084c17501f6071c0c9814f021103ee07d8d17064a35b208cc0510762285c00a80e300ae0c7c37683330966056c0ba8193038e03ee6d880fb1a2e0ee46b640fba9aa0f6c4058e3d0dbe383a071c57100a1037e8f484cf0a2e601a028c7a706a61a040288225075e4e14838830f0dda1bc419887510a1a0b02028c3530d02005402b86fb00a21eac5e140778d021a747e98d9301c5014607d87a700ee0cbc18d83530df6072406f87170d02059c00c805900a21b0c26984d107a2147448c40df8f4e0d4c03b81c90232037a0e4c32f06361c5c70483d103cd03ee3d38077065e0c6c38b83530d021bec40193650a82087c11581c901f661840f38d4d069e10320f3c6810d3a3f4c0f341c98d0221e4b8f8617069e264207dc0770f4e4d94115821f10060d4c2a08717065e1a0437d80fb039207e4a579575043507e62cf92d300be567c1c997c728c2105426841c98e2e015cbcf842681f71a0434e80fa80ef015c00a8353039201da07dc0fb0d9505d66e18d7f1cae34a43688e5b29aa1c1c192921680ef0d4c34087a7002a1bec249817518a2168c849827f10f25c7c525873700ee5f9c1a681f9051a3e0418c8453295e145446b95f10bba15fa229c68100be10f422e84530a0501de00a81750b4609fc52583530f4e119485b94af0a2a01dc353847688cb09fcb8f8175002a1e9c34a427f8d5e05d61a987a700ae1bec28c8f8f04fe1e7c7ce8fa50b4a1bac50890b72db625340ba96ae84ff09fc2d28537295e086c34e846484ff1464340875f095e1a7418c827e89271a041168bdb2c9614421a9d39d06a5103639a897d00620d2ca45840d2f910dae00a8bc286a71e9c1a9801517860dac2248bcc86a700543ad8bcc80ef5c7c1a986f306662324b748077085a017400884bb09251d6e00a80570ed907e63ad94e900a209a40fc80a48d2b11742d28aff17521a5488147a78df659f43d347ad802a2f323d5d82b0e6d1e9e02b801507121eac3d381c983922f323d5c015179a1e9c1c4801500ae0b641c38bc28f4f015c1c480150df62f343b68c7d0a323e3c96c869d0d4e109c2e4879f1f3a3e9409a86eb216e3ffcb6d44278a321a0421394e50b4a1d6c10d84651a6d1db65e185c90f3e0e1c09a85131f4a) (q (ReplayFast.packedGroup 6 0xb1414980632d6906a6a688e2a834b06942558ffa834b06940d4902e82b719ec8f5871f0c32168c20a82d08263176c35a93fc81530414b1e401d82620c240e78619003a02a433d8731079a105c1f383ad0e3e056c260828d2ada4af40c1823a851b1c7c0bd823b8b461054889417bad6627f44fc93a90475056e1e683ad03325bd4082963d051a05ea054c3e7075a3b4c39b401d82620f3418481cf075a1c7c30c83fd0a3a02a4398867b0d02007404d84c9098e1304502815b0936073c38f86190e4e221c2b281932ada045ca18802b22ce4af420581830b4615d435a846c8aeb1c7c2d18727110e102c30c86170dea1cec2364565a3d6073c38f86192c5a4ea4015802d22ce060c2d185750d6a15922bac71f0b4647ac30c86170dea1cec2b2c46d0b1239420c1c9fd0475056e04d8a052ef20f2c1d6871f2af217542ed81830b4616cc375815b0a761d04bd8849189221c7c227805e803b0eb4bbc83cd0e3e0664b7a9431020a5b84b1e817b051a281400e860b0972017c2d495272d6615d2146c5db094a13342d986eb1f5502a60e783ad02620ff428e9779079a0f2c184871f0e6e0a3404d8a050152126e2c095232aee424a054c1cf02625de48da849b075a4c641e683cb06120ff428e8737051a026c5028fab0c661c7c393888701521a2c217819f83ee187462640a987aa1d047fb84f509f2168c76e90d31d4a3abc7728ecd1dd6019c0cf80a8851b0eb41ea871f03325bd408296e12c7a04bc14680330b52549c73d8ea51ec23aba24dc3cd0936026c2818a0489370eb42b2819882630c240e786190261102e3ee8cbb0c3a30420e6d3190e8a1d0c0de82dd107e3cea098c3ad07f20fdc1ea871f039a545cbba8315062e0c14133840b013e193426484c70262125424d85a30e2a114451a41318e3e017c2d481308c9b1cdc98c8eb11d7e39fc3a280391ec201141b98ea688170eb41fb83f904ce0664b7a9431020a58f432680c32e4606f42d18ef90815193620b817b037212942664649875a4834284c1d703a21a24051830b2402406414080c7094e4c94b04850911b61ca4a694643ac7e04bc00d86a48c7f1a048da4613818e22eca0340df895a19ec04d80df02bd182e04d83150a2e03ca301c71f2d8e22042d6c593155915fe07e8a948af312b40b885b68aef0fb465b4565adea0414b1e91e902f507361d683d525160fe4a8b83f704ce3ac475f8ed51cfe068401c81cd1ec205747538e952c5e040cab64309839e076c18480a32a565bd42a081bd0a7e0d32184c1cf061215c42e485648ae324140ed83ad23de3084410850b0d2d0c261d6867b251645dc37083090a8215962e885d3082e296c502809b0699150648291ef1842142c478453f83b6028cb7a81bd0d12241448385af2032296c17080e28a6f028c34481db075a58fc900452d8bca3ba228ed2650e96064a288c1fb0ea114360dc95628a0719ec093975a89ab5c7c2e292e51e29073e00a81ce86530d1c02f41ef868e002a0e7c50306522204005865b09aa14342888b7d02331c0c39188850fce221c3f9912f07720d8c8ad81192cc6535c0f7815101b21f0c3d481ce8a230ca45c7450d8e061c8c44387f3070e2e442c38b7e8a071354381832900162d3c5a68723110e1fcc2c38b5489ab2dac194800b070e2db2232d22716d91156306867b08aa12b4b8f98430c925f2c1418031075e1ab445d8f7a868f1a74a574329802a0d1c232847706522db2232cb5706530ca41a3846508ef1c0c87d854f27a111965b18a710b260592194c329075645aca95868928162d542e4976706fb30844784329868e0df42328329064255fc5a0446596ae0df639783470bf618641be888108ca2cd47fa854729810df61a385fb0e5e11dc1be44a99f6a017a1bed519169a2d2c5a9832506f911de7888a1d16a90d1e1a3847709522f244c9870324ae43ea254c4d509521c0c5b644efae62182a254c4d50e462ee4443884f075612b4254928b08361b9437186232dd22974a4f97cb04123c0c3d1800089ab0e1c5be8b6b0e0612ce07e8a7a88ef07dc23b8b5689530eac34484ad251647a4a0586e10dc60274339828112b9124e2618f10868f12a42498881168a22042598347227912ce33d8881167e5e9c256983b1e422dfc5e391d90963153c1f644a996ae124e2498881167e0e1c5a2449383ee11de1c38b5488cb160460a841488ab028421691e888a75b241da443d94021c5c09387410ef6174467b440d8e2e280434e8fd31cce10343a0442788962fa218dc3c90e2e4c2c2108fe9071a1acc126831b143d10861c6825112ce57f4bd74417862a0c14bbd80c6882b57ac582888118550d26bba834907f10ebe00c83ae881b1a0c29643c58d0e37b21e0c48d137503de02180f6875f02d478343978e2a564a1c4d4a10e810df62c28f9e86f71a2cad4436b85d20fe21abd76d08290d563a0932b0be50d4ea0e85c9119d0d46afe97af06f50d3e2eb930a869b076c43f89f686370e3437486f107920c6c51a434983aa269a199c3c90e2e2562198c275077d0cbe5f58ad518ed0c7e08f8ad2824b27f4092431d995e1f82177c69d2d490b661db92d0859b12b4a4f97cb050600c44c685b914ba044439c42bb90d24b82154c2cd112d0a3645d84d284ff1d0c3a285650c8508b66c996dc8457105c14642258e2e) (ReplayFast.packedGroup 6 0x1be430382330599131e38b8a011d150cb638b832c8983004427695d509950cb619681a91f4912f698985132e8e1a142158f64895719e48ba449b8bfa49fa248c6850c0e490425686c488ef3f6c33044718cfe537cb258e99006111b611782512c3a2304b288e0484a7094c4c644618e2e38248d982ee83f31be430381f8889b0eb4199443f8c0e5f2a212c6051d32592220ac44700623814218924088231a2c205c607293d0ffe6d382f318790ff6b8695d50c4d0fa6104961e872f10a421888c086ff1464a724335883647a2197c16b0f0903ce04e80f286373d9c7e382991f9d05d63468174861354bc64d42d1a6be297499381bd26460dfa158c4fd0bc64c2a146c5dd26150a2e2e384a53031081e216809f23d1051e22383ad0cf612b400d809f04c647a426786ef0c7e051c8c38a5c84070cd412491990406081a142c4ff093a497211dc0b10cf60e1c04d84ad01c508d68f484ad235a0274beb9185303107fe8cb87a509a107e62568f3c839b5264a5f920283970ccc39981b994623fa41e484fd14022f94212831b018d06ce2928681013656fa0d4ca010e2e07e20d2c0a1085a616207dc017005203ea0cfc69d0f2e38243a081c31b25056eb2c9767018d04e604597a48233073c09c869f023104e608c81390a3200740058879002a056a0c7c04f0865051e21998072b1104e600e800b023219ec5264119839e051c09c8119003a002c30c818b0a260ac20c5cf7f002a5274b0484a70152074c0c740a981460ecc9c780a90329051e09c8015028e57bc4408c88828f005400e800b0232186409c84151efe3c0209cc139039e051c00a801d0e3e0e6c76891788273051c08c801d001604e40e7801d001604640a38f7f033e005433d871f0315067e0e985eb2c12129c0c7c89314320a0480c418b81460ecc9c78195020a58bca18963d30b25274b2a85a50bca12f439b4147803a1c7c0e7800b0232051c22680150736444c2d2818b03a608d20c5c5a5002a0e6c38a8e650b9e226497a851b13a61accae88f4d2ffa006c9464183846e07ec9614147803a002c2a6801d0e3e00541cd9113003a005408c851308c61c7c1cd800b0cf6073c0a385e71da64a2c7f3818b2cc212348878f45222a4f64b9f4147830604642cb801d002a002c7bf8513039e1c7c1cd867b2ce605347698737031e049c03c814708361c9c443884f0c4640c47a290b520e9063e28985f30ba259cc33d93af22b2063cb30848d087e4f84137418f8136027c0c3818f018e229414287432c9a0d2a0c1c119003a002c7bf80150e3e0e6c0e786150dd21b8c2cb80150cf61cdc22281832cc212340ff81b28307185437886ef013e061c0c78115069505ee3758ef6823300540e7801d0232028c38f839b001605ec25691e92c12067c0c18489222505ee0d2801d0e3e05ec0c1c39b039505ee00e871f0736002c0bd860d222651c42d1417b803a1c7c08c839b0016073c0bd8209030505ee051867b0b7e0a0c8898471036504660ad801d001612b430187270cf65e9cc1d811902f617e465b4119823252520cfc1cf003a002c0d48723034a5e9c0cf41a98e3e1c0c2b984ef1a0106966868ca90a9644ba0cfc8911016221c3ee8ddf193e27cc6804183a992525465b417b910e15dc7908c770a8a5fec63141199102007460d800b0cb6186483b81191819056e61e88811951007600a801c828f145c8ee410d814619ec90083ad0a1258fa07bc9450da900f62ed966a803b073c30c801d007a1924031c68928160eb48da917b01464e3cb7a810500c607341fc4063ac5a527c39f8a5c807b0eb4344931928160114504803c808b40642888a38807b0eb434480a3271e5bd40828642803b073c1d6801d241a075c0e8803d0d020c5c46b93190bc21d0a01ec1cf075a007490681d703a200f48da9319008a049c2818a050e8501160e783ad007a1cdc18486030e3e011418481cf075a4c6400e860300c60eb439b83e91da501162d18ee8807b0c24301867b007a011438a80639f461d1434585d70e4e221c430819f08064a92022c619061219ec20a8727110e01140b5819f29a21fcc30c907708ee0cba022c0f7039e00740e881d7075a4834184803d0c3219ec02283f30e3e168c20a8727110e213c03180c702363c844468761032e045c2058147021a13fc25c86bf0d161434aa58742821b2184086884308d9051e0fb861d23b2303a086c84f099a106c6fc93730b7238aa07bc1cf003a07440eb83ad241a0c2401e86190cf601141f9871f0b4610540a68727110e213c03180c7023606240bf84c9098e13042488461005e0ffca7a841121a616e4ab181a90d16427c07b8c3d10c2187414992a503ed03de81090df1fb203dc8544063839e19ec06281b90516018c0bf815b018a12940a3406380c619ec062828b03721864abc810d028e056e266841b0c464dcc1048f811899051e4a2926f0e8d0436264849080c713e427d8746808b1c7c4ac8715047500f60e783090cf61cc400e81d703a20f5430c83e91c2228148f5804502fa05fc01e839709ee05ea01ec71f0b4610547f08f911f32432c86d803d0e9d01160e7801d03ae2814184867b23d638441f483cb0e620eb490681d107aa1864abc815b0e2a01141b48fab021a15f42c08063035104360a3810d0305018e0d290cd21ba41748879031222a))) (q (ReplayFast.packedGroup 6 0x48c462d812b037a397c13b82a11fb64b420dec12b1cce1c5c34e86771c1208143a083d109ea01da095c015198e04dc72b95dd24921f6c9188c5b00ae3724697915b1d2609d472f96170cee1ba4183812a826f393c00a8057026e39847db83b51c7a297c2e495fb08e104de02b8dc9026e316a0ccc0571b9204de1798137076e0ee469781959c9e615471e4137802a331c02b8dc907b220143f992d104ea09dc72f86072f9638f202bcd85026e015c086c6870df2468a02bc1bd067604dc02b8a5f021a2f6202bce57063a397c0ca849d002a331c197819900ae5acc71e432f865e38f20ccc5fb063a34bc4c387db03310cbe29596b31c41066640f8b2c832b395c7278e5f063a38f40cc881b032a4dec2958dfd1c4217142cb974909a9066672f87f510c6574c34580150b92331c1c4832f0e8d06562fd8d2f064a297c40d884b26f6015c7808dfc826f2f640de8e4f075a316c52f833b1e16395c29b87e10fb61f349188195026e19ecb2191b5011e026c4b2819904ea26ac09393ae832b393c62d8e5f032a361229bcf0b1cae0c74a538d2e89571be4255431d837a0cec5ec83c909fa1c5c72798551462280452d831d069a49ec75442a198b609dc66395dd2fed06f600a8cc6832b0c8c13b9133074205ac1db8194826f04dc29b81170ace0a8401281bc8acf04dc66383ad142e395caee81171b0a60043f088531bfa107c31142a1826e331c0ed85132b8a47bc5968e211b1e16f429580908333331c52d82eb03b60eb40cc938f011e316c50b8e572bba0a843e591bb2492361218ec5671b09065652d81db075a064c08b8195011e0bac5308c5b142e395c108831d0685159e66381db075a064c08b87f10fc21f3452d819505d60c2c0478c5b0542285caee8e56897b509408c9496882b0e1c2e486890dca1ccc37085b505f61d140dd82e902b6231404e90f91f4a03b415e431b802a07da0a5c3590276118c18d84bd2baa1174276802d029619c218dd04714265b6440a90891fd605747ab40e9863603a2101d10b122e5d8c00a82391bd210541c69763002a08e46f4871d0e221be4012801b005e080c2ea85670f71175601888c12bb1171e2d497bc804b0f241c6934114620e3400a8239004e009404680b50292591413145898c8a07da066c0cd1c06005464c8d5306461624104924925fe1f94448872313364d422c4c0cd1c06017c00a8c991aa65dfc6fd86ff01fa2bf2226d09129ad033622680cc8a47425481b8cb8889b522467d83210e1651cc2c08afd103e047c6f787db276e1f9c03491c70a5654e4048438f871e1132066c015193101a62c480691b16171c6e986f90d0a1cdc1d68b9a80d301a40668c2289f709dc86287f080d313ec03489ef173637446e785c90ab101a60348dd70b8e374c27d85231baa17f41ea89ef19e2002c1908ddb11aa1a2c0f88d4689f7033461180691bae351c13b84fa819b171c6e98ea3173501a62ea8dd90a4637540668ddb00d21bfc391888d0ec255342ed8c228bab1a742ea40cd8b8e374c4f780cd1bb21a7446a40cd8b8e374c06682f30bc503362e38dd30bc209d4907870b0cf2181c37c94891e624bac39694df19e203344868fef04ca2bcc1b98d832c021f74b2395008bc3171c6e985e10bc7442c61145e1819a455c3e591bb2492351a066c5c7001e374a034c5c71ba6148c6ea89ed13d21a2cb5282750baa376434986910bb6308c17980691bb647041db83d9100a1fcc9688d4680d30bcc37f872329ae295c44388910f92202c14e881d019a01a227dcdd905e613ec38b85e12912376a2f0cdd90a46375437f97348bb7171c8858dd28bab171c6e996a50c0e5c9c2e38dd303f707ec79845a7896e4baa2c4c015191d148e02f84250a46376cbe18c230b4e376467885890d160054ac28c8f1b16553443787dd1e19148e67880152efe148c64745a78d46162600a8c8f0b12376c2d385c71ba6541c9138cf08b8f186402f45a784125dfc02f458992b6017a2bed7a31402613c0634577844226420fec1fd301d04160cc8195020a5b82288c70b2fe214448744571a92a275224ac01d00150a1e6f2849483f707ec14393e12c621a8433b86cc8a8309dc14d9361254906f61d681bd0ae219ec98c85408ae315c40dec57713fe06f22bbc3ad263226840de809b0ba2174c4718743018e0b7452d41bd8aee076c1d68195037a0d322b2c53f0ac915de2e48564892312b499284908aeb1a148f8451d84221472142c6bf050a197a119ca87085208ca2b9c9bf08b115962b881298af204a22a2c2110646247228ec01518d90d3e2c0851d0a8a0d3c7b545458b0214741ac801d1e9e549c00a85ad211e148e10492268a3b17142f84517816202bc1e94511837e19d2286c1b5036e43a2284c5e72d5e16d2281d1c12fca52b222fd39708be13b42f744fb99e25bfc6a344ef8e1619bca3944c98e16184406185d3059912f622f845d01665eda1fdc5a123120fea203d39727c61d02184c309272210e458643fb8b4e0fea11cc38d04720d4638b83c906a24c2a11cc133080e096c8478238880f04cc1c682391ff249c41c68711097a101a11cc711071a148a0e5c30b1cb104ce1c681cb0e220e3438b83331fd20f24985844d0d160d4421082392126168c0998fe116b6525ca1286ff11461c8212bc25714d10b363c494ac8467) (q (ReplayFast.packedGroup 6 0x2ee40288bc5039e2f3438592971722114c5d687090272177405091c10d1604440ca8b910e6600345b68b5706420ed40808108832b06545bf4111801a073c5e685fb0bf22f24b9c8bc6821300345b68709177214a436c85310a664d7c2dc8bc9093a197c431886723761fac40587f9022104065bf800d16da1c240b5827d264660c437a87f50bee14ac42540a1977200545ab800d039e2f34385929716da114c5d6870902721774a3985a130ce2e44096809317960edc39f94f716822dfcb8f97e507a60b841d18bc90bf60654080903b2212028423f85af266904065d6800d039e2f34385809317963a74084914b0ab6413a050c0b728e63efc81d9109020211fc05097be832b00345b687092ff61fa49c58a7c827300340e78bcd0e162db41908bb90e8a52b43458ef7037616dc2da849d095a14a45e485fb2282574a088c00d16da0c841d58b9116fe0ee46c19831239240f440b83db042608343aa96aa80a3024c9498bb901ea14f45dc800d16da00545ab8321040a2d0439a94df01264a4c07a80511d3e2eb474c8bcb26be16e409c8bc9093a044410481950fc2217c80e8bc70e261814989824f2a0904468478781173e2f1c00286992039014600c809325261ccc5e58bb902d604445bf82150392014479841c9978e2f240848f8482732ee401e80930e6a3a64399801516ae2f2c0068e9f26be16e45e4849d027208240ca87e110be40745e387130c0a4c4ca828627173e15cc12c825b096e29142cf8850832b00346c18b6c82732eb474c8bcb211e1e045cf845d178e042435c8c7881eb3a6470288ac81272ee4340891501262f147db8471060e14f401e80a70bba1262053c94d0459024e0ca800d039e2f349c0809316825b24ba5839c812700345b6832117720a9cabf8bc8801b024c0069381179a029c5a08fb7178a22040ca40a7814e2f145dc8093001a4e045e689150d02272c38b8e6716ae0c3ca4a82090f46355448440a781263edc006d489179a07ac5e386ff0e4622343b0888703922f2c049801516ae029c5a0861d178a4a4c00683331721029ea44801516ae2f340f58bc70dfe1c8c4468bcb01262ee434480a7178a03d4a4a83ed05ea0bac104841b17921cac16081390f4612b41408283046a0284b8f8613075e00c2053d489179a07ac5e386ff17962ee437c92671722078c78780a7156507ae0e49489179a024c00a8b5703d62f1444094951682082434482b906ce0724a448bb907f616a4c1c41eb8d0a4a4c989878108da10920e4c38d172252245e68bcb177207245e286f90d0a4a4c38b81e303d618a49d98431072e15da0f5c6070c0a2f247878bc683c74a4ca448bcd1796024c5dc82eb05e62d0411997c304521cac5e48331178d07265c881e303920baca448bcd002a2d5c4408b410d12024c5dc81eb2d66168c8498ee90e6d07aea448bcd002a2d5c4408b41292a082434480930582028439582750f462f2c5dc849d095a2f241df933b178e218c128888904da1c9c03d858124d2424a0e4d489179a00545ab888116821a24049949504120ae41068bcb177203d45e382510ee62f240e4849d094a07ac34586c110da574a0f5c71b03d616a451585a283d707ac3a49839076e424c3e241eb8bba175c50c909321d907265e68bb92d662eb42d190930e02453479387c52186422c559808509c6036c0d082d510f9024e0498195802a2d5a049c195178e024c5a096c9175a1c145bf832300862f14a448bcd0962475207acbb90dfe3c3c52b83ed0c5a2f22049c33b01260f5414883b4801b2ee4006954d014f10445e4409397220e345c88fe90d160f2438b8b7f07562d0407a8195178e2ee40498bc9095a0b4437796072f96080413140938e2e0c8c1ac865b04ee17f431990c909f61984a0880f910c6219c0d3816f23761f3c3d091fd2d761fec3bc83c3014e0b24049829c832b0d64318871b032a2e441d58b4116fe5cb431983c9179209dc1289457071a429499390c9048a416c16787b7034e1ff20cac735177206545a097db16ae52245e697c3178a525410482512e3e2dfcb64871b03d62e8410c81c908aa2f2210cd65b2cb249f423e93c6839306545a09489179a5b240e490930e4d07260ca8b412f862f142fd974b17961cd45dc8887111a213c43087610c36106c142984f0d16072430941eb96ae2f345cf90f32c921c9c493860d110e4964427937a832b0f541488015076903d61d483ad16ad010e34386f9002a5f0c78d82291366088c79897272e261ba421891a30fda0814021948909920c9c05882ff1429010e751812d2e265b24aea8f31052218642d28aff228e428c7f8806706124ee40ca94a516b6496402188ad010607ac79c821901ea10143ac420584525c4cbe189b30fda5b24aea97270dd23a8c78d80151e62088c09695530b4246f47f894a516b6525c92c8f0f0d1a0bac8aa8b9f301a0f1422741bd914a00043a14195a94a525c5ad83bf24b104deb0488490b6504ae0058dcd1a660ee46c440579b0a04ac5ec80571b92065469783b9002a04dc663419597b206541db812b002a331c02b8dc9026f04dc08b87f10fb61f7491888050fb24b4209bc0a307664e3c0cb81c72d2504ae00a8cc700ae372462d81371cae577492487dd100a04ac73082f30cd20f6469783b7032904ae00a8cc7026e395caee92490fb6) (ReplayFast.packedGroup 6 0x546548045292a389a022cf0b001900f600a8165007a38bc028800d013e072c71380a30d1232a441e9494807b00f404f8051001a011400a92671fd20634372809301461a241d6831106020fcc94d963f02e204dc2528812808b00340288063013d00f604f800d00a2011401e80638d12018c933940b03ae07443718127293d0116028800d013e072c0b28e2f003a389a01ec09f0d120144006926728161b94370803d02a6239c022409f82ca027a0c6c3ad002a48341994165a8fe014209fc58124d2548a06cc19704ea50f2028c05101b2059409f8dbb031a394c00680151aee32f4191892b041204e408f8b22831b38bc0b2800d014647a46bb841b031a213400a97a70c7232f470a805706460f8a0c6ce2f292618e402b413f80a2036409f8d3d1b4e059400680a3002a320c0c68db7032a153c2a48926832b46bc9b9854b0a5d06368f4863908360fb46da413f80a203640b2813f0319064e00a8c76831b26d46b1800d01460ecc34f80151aea31dca4a820914720bac0c68a1902e234ac94d81970b9a071c08b983c831b358c0068a1d094a17349fb9608827f014406c8165001a028c1d98015031a32a4a4a8209027d063602880d9002a003434f8165031a59640a9803d032a064c10494c9196e18e42d68570832700f40a9965903250656a4a82090327286451c418d80a203640b2800d0a6a06348498150831b14d4294800d0146327c65d8727110e2234448884f0ec2202c0c68209002655244eb418d8c460cd42b84165801a3a8c6d98e4b1ade059400a8cb482cb00347518f4f02a30c8c393892713d64bfa09fc5bf027209d408b89d7032e511c40241398fe21f6c9188323076616fc51c827505d60e9c698816b038e4a6a088c015197904064c695f700610366028809e81431c5c7db8cbf1cce04f4377965902a6029a04fcc51002a2fac60696c702ca2a5a044c68122461a8ca5780fa80a302840ca8c1b0112312ca448bfb00a21c1c00a8beb181a0ee419185870fea1fcc8dd87eb100a47241b283db02a22a5a028c195002a2fac02880a1011252245fd8c4b189e0034626809f18924a4c07a81730a7a16e424e901d10c602ac8dd818c813f065462680a1181a022462585fd18360144a448bfb077200545f58323189e1a34afa827b04f2020ca3b821304121c2c0f1809f0c2202c409c8101148a46f41b98111027e09b42468487091e064c174914b209e44e484690ef01b245420c9d02322364464870911d20da036626c840101b2471454b413f88321a6a080c0a100a2022438581e32985027e06185dd05990226a448631032a00340508c0d002a2fac191805118362fec1dc81e5189207d40f5820d0112027c24e84ad189a17ec05581010d16574cafa886310ce09e48dd87eb10161fe48e483db30625aac0ce879d0f1e48e4120836306c21c24928813e820351cca5691c10a06194c2ee93ab090e09b2055ce9f073902260508195183601445fd800d002a2fac6068323077207940fa816b2dd61fd48dd91c9022e02ac080826b01110406006810101410226044800d014205cc0ca8c1b181a2fec1dc801517d605acb7587f3100a0f641758051064607940fa870d1fe600c4125953f04da121ca3940ab832a306c00680a1181a2fec1dc801517d605acb7587f3100a0f6417581730112014419181e503ea1c3437b96e50156617c7e580308157065460d800d014230345fd83b9002a05acb7587f3100a0f64175817102e61c3437b801b185a10b419c824f237a0f4c13f85a0813f02840ca8c1b00a2003400a8beb181a0c8c1dc81e503ea1c342dd85b90b6e1bcc29d853d013e06dc2a694730c661684088922f29b602ac04d95e50061027e2dc853d0a76003400a8beb181a0c8c1dc81e5013e597c219812f2cbe1c340c88087006246f423f953e813f16e429e853b0b6e003400a8beb181a0c8c1dc81e503ea1c3410087db2392045c0c88193010e027c04d9335006246f48c284832a7d08062dc853d0de6003460680152462456c13a94db2ada1cd4268965b013e26320f5c01517d607ac60641f5989200545f58c0d041207ae6c187e10fb6214c9188587283e31320f2c70d0dee1a14949878101ea181484a820902e614f4afd96010fbe16e40e394a283c75e9c50e85d7059907260b9853d26bd0656b47800c8273091c19341118a1a0792084c21d29b50286006968f1879024e51c8cc32031014637b92d90126014400683b3187a306c39a80a1189252245fd83b90e1621e465f9473060e1a8c11f8c4d0b42312c2fd90b70a2a1c1c175831924fa0f64063880503ea054a050c051001a0ecc1d88beb187a306c39a948917f60ee405082eb216e0406a39823f0b410286a448bfb187a4b341049535211e04f49ba86e90e5a4d2c2d0409380a200341d983b117d630f460d80931892536467a82eb29122fec1dc92cd07b208244029713027a1fcc25b86ef192e60c2049c00d0766024ca448bfa812700341d994af0e6a186407d8c3d06b21c2ca5687430bba4eac5294051801a0ecc606400d80a2003450b8bc4801b01440068b6d002a2d5c19080931796073c5e686f725161cdc5e48689168208440508b912b0a243c5e388632d022dfa050c01516ae00340e78bcd0dee014439b8689168208445b6809317960bcc3348b7e80a300345b6801516ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf417996ff04ee0c6a007c03d052219ec006800f095a028430386c5092210ac907840b1282193a050c00f0c7219ec0048045007a003406f80f9064a028404f8db3296a500c02840f9801e18e401e8291001a21e433d800906b235c46b781191aee0444a018c7681bf00f4148800d001e21e433d8009008a35d46dc8e490b0e1fd48dd94a7280632ea007c67b0012011401e800d1b4e358c1dc800f1c4e500c654821129ee19a471682eb02c5003e00480451b4e358c1dc803d0522037c1778e2d07fe0f6440280150fba32a4007924881bf358c0228da7001200f414882752dfe0bcc0fd8e2c81430bcc1dc87670b0d002600480df001204a46868045001a0284690800b0232072468c929301e9028601e80f9001204a468f82f3001a343466b8045047e04c4050863928e634742d093131a3208440314131808a00240068d0d047e00f466b832301f204a468f82f3296a3464949947301ea16840e4908f07d23472094c009001a00f41488d0d19ae0114340887914ca002c68e8c63047e34843858cbf0e5a51cc2d090b7295e14545db859b04ce1a8c1438d190836151207cc009008a339a050c0091a35027e0228db4811f01146db40098012027ca44808f0df2028402b93130c0a03e421292932c1603d2050ce2f1aee003401e80451b76023c09482090142395479889db1ca504a66bb80451b7600f492487e10fba1d8440281291caa0bccaa68fdb07b104a63ed92310fc2217c7178d77007a0a4443c8e530bfa09dc094408f807a023c04f94891c9635dc10882d327190446022803d04224e3442b87e5249234f42d58d74811f023c04fd4890221023e01e800d013e08440988e2900ae1bdc6b88323249203943f0841b0f9a023cabf8e4c811f4a2c8f4808f030e18044b24131826252246bb4131807a0c8cabf94891c5e18e4729409fa912392a004c09f026204dc00494150d46175ca57835c8013003401e813100122204722964b0142082411083832b1a1c9c44387dd249235c209bc09f007a0a4409888790012220400a80450dfe1c8c44387dd0fe604fc6d98d6f249204dc7ed844c827f1bfc39188911016223442e888710c21f7404f803d052204c400688790d02002402280a10412492419e8d3d1ae61b6c09f868b0cc218f432f81cd0c7504fe3bd91d10d9904c6340803d001222041488e2729be358c2308e2b080603e471486ff0bfa1c8c44387f310c204a623b92d081f31a8ca83409f807a0024440871f013e1c8c39386ff2b1a03e47138e292626548a07cc71f027e2c7204fc03d001222040228887111a1f743f98761013e04a407c81471a7a09dc09840f9807a0a4432d871f1aea392419192490fe209dc89983a1041205ac0d380f9076e423cabc8e9f02de4d442cf879d2472226c3bd917316ba429a0a3c03d0e2e112a094c045007a0a446d38e271c5a0ffc787954d28f638a204fc03d0e2e011404f8da7089638b204fc8870fe600f400488810e2e0a44006809f0262112c6ba8e491ca204a49a392d10d0a12b40e497a703f2420c0b583b70b6e12842ee8148826322343b088870fe61f740228d3d1b721fc49a392d1034e03e40b787a10ff60f0c16a82c90d81027e01e888d0ec2221c3ee8881008a09d4094809f1a7a36cc92482930d821a2c2058db68253392421f8e50813f112c01e4009802a1c5c01e82911952014400481f710f25e9c65d8c9f08961c9a004c71f002a00f465480510e2e002465d82f31e1e32dc225809f0e4d002600a8129110e22444308008825300542d6872680131fe4405803d18ee09dc0288129076e0f641ed83a1074a0bb40ce86db0656198433284e305e20022094c03d18ee09dc3f7877b06f632da04fc13f193d0146641804582520034022803d052201447858015013e046c09881470e5e00746b78d191c8e1c0c19282771eea04c408d87f310c201bc1d385dd02d6059a0a3c3ad051a0f247f4930b241a031c0eb91b7013654240b985af02be1dfcb1e84cc82530034022803d052201441d68f0b013e04a437286eb0de614d429e92d9028e00741e48fe92616599c1738a34828f00f46b78e471c9209dc1df8e4482530144022803d2cb204a400e8d6f1a323e2472383250e4609dc44387f310c20e9c0b585b9093a19942fe8e44825327ec006409f9e16111c33d84ad013e04a48da91770cda19ccb028000826f00f437f8723110e2184a0c803d1c8e532c0fb40df802a318a028c05102220e6438880df007a0a44397800d0f260d04028801503ee32ec6318325026e037c01e827707421fdc42f80512a36561465b4137801a0eb41db83f707ea1c2c50440df832601460068f0b067600341d680511c9648341cc800d007a35bc1a08e4704ee0eb438580df05b2256206fc00d075a0cec906838f1a321fd48dd881f1635014600683ad00a24b2401e8d7701be282c72940df801a011401e829100a20cec25680df030600341d6803d04223afc39b40df840e051a04fc1d701bd018e14d8fbb0f95014601e821128fe19ec6bb86411ca5011601e8291002a32a4022867b0d021a1471584031c5a389c10880511c5e56140ba8e2880a3220401e4045802a32a401e804500a238bc0318e292efe22047134063802a32a40288e2f001a00f4a658f0b1c4d014600683ad2591011600683ad008a4b2471740458412) (ReplayFast.packedGroup 6 0xefc34682eb04ea059439541cb956e07dc24a94ab110e21847f4868b154629243128a888393009400441b799121c9c4468761036e1a2c0e4840b1555072634581f70d1a2ac4a838f0b001506de7518a892a9a3c2c55241a7a6262ac437f81a70e4222343b0842b0d0a4bac2c441a7a6262ac437f8723110e218421585ad2e8e127480e92eb03ed067638581f2832f0bf49eb862e832b10e40a54193963216446f3413da17e18a2069c13d0a323e94b3994bd1f1e064c33f80d2827b3e3c33f81950bd61b4c09e819305461b2c2f38015062e18ac7db83b503a6222a0cac67f297217a47c78952827b04f433f93750bd6179c36986f91be213bca44813d8a3253640ca813d01da064c33f86292a66085c37781970e7e06d418781df0c6a06042da86a706fd065e09e867f0c521ba47c7897a832b0c5c09ec13d032a5c4c9bb82fd04e506561f78fb6827b19fc3668193027a002c7c784c6827b1a9c35481930cfe1be409e8fe711263a8c8b98f83127d04f673681df0ba606d43a286e90279064e28c867f1499064628e8d28831b1464004418783ba075408d97a3018d05d6024968b032105be0248104827f046c09f406f996200240b7806f0816181cbe582e312de05d4645818718d60e1c19686b1112505d60b786850df205d20c3c06f095a061c0b786072f9609d48df8c7a830f05bc2c78cbb2e8e0332037c06f0b262ad2037c16f0d0a1be4037800b02eb45d45af406f96be1c9c44388610fe631ec0fb816f1d462fb413b806f194a5acc24e86650db60e9cc168cba80df31ec0fb816f1d462fb413b8727110e21843f98cbb030e1274ba38c9902ea0de42e4806f1989061e33181758d1610d20b7c96912da33040b78ca50b0a14ac3808557110e2214427886116be05d40fb81670bf6507c1478423083a1d745f681ed18f609dc524832b0ea619920baccbb1962330408c896f02e7280411d843c82df25bc6608cbb02de3c04066416f8b1e1c9c443884f26f621946584167a7a207da0b2ca6f0e660eb48bc8aa515122a8c524886110de55340b1c0a71569057e7858a6e814f029c57b8aac814f057c18b8163156e029c00441638d0204640058aaf149a169c283415f80121c5c45f8a012f3e2532053c5190d021e2c63e86f7117e1cdc35380a70a1a59ca0a9c6f7028e1a2c355815303ee2a9c9bd884f10de5534544917914dd054eadd8aac8293181431393331971051e38580d981b2002209fc6050cf2086c9ef86288247002c38b80d985f62aaa068c723110e21840fb85fb1512034433282771545034655281f700164f44391888710c222343b0889110162a2406c868b0f92106c45e88b9117e1274271865d02462ad4a94934f103a457434780d105f1048e733877b0d020f4409140d994922a8a013c3b3014603642df4017804e022c00b808d046e19f4339413781aa4e6c01c91ec826358bcb5395610b6904a606d88248223037c44940f983ce3bda06fc5c905f60ba43a240aba57e5892050c0b105ba5d4204fc4eb081e12ec9f88513097207fa047c513001101ce01d807281130a6415d405196423952022c103002a5b82020c015025900f63be8040801b4e74006400f9d2a1cda006c1db014602a4c2c4009813e011404780090142014401e800f008a09dcb7f80890d0a0bac192800d0d9a1a2c0f885fd28061a8c65b4051808a0142044c045013e0224047c0151975022600a86810142002401e800f04ee5bfc1758e930fee217c0228cb529e24a92007c045013e003c0068e5114ca07da022c0a1013e00241ac8045001e002c01e800d0156023c0448e2b1ca2394c7238211047e51cc2d0866905d642da044c08f0156028404f803d001e00241ac804500163a4c3fa91bb294e392472580892702037c722408f81560024050809f06b20114007800b007a36e40478dbb1b6609dc9c08211294e1f843e6885f05363c2495240ab8142027c0048359008a003c005803d001a02ac7168db91caa3944a398e93047e1fd48dd924930c61682055c00906b20114007800b01f2369c0558dba81f33edc34280a1007a0a44007800906b203e408880ab1c56037c71440ab80120d6402280ab00190446050800906b20114007800b007a394c06f805681f31fbcbbc912281bf0c9413b85fd2dfe3c240f840a1813e0034007800906b201140058d631aea35dc0508d6f01571c2c11f9473197e166c2d040a18012003401e800f013e35d43408359008a002c6bb92c9076231dc190957f1ae5027e04f8193008a0034007809f00120d640058d771ac61aec19080a12526037c19e8209211e22b40b980aa81bf002401e8045001e027c69e82f306b2002c6bb87e10fba1d8440283d9076e4704345954c81430024190803d001e027c6b9957f1add027e0048359008a003c005803d064a028406f808f1b7609dc07c83a1076e4704345809f1b6618dca53409f808a00241ac800f0016037c6dd8325007a023c13b80f907420edc87480a1226605ac3858da70d0a46f439680ab0a46423c04f82092d0227946c140f9807a003c06f808f04ee011400480a10fea1fdc8dd885f294e4924a8d8db304125dfc04f40df814200f4148800f00120d64022800b05e60ee433496ff07b253dc104827708062014723908f1ca61fccc18816b015502860508051802a0142050c009001e)) (q (ReplayFast.packedGroup 6 0x3e9408882cd283a265487488c503760e2a008c007283a0cb40918015002201940038fa5017a50742e4839b003e0b9cb698255003600ac09a87950912123c4a490032d9a3f9425e8171249d007e00a8123073600440038fa50222019405e941d0b92007c06081350a3e122478086b902624bac093873b1fca008c25e4127838a05c425e8fe4803f00440038fa5283a1dfc00a81230736001c7d280bd0b923e5c09a4011800e3e940888123283a1724a56843511320bec3a380150dd616ccb6d801103760e6c00f911700ae12b4005401f803e0b9448c80eb1e9904462e484eb09e20c4a032c065070e001c7d285c9297a142c28982cd017a50740d4813480cb001c05e8fa500ca1bac37096db030a090a087ce7f01bf3b842348eda80cb001c7d280df0b921d14a0e8065012706ec4624065800e037c2e485b703d212b41aa4023800e037c2e4857906a9001ea0e85c9000e008c0ec817d2db616dc37580df01ee0442011c041000f008c003843b0bd6615421a85c90e2e28040e3941d00ca04441a984f70d6216dc2d9818102fe1b9404991791c2104067ea8fcd01563c12049ca170125038654f811f17dd024e26685c90b6e05ac21d93210b4a16cc500871706a60054c2a83b70b0210d4091941d01c2024c8b940e18d16024c20d853b0a5210b408082492876082407081f7021e323464396b11909043e4e0816307ba3332070d2330192047c56f89c115990326364855080cb0054003843b0bd6615421a85c91402048c0ef981901da039c0708065019219ac33391ff0e6e1b9437c85090056006411b8e8c81932bdc224406594025074b6e823b089100de15b83b480475224003c1230b92001c385850d1ded001e0918007004606d401b82fb0dd61b84b6d851703be060496c4037804606d400a8123000e507435382e911ae22840738c728047001c0aa8af6800f054c091941d0b92008c87487450e8e4bd4375868b0b665b6c24e814f0362001c0938f93006e019427f800b00ae110c00589931a6a208c9624065a1d200f600a839a806f172487481230e8e1d1437596db03625074093800b0b663e4c97a814f00221274345801502ca00dc02f803d0736110a01ec057132634d468580050d32128a01bc5c90e8e1d1437585b309ee00dc16181232db606c4a0e812700163e4c97a814f093a1a2c874801508c6043c1cd8f8d00ca3e6c886910521ea176426c812b1a5200f48134065a16201947c680c920563db481284db00fe06bc92940c9a16201947c692f5019244048558f9509b600f44c990271a5103260d684e50aba28841bb400780464bd42e487450dd65b6c0a787470b661d3400890e9002a054c0b281230192076407780e701c20e6c1ca8463097a3d9c7ef8fd11fae3bec7d68fe31fba01fc26d82c5035a157400340238246145c0da8123248a06d40b2812305f61bacb6d939302b6031417281df021e06040b385c9024652b400a839b04e217242f694ad002a048c1cd889905f61bacb6d814f0b6600441e0802282cf0bec37596db03021b842e495e70b6505969ed815482b70bec375815a82ab03b42e487450e8e1bac16e85b309ee00da0a9c1230b92054c2db85b3036205ea0a9c5c902a6048c3a382fb0dd65b6c0da815501ce077c0c08a1682ab048c2e481530e8e06d417d86eb2db652b400a839b27265a9400580571132053c06981650bd65bec0aa8ea3153e2bc456f8b2f13b62cc2087c17f021d05962e48153295a17b444c8011228a04d20a9c0d3283a13dc0a98893070e1ae201bd41d0b92267448580372db5054e02180df0dd65b6c00a8123142e06041da4123a83a1724985812302a605940ed81d511ba061c0ee89713032031c87487450e8e12747c986b305ba0b8c00a86eb2db64c7cb57802b003202940b385ed0b4a28b42c0823702e65f7c1a2826882e70fbc25e931901d22d2400e8c5523263ce4629416782a617240b281db03aa6064a0e88dd0e8e077406387450dd65b6cb578019263e1b8416e8f9321d24c2c4b881310bd6144c25c855515fe01ec85641658b9230847d280bd02a6048c2e4930b283a208450290e90a2604d20b1cbef2466304a0afd79b2111054e0a9850b1f49054e06181db0515048ea0e8565082a499a06cca491c8103460c88c04815b489c0568aaf02be01c60b180d100e2029ea39859d001101c60918ab1154e02b455786850e162a940b180a7117e00241c88aa907fa10e455181532d1e2a2417989db21d603640fb841900e208ec5554153815a2abc34292c900860ed2091c0ad02462aba056c0ad02c5048e09193b70011034655b80d1155e069c0db8a6e828f034c00441239d321a144b140ad8012034455b86f714de2aac8bc8a890e1651fc09185c9015a15e477b412383ee034455b8aa502462ac4346816525921a2454489db1545048e55280d102462ada068c119155a22fc06881731555034638f81cb15621c6c06883c9261628c4210412382a6051c3518ab4815b22fc21e80b30162224c5558aa5015a61547d28ab5076e286a068cab7092a072c55881230d462ad435b86b50d1607dc2fd80d10dae1c0455492f515460edcafa82771512280445f8a6f11260cb404c40d183ee17ec0b3872301a2106c443888d10c21d84142412382462ab20e5cab7039607dc2fd86ff22de082406881631e1e) (q (ReplayFast.packedGroup 6 0x44e00a89b31956255c10494c9195a0464acd8773044e07dca68858101e22d9c228965281b701a400a8cb3067e013400a806919661c8c448880b14ae2acc26e8c8112a20f7c1ec80db03420b544124069814e00546488113291233cc57a881f0fb637743f393b700d24e2c6a441138e164a5c6c640ff809a0bcc8ae881d2a161f1406d850105f1037606e829705323b0a06eceb5052a3ada042c54b1d1d020e39983f925710206ab6812c805b120c2b78081005a5d641b74081890615bca81407f8a4a1a0c04e80dc80fb024c58c404d809a01fc44380810e461bfc454877300f90206026808112ee01fc44393ea810301fc443804d27d601f40268081010600544a1921f04120464798898e80ff024c0a9407d80fa01fc9a288631112055203fca43029e221c07f407d80fa22a40aa888710c21fcc00a8085010605242fe866480fb055444387f3002a04d4026807f07aa002c042808300fa4e7ca83977f045e0884b8090d50226417203ecf3f009a01fc1ea800b066e01f4042808302be0db4bbf8e051e6a103c86a415f810643320aac00901ff013439380f10b0201f460a407f809a03fc391804d0dfe22a407f807f02aa1c9c0af972d01e1057e03f815b946200220aac04d0e06024c4c14153802a1fcc4aa903d135d053e00a87f3029103fe07f8015029d03fe44380090fe640f407f414f812625520a4c1f7207a26f209ad05312bd01fe09a88870fe601fa09ac04d00fa1c9c39185810e02273460a89d880ff005403f404d81260134488407f928e40f44d2404d809a00240038a3a809b002437b9179009a005403f800712a901fe03f811f026a03fe00389ae80ff01fc04188cb116a231c81e87f70f9a25949a788df01a623ba026c00901fe4e1c2ce804d0292053cb478925116a047c09a892c829f002407f81490e7a23d20a4d3870b3a013437b8149113e45d447d4149829222bc1d692c90cf6285c474814f11bd052603f8083023e0a7c08f813512063c2c4dc40ff924203fc004814914ce57e43728a3b0a7e29720a4c01512e6052452a934510ce1fe481e89c482933a8c07fc93d0292299c004807f010600544b981530f8e1f6c14e82eb01fe0e34479881f133d054e0409231226627120a7c07f0106252a0a4c93d001201fc04184ab14aa005401289732532267a09ad35d207904c61e381e0825f1a04925412b943203ca093c3c9071a5dca091c3152a1104460e890988213284cb5385f080ab10cc02a89e6820322844bd40f18012001c07880090b021c7c5828e0115fd03c658480090a92283c9e840e9800e0d1c0d940dda4e6133a060c5d30bbe59ca05ec8d7018e1d0c16d86ce81770ecc05d409fac2a618473380c6812f2b4c049c007001101ce33c860705e6441c7f790ea80db3a644b14065a626109202ec47500e501060378ccc806f118c2c6403388c61e1a011ce0923a2067a00fc70d0cf213cc0a440198e46221c44687c90ec2455c0b4954c80232924b429632800f00dc00a85c9000e3be41db8fb30b0201b4091941d0066002c19681c71382004453a8b4e8023507400381230b9201b4019800b0afa0cb40738a012f46037435b889d06b2008c0088ef91f663d9c00c96db1d3e1694231801f23d60944080401f9402001cbd180dd0d6e5074196889d1f661c4c0d29859131a4ccca9f40198066048c2e4800700da002c7d985810e4e221c3ee884f1df20edc00a8037283a0cb40e389c114025e8c06e86b7113a15f400f98190352183c01187130b6205dc99390f9273e00ac00c80410d12105415e82b709a61bd432384530412106c2fb87e30686187c6504041846e03a459c4033806e004400a800701ba1a2c2e4806d282a048c02e85c90066001c03680dd0d6e507477c96db03762314bd18fa5113a1a2401b8011018e007c87c8053057900ce00880071f6614d402080650b4a14f429a80070e26048ca0e8513034a3e947ce90a10065019601b8011002a048c2e4800701ba1a2c036941500bb0ed450b8b8917322f7c5b08bdd17aa2d2417982110a81010629a86ef006e004400a80071f66037435b85c91df25e8ca0a8123283a525c1cd85a514020cb40d48371038e2274a90847f2f7e2d245c48b9917be2d841798d30806f008c0038713283a298c7d981230b9200dc0d484bb139100de003941d14c6172406e86b7006e3be2011c015025a008c00880071f66048c1ad95c114c500de04985b68047001c06e86b7283a280446280228067094c78c4023802a001c531812c8023522400381230b920374a0e80110e263be44b58f9c8023001c06e86b7002250744628fa4803f03b40788fa48023001c37b80dd0b923be43898123283a14342e581bb2db616dc37786f3097612dcaf380112d9a0abc8bc939d054a04240968991148a099c02e40118b92001c7d9859d0a1a172c37b8ef9037616dcaf384bb2db602bc0368123003e05d4008401f800e3ecc2ce850d0b96172477c81bb0b6e12dc25c909500be1bdcaf384bb2db614f4036809f037e066c091801f00465a3cbf591eb025e220c0198f83006e21043cd8775012e3df4b7b8f70806f1ddc2e085c3266210dc0af8fa1208d008e09180071f66172477c806d0b3a06ecb6d85b70a1a172c25d86f72bce010400fd63900232914a33801504b20b7c01b4007800e07a400885c9000e) (ReplayFast.packedGroup 6 0x94001801d174a04e45f28128803b1c4c3a186b50fde5e0c47e8b5d2f8a54c41a840038e261d0c3f786b5004a00741fa841716ba049c4b38ed32f8a1144001401d8e261d0c35a811b11fa0e3447c801d06922f1202ad4d300a900a616e836a804b024c0a88093027200241e48717005204d404680b719da009451a41359462005411c4029826a053c0aa87330372053c09a8a312f4600a20aac14f026a28c4bd18155005300a422c812682ab157c0a741518c4a04e20a7c093027300745dd4135823a024c094d30b0792259c8d28126823b00745e24117802a0d5c25a4113875a42641fb88fd11f104360908ff4820f57fc94740e98e2e0f44748874481cb1c2409d87e7106a471caa7856081230c848e480910fb616f43f392c10e8903662a98194819b033406388d70d9a0b6c3a140cd8d4e352c98240bf8e460024003833e809b01343c640a9809a49b2053c04d23c902660268874810b01348f34053810a3b4200cc70b0032014c00440698bca0022029d79f0a323e3c57b80c11299008e00c8e35146e00546588bc100120e447858e0d1b5e35ac1918b172daa1fa49c594891a2900660068015003232c451b8bc100120e44b478e0d188a160c108882f162d006600c802300a6003420f801500125a3c53d891327ca16441c880d716fa41542a84053803200545aa968f004700540118be905e60054006841f2aba4deca4981f72e7232b2011c00d083e008c029885510ae20c43f28a950b22047c2b6855080a7003420f870b08c64deca49861b188631042fb86ab2e4a4aa48e081c309f246f452286510ad24b548d59037152a097c3ab4023801a107ca4840198046003400a80191902306420f8211002a32040728d3a8033014c9c38581001a1bdc20f80190db61b7430d8855106215440048069023e1c4455f4069802a255c0dc8c6080a7005400c8321064a31d200cc00d002a006402980092b0a4edc65687831939014e9c38581001a014c4174019801a2c3c9db95850031014e0068211187a56149db8c410f0630ba011c73d2d1e2e3a00ccb010f062c4a006c00d0032008c72180cd2b6638b2011c023028e0ca2011c681001a00640a3805f014e28f4aa180090a3e1e2c5e18893123606ccb398806803300640118053095248fc5ce405380460064254923f004600647bb84a8804700647168023002a28dc0894023803a38d47858bc08033005400c805f00a61a0428a806912ae3204655912303de32b438b8e672956221c448880b004607dc08e842e80d301a45dd88812e962cfa034c1ef0012399c38b86810a2a49f450085592f3e03a40634053802a32c46b58daf00222f040a88593162d006600a8053196235ac06693131c761bfc39188870fba492410480190011014e3428053290a145405f9543068e4f32029c0d31bb900466588c45110238d2006c01100860032013cd8305ed006637c8f310aea1bc437486092e8e55d4759400d8022003400c801300be002450780530e46221c3f987dd292a082403487f1022e009c2594069941e1c8c443851310c2213c5be828f031635a2031c0b101660262029cd65145236a47808e070b0a05445dd401980260434312801d01b10036008801900d2379c004800d178500660348de70022004c00c8db1015208246b6805302722f0a029c0531b6202a41048d6d00c609d4083867d0582028c5e14107947a0bac18696ff0251018e8858e370cfa041c02b80630a9e524a031c67d1ada28f442688572462202c03192ab20b20c34094cd17087a38ba054c135221638dc32d8db105221f843ed88530fce48c49c680570ee65cc468b8e0f1ada1c24c13401980d2379c00880131c82006471b80a90bf62f0c0518129026b49246b641298fc2214c31082ad001102a60348de7041204a45e18689002a0ecc51c80a30f460b5c00498590a26133c98c80a901ee48b2094c069041216fc5e1406387662f0a00ccea3178500460088069002600640948135188e38dc6b68db104220c8c179866900c651dc68b8e410ee6015a094c0690026006409a8155110236a417981291c621c4c0a741299aca289c6d4812900250556605800902a7283c2bf41498012283c2ff4135a11e082409a8c471ada36c41798063122e390209ac209029204d460541498292245c69d800b0e2e053e19f97348293082409ad2490fca224419f8722803301a40098de700be30946c68d4905e604d410480631bc60cfc00c4135802601a46f3805f05e627c4094977f1bc104a602683230dfe4754a6b8ab314ae152c1de83bb0d2204a491b4011802601a40088b9d1e16017a008c0111e162f0c008908f04121aec91381350e2e13f41e48fe9071a080c209863321ee43345ae90610f6a42c209ac0db0fca22442328a0f0e45036e924922719a900460088e37145203644fd8bba81b32c447628d0e8023036400e8d170642311c10894a728ee1f843ed805710be48c4389854d1c8200446b640d981b224cc4408a3c81b33fa434589fb01b6311c6b6821106464924a3b87e100ae217cb9680d881b7220459f401380d2005465989570026036c655801d0012044e518823881b700547858b54802700540348cb31922320406d82f317d226cc6558119022600544d98cab026a32b4a5583ed111a106c3b0801316a904d6089801512ae09445d0857d0011)))) (q (q (ReplayFast.packedGroup 6 0x18642c7820f110e22144488d6b0fe61f9c405805e806302fc44387dd0052001c018804100ee1a1403f8d6b1c7e1fc419192490a8e08243c082b31c7501fe018868500ee010405f8007000601fc0a988870fba49241048861000e004c2258dad2d021e046d5407f800e004c605844b1a7501de01880250e3e01565009763087a02c428d809b00aa0c0c51685a480ab173cbb184c3136d00c601480070026010401880bf000600546d48011089630fa020c0bf0052001c001871f002600540208043884e3202018c0bf110e1f74003861d18161fc42a7814907da310c3b98c408053004c018979f00163f4c01440319f1e399c50080132f3e009446780c71cce28040038077036500960018025002a00c41da8a168063001c5dd8025017e221c00a800716aa187459f40298cf61a7428c812f01820c6405e4025808600a47bf867d004a280421e809d0a36134c018871f00aa146c2fa80b30b4a12340954055802a001c0128003005200c47bf843d0a36027400980bf1122202c33e84d3140202c4071840900aa0edc3a1874500fe19ac05984131156179c0b6407f816602c42c085f511564da461582bf1609015638f8055038e150c1ed8da480ab146c2fa8b8f07b20bac079848d031d00c6014867d004a280426192f50b9e5b241e78f7f142e3c0421e88c5013a17cc26980e31142102402a402980520094001807f006203c203fc003005200940528031a5ea0f3cb6485cf14021a2450b807f006223146fb8fa8814b010c05280af004a1a2403f803100522804001871f0026032407a80b3018503d634480070d72031c89f874081931c7c05780030162030e2d284ae815f0094344807f000e004c2098a010352142c28d88c5093e0f3c0de839f16f901febb880fa80635e8cc2786891402001c2be88c5013a48b407140299f1e009473380132f3e1034500800700fe031a012c1cf000e010c5dd4013805200240098007002a1c2c6594013801200a40038717002a004c08c8caa80271bf438587130dd21c5400480250dc24a2c061802901a61c94448880b110a20d44468761000e1c5c00a80030082010c64e8c61195a2544640801317d210e45cb80fe8053009432d8009000e1c5c38987150dfa1ba4370802900064a2c018861901a602bc06180c90e42221c446888511221fcc3b087e71016003407a810d1a7603f4572410d821a34445fc8cd512fe03f407f410d86423b147fa88170242017c6b380ff181503d66228d6b1a2a277c6d740c98e42221c3ee802681871604c049401085615d4953823c815f010c018c0090052001c38b87150232381c01487170012001c08c8d0f0052161438b8009004a1bf400381190062155c448880b110a1f9c44387f30cb6466c0868d6500bf46fc4ef82a906c500c600180071b5100a601486e930ca002401480250e161c5400394d50e2e01f457f811f0062490420d855110661f9440f8d1680630824064841b25d500a6018870b0e26015c057805f004a1c5433d84c10b4a00a2018c70b0e2a00240038e0e8053160cab240258e161c5438987170012001c00594d5005200c402b80250dfa02bc02f8e37083e47cc1908d16815f0024052c0070127118c00640318016001c00a8cb28017000c00540298012034c003870b1c860024003870b002a32cc00480070e161c5c68b8009000e1c2c38a8e0f00121c2c3898057000e00a43468e4080530c84385871300ae0024003871529aa1bf40068e410872126a012c5f90bfa396a001c003008600940ad802500061cbc0048a171e22173c97a83e51bfd00960018029014a1bc4377872f01260094785801508261114096811501e900a6018802500061be41e4814700ca02bc0148a34814b000cbc080031e161a140189525004a002439780f10c66024c20986f90e3e08bc2d2849f0ba2174c08b821f11f202c41e580a502d902be01880030126051c11282b08063000c10180031e62000c11080030d0a181c36284a72ec60094018800906fa000c3038685015e1b12018c0030062111cbb185391c0900c62238003027e5d8c3038685004a1be438f80150dea0ce40fe95250d8e00c424985a92d7900c600186070d0a1b1401880afa766000c012822b2d4a181c34295250e3e12dc00485d3041607742904031804a08ac00186f90c0e005437a83392c021a14a9286c5094e5d8c785871f0e8a23c4610831521e6167c01884bf07c236542e34031a5d6000a014c0b70371009600180090e2e1c543748093002a3c2c50b86852f0600940ea81dd07e20fbc0bc814d276610a4218842b0c6a04b403d819d2c9a00c40148221048e09a2014c1dd03aa231407189450bd9009600186850dd2189c00180090e2e285cbc1842908560094785871501260054702819d025a17c408482b52c99009600186e92f01000e0018008803b0eb466596f48007000c0ed8905075a007405780c3079a04442e99673104223c43a3932d0dc24a2a00ec00303b6024c00e80250e8e17440894025920a0f2c462834d23de026c750401d83b60eb40148905118a47bc2e8873f0246031a001c14f0392007408e8003004a13f47f4848b0e2e0f2451a801d071a04c2012cfb5004900760128fb5000600540a78717079228c451a80b70265000e0498003079204e2001cef9000607042e989670239000e38987430126) (q (ReplayFast.packedGroup 6 0xa40188e7f08f6005c00e8ecf1d7e3ac4a668eef007e0b2c27480991d4d00a60168e7f08f6005c00e8e8d09e2004c00e8ecf1d7e09b401e80df098a00a40448e88807b192c84f802f08b500c60348eec805b39fc01680310c62007437186e10086011c23184830912195477094cd1db63b3c173840101aa21143b4876f101e1f5c22096ed09ca3b8c776808d0f6200f47584047805a00c400b801d0dee09cc1368251008e17ac2d44047803a020a021c0171d7d00fe37b97b2805b005c75f8e7f008e3b8401c8031008e00fc77484630c62007437186e1009a3b3c76a8655299a0354164802d05ce01d402180ef0ed23bb440789452dda3b8a026c047092e00fa021c1af008500fe0238017002601347748013002e00740198e6f1ce639dc164806708ce39d425b84c51cf2398c26f803f019e0a6404a81a1035e39a48c38e7c8067004c00e87330dee1cc423a846f1dae3b2426282c11d0e0a64019404d9cd63aec2378ebc808f39fc77480258e661cc40099743004a016401dc54b001d00c600b801d0062002473f8ecf1d7e3b5477680d5059200e40d7801300763ba4021974322fe3b8201dc513003a3b3c73f80171d7e0b2439885eb1d6200ec260937d0ade3b8c75384e1013100ee7588e7f002e3afc01c8ee1005a00ea021c46f09ca02a201bc01d04d900c601885e9001100c600e8ecf1cfe005c75f80d51daa00dc76d80311d6200ec021876f0fae00f4136404380ea017423193991dd100f600e8ecf1daa3bc49038ec70522420a01dc1a1003a3b3c16480d51dc2037c03a80a90ede139c26f87d71dde3b8c778874d1d8d00c60188e75008e39aa01bd17f002e007473f8ecf1d7e3b5477080d5007200b48c3846300ea13143b592551d1100b673f8039003a3b3c1648eb1034200b426f84b71dc500b673f801d1d9e0354014804c802f007437c86e30dc21cc437d8ed3005a016c01284b704b200dc00b81830ce60a441408ee11dc639fc7678ec100ce137c06a82c700761d1476a87b11d6206841eb808480773b4c01682590dc21b8c02d80250caa002c37b80572f3a1bec37c8037002e12dc39881830ce639fc1558e891d82007476782c71dc23b8c26f873f12d63bb475881a30052032a01bced3005a096437086e300b6009432a86f70016015cbce84f10d720ba43a280b11dc239fc04780130a4e11bc296402d811e004c0878ed3002639fcba18ee904121b8c3708259005a19449cc8740805b3b0400e8ecf0dee1bec0168ea70b5217ac75881570f2202b403e40258df211f48be401d804a007437b8aff0b4a3ba2018c03b00723ae2012ced3004a022c39886e3011a19cc399808708c61be437b825d04ce09847608e7f1d8e3a2475f82b904ae0a5c055893706b21252012c0311da6099c012801d0e661cc437d8eb11cfe010c0ae8ea7001e042c01b40258dee009201bc103010100c676986f704ba0fcc01e803101da1b8437398052456041c0da83848063097401881d307e603b43708731019a04044bd85d101f2143c98a80f72c1100c637b83f3007a03b437086e725de4b741c240298e661cc437d8e7f1d6205740ab800f253a3a9a00ec0310dc21b9c014806b2c6e01bc0358031006e1b8c37083e7003a39c402f8654803b00a401883eb07ce01bc0a180631d561bdc37d8ed100a60584096956b00fa0d3c00e406380620fac01483c700de051403580370ad601dc03197a080ef00a4a46803680df01ac0148031006e1b84373838107ce490a035c02904a200da021c15704ce39fa014c029006e1b8c370806b0062105c01b8031062a0c1405a86e1024900c602186f70061010e02180370dce09440744043806e1b8c3708043016e03140504043806e1b8c37087330df6010c076825103be4834063806b88ae1952021c03704a2523403180090bea010c2f940638df21cc407d86e30dc257ca021c03704a21b8c37085690ca900de01b800b0df21ccc37b87310df63b4c1f383f31daa3ac4185838d0086097413380d11d8239fc03e835f02ba3a9c00781032c5e020201bc03700c61bdc00492f51e022264769803104ce0f443bf804080c71b8c398808b011a02dc05c94050ce63b1c77186b91dde19745194037806e099c769405f808a15bc0294037801600a418b8319006e010c104826f013e4ae2021cebf04c23b4a020cee71cfe004c93192bb08e63b6a01bc30f0df21bdc37d978b12ea3afa014c25d1da50096005807c80270024003800c80230ee41ec88050fba207a005c009000e00340058025002a00441d9920d008200dc2318ea3000e00a400940378b023054078402987663d64b1e80a300d5004e2318029004a004400a83b3241a001c50080630afa010400985cf1f521e641b488a7253e0124b45806a8027118c01280110e3e00541d9920d0006004c2d28407093e00dc1c98e0b02dd0106500800700c610f2005c003004a004438f800b017600c601e8ed28023001c00180130062283c008872300be010c020806f023230fa037c003000e283c3918881089636a2021c007002a010a02fc00719ca112c5fc4041800e00342c7800b0006283c39188870fba036c30c8891101622143f387f30cb63b1489781210082302c02f8c188083001c2258ae4802300a40188003002a001c0068a0f0016196c0378d15002236bc62292272966) (ReplayFast.packedGroup 6 0x1420d8dad20fe49040128c808023002c000800f15ca0074672870d12c200549db85811902009c6cc400d801e00040068da8801f51fc0054001802a0004007800b001a32ac0a38cb1003a3184008801720a25f0c00f8be903ee0bccbc28c74802f00040078c9d00260f54038801d18c20364656401180160004009800f193a0f54038801d18c225840ca8cac801f002c9db80011951003600c800a8003000c00e8017000200347518bf8801b0034005800f28e61604190881f0a56006a006c001002e00740068c3d0022002a006c00b00063bcc4f18c2e800300040058017028e008c007801d28e61604006800305e6002477980212f0a00a2013c11f004d00a6005870b1aae0c7c013c52b01210086231800b0d0a3a6466a896313b6344200bc00b003200740108d0e80235a3c00140018002002c00c80030022005c71980bb187d005e008800f001600740018017004e3bcc715910b1879009e00180271d46310a013c00b001a000cc3496e3185e03646204017800200740018bf90176344a008c00b0032007400684630e1600446878017130a344cc348d111a1a0e4467f8407087201ca008c0110043002c00c8a29001e1c2c00680090722047c2c88e0728ca0242008c0010522003c005801d0e160f540a394732f22008c17985110022181c33c8009004e19bca6f8a451e6204f4130834b2c020082008c0111ad1003e0058029152a006400e8b11157e051c01182f30056003c1048669012d00ae54a9785012d00a6005800300323a8c58840278012002c19d83d50006009c3859473148a09943378f31009205bc01487350bca56fa014c5f302de03ac39a8196804f002c2ce8e00803b5224005c00b003900961048026803b000400a8cb3001a118c001807d032600248bc8c47003a390c06995731c6d00760008003001245e46238015196601f408f8d6d0fe21f7440287e110be00340128e371e1636c400e82f31a2e0f6402a83b71c824bd4b4080650331009620f89e0803b0bcc1dc97852dfe53dc1ec8e4104ea38dc40494ff2d49000e0018a7a802f343c0a38d1480070034001801516aa2f0c19f85950e4a221c4168017023e195c8eb82090dba154420f977f1775005e5de80031786002419f80150b2a1c94446876116aa047c32b91d504121b743b1841b083e2eec069868524822f043228bbe800700249db80171756162c001800908c6007422f8bbd0872440c0a59110803b258400bc0090b322eac00b811f0b02035ca448b6b0642472400dc0e50fb5005e00a8b54801f2c447988b148007000ca3f8bc280031b9439887330dc2005c012858100360074242800f0036005c00e8001090a00b200ec0011dde000400e87310d9e009437b802900620142014c0250b0200a401786fb025a1cc401585f480633b3c35e8ee6805f005c00d8481004a160437087330e621b94017800f8af6152c022800e805f005c00d8001090200b6a6680250dee363cbce825f1da5006e00b801b2f3200a601287330e6200ea00dced30002005c37186e10052006c12f86508053004c0128ee108d63b9a012c0251dd2005c7698265002e121c246846300023bbc00b8ee11db63afc12f81411d81009600086f71dd216a444c85a4803700a4398937d0995000600b8ed304ca006c00b8025003a1cc424786d3091a121c769800100161b8c37086f70df6401401780e1005a1d34265402f8036005c012848f00021bdc246800b0df65274a4b40258002152c774400180023ba400480170036123c246873100661bec022812d004a00ae0c484d2804b00c42f940018b02006c00b801d0e661bdc39886fb005e0b04019812d020a01e401590931876074c01288ed000217b2015c01b002e1ccc37d80791da6097cb708103005604b490681052862012c398801d0582160437086e70dee08c4acb885b00020e1401292b914b65b1a017c6f7001601f400b87330e621bec0078035008a3ac40ac8ea68037006c00580170e661bdc37d816f292e00bc019401b80163b4c00b801d0e661bdc39886fb01ce0994910807b0092006c02782c10066038401282e3051219ac26840338e621ccc00740319da6005c00e86e10dce1cfcc1b80828053005c37c9716802f005c0c68017003a5d5a00bc0131cfe005c7738f37005200da017c6fb025900a600b8ee7006600a41489083005b00747678ebf05263b1a014c02d0066007400b8e7f1d9600a401783d5071a45647678ebf1d8e00e4162974d0faa48d403a92f308c6498c7a38eda805f00b4019801d1cfe00a401791591d1a0dd400e80171d9601847678ebf1daa3a9c01c82c90356029c777874d00823b8c23184d7015100be019801d002e39fc76580291d9e3afc763802f08c6498c020937d1dde488c771402f803a00a40198ecf1d8e0b1473f8ebf0072005c76586e1108a04dc3b4865b24d61ef435e802f1dde09347469702805f00743708ecf1d7e3b1c9cd802f0cb63bbc17389a90c2100b6019801d04e500a601480171cfe00b43258ee71dde00c475f803384b23b4a018c6bd059600bc23184731db6593c9048e88805f00e4842877110521412016c01724c6004a014c01d1d9d009600e80dd1d0a3a041498e82802f00242898017005239fc75f8ee9004a00ca014ce7f002600b400b801d00523a3413697fd005e250498380de8053))) (q (ReplayFast.packedGroup 2 0x40078ae5003a339404980130bda25846d580111b324e5c0024011a76e002a001c00b276e13fc001800f000200446d58ae5003a339404980131b3213b4002c1092b0d000e009800f0002002c00681471b5e00446d5801d19ca1c1c57280030b0216646cc95cb027610e42b1883710721f7440c885d08f2) (q (ReplayFast.packedGroup 1 0x24c00185990d0a00140368daa800b003c000800b0026000c00e8ce515ca16646cc813b0e12572c2c084390ac620dc3ee881f002a3202001c0030016) (ReplayFast.packedGroup 0 0x480070012003c000800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37418 : (runProg 6 (evenMask 217) (s37418,get4 s37418 0) p37418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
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
  intro h28 h30 h42 h46 h52 h64 h76 h84 h93 h102 h106 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37418 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7191,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4494,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5218,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z5703,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3841,(R (R Z7466 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,(R (R Z4746 u14 14) u76 76),Z1053,Z1053⟩,⟨Z1848,(R Z5344 u45 45),Z1848,Z1848⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6046,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4064 u14 14),(R Z7749 u28 28),(R u1 Z405 1)⟩,⟨Z1210,(R (R Z4868 u45 45) u76 76),Z1210,Z1210⟩,⟨Z2036,(R Z5474 u48 48),Z2036,Z2036⟩,⟨(R u57 Z3021 57),Z6744,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z681,(R Z4338 u45 45),Z681,Z681⟩,⟨Z1391,(R (R Z4973 u14 14) u93 93),Z1391,Z1391⟩,⟨Z2242,(R Z5577 u93 93),Z2242,Z2242⟩,⟨Z3384,Z6955,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3666,Z7244,(R u65 Z26 65)⟩,⟨(R u84 Z894 84),Z4615,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1728,Z5244,Z1728,Z1728⟩,⟨(R (R Z2585 u54 54) u58 58),Z5809,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z292 102),Z3915,(R (R Z7550 u52 52) u116 116),(R u102 Z292 102)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4784 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1894 u38 38),Z5384,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,Z6206,Z2855,Z2855⟩⟩,⟨⟨(R u42 Z460 42),(R Z4115 u14 14),Z7798,(R u42 Z460 42)⟩,⟨(R u57 Z1239 57),(R (R Z4886 u48 48) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2074,(R Z5492 u48 48),Z2074,Z2074⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6789,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4364,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4996 u14 14),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5621,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3447,Z7012,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,Z7273,(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z4655 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,(R Z5287 u45 45),Z1788,Z1788⟩,⟨Z2651,(R Z5833 u45 45),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z330 71),(R Z3990 u76 76),Z7624,(R u71 Z330 71)⟩,⟨Z1128,(R (R Z4806 u48 48) u76 76),Z1128,Z1128⟩,⟨(R u102 Z1960 102),Z5405,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6442 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z519,Z4254,Z7824,Z519⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4930 u14 14) u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z5516 u93 93),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6844 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4412 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1565,(R (R Z5033 u14 14) u45 45),Z1565,Z1565⟩,⟨(R (R (R Z2424 u45 45) u48 48) u63 63),Z5640,(R (R (R Z2424 u45 45) u48 48) u63 63),(R (R (R Z2424 u45 45) u48 48) u63 63)⟩,⟨Z3521,Z7078,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),Z4710,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1817,(R Z5319 u45 45),Z1817,Z1817⟩,⟨(R (R Z2741 u54 54) u61 61),Z5866,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4028 u76 76),(R (R Z7703 u52 52) u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z4826 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z5431,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R (R Z6646 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z564,Z4297,Z564,Z564⟩,⟨(R Z1362 u28 28),(R Z4950 u14 14),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2212,(R Z5556 u93 93),Z2212,Z2212⟩,⟨Z3335,Z6880,Z3335,Z3335⟩⟩,⟨⟨(R Z806 u76 76),Z4454,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1633,Z5193,Z1633,Z1633⟩,⟨(R u127 Z2446 127),(R Z5682 u45 45),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3568,(R Z7133 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R (R Z7200 u52 52) u116 116),(R u1 Z11 1)⟩,⟨Z864,Z4506,Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5226 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z5791 u45 45),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R (R Z7472 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z4768 u76 76),Z1072,Z1072⟩,⟨Z1855,Z5348,Z1855,Z1855⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6094 u52 52) u116 116),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4074 u14 14),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z422 65)⟩,⟨Z1217,(R Z4872 u76 76),Z1217,Z1217⟩,⟨(R u102 Z2057 102),Z5478,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3034 57),Z6751,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z689,(R Z4344 u48 48),Z689,Z689⟩,⟨(R u84 Z1422 84),(R (R Z4977 u14 14) u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2250,(R Z5582 u93 93),Z2250,Z2250⟩,⟨Z3390,Z6978,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7250 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R Z4628 u45 45),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1744 102),Z5252,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2608 u116 116),(R (R Z5818 u45 45) u48 48),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3955,Z7584,(R u7 Z317 7)⟩,⟨Z1107,(R Z4790 u76 76),Z1107,Z1107⟩,⟨(R u102 Z1902 102),(R (R Z5390 u45 45) u48 48),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 Z2860 127),Z6298,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z487 u76 76),Z4194,Z7804,(R Z487 u76 76)⟩,⟨(R u57 Z1251 57),(R Z4894 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,Z5497,Z2083,Z2083⟩,⟨Z3107,Z6811,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z720 7),(R Z4376 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1539 126),(R Z5000 u14 14),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5626 u45 45),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3472,Z7041,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R (R Z7285 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),(R Z4666 u48 48),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1793,(R Z5292 u48 48),Z1793,Z1793⟩,⟨Z2657,(R Z5840 u48 48),Z2657,Z2657⟩⟩,⟨⟨Z334,(R Z3998 u76 76),(R Z7643 u28 28),Z334⟩,⟨(R u7 Z1137 7),(R Z4810 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1969 102),Z5412,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2920,Z6506,Z2920,Z2920⟩⟩,⟨⟨(R Z541 u76 76),Z4266,(R (R Z7830 u52 52) u116 116),(R Z541 u76 76)⟩,⟨Z1326,(R Z4935 u14 14),Z1326,Z1326⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z5524 u45 45) u93 93),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6856,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z764,Z4422,Z764,Z764⟩,⟨(R u127 Z1586 127),(R (R Z5038 u14 14) u48 48),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2430 127),Z5645,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3528,Z7100,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,Z7418,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),Z4716,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,Z5323,Z1822,Z1822⟩,⟨Z2757,Z5970,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z366 71),(R Z4035 u76 76),Z7714,(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z4832 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z5437,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R (R Z6694 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4301,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1366 u28 28),(R Z4957 u14 14),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2220,(R (R Z5562 u45 45) u93 93),Z2220,Z2220⟩,⟨Z3351,Z6901,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z4477,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,(R Z5200 u45 45),Z1638,Z1638⟩,⟨Z2489,(R Z5687 u48 48),Z2489,Z2489⟩,⟨Z3574,Z7154,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,Z7220,(R u1 Z17 1)⟩,⟨Z882,(R Z4594 u48 48),Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z5232 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z5798 u48 48),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3864,Z7508,(R Z268 u14 14)⟩,⟨Z1076,(R Z4772 u76 76),Z1076,Z1076⟩,⟨(R Z1865 u116 116),(R Z5355 u45 45),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2831,Z6134,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4091 u14 14) u45 45),(R Z7763 u28 28),(R u65 Z430 65)⟩,⟨Z1222,(R (R Z4877 u45 45) u76 76),Z1222,Z1222⟩,⟨Z2062,(R Z5483 u45 45),Z2062,Z2062⟩,⟨(R u121 Z3048 121),Z6755,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z700 u110 110),Z4350,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1429 84),(R (R Z4984 u14 14) u48 48),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u42 Z2257 42),Z5592,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3428,Z6988,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R (R (R Z7255 u28 28) u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z908,(R Z4634 u45 45),Z908,Z908⟩,⟨(R u102 Z1757 102),(R Z5278 u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2613,(R Z5823 u45 45),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3976 u14 14) u76 76),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z1114,(R Z4794 u76 76),Z1114,Z1114⟩,⟨Z1911,(R Z5394 u45 45),Z1911,Z1911⟩,⟨(R u127 Z2865 127),(R (R Z6342 u52 52) u116 116),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4218,(R (R Z7810 u52 52) u116 116),(R (R Z492 u76 76) u106 106)⟩,⟨(R u121 Z1270 121),(R Z4901 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),Z5503,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3204 126),(R (R Z6816 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4392 u45 45) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1545 126),(R Z5024 u14 14),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2339,(R Z5630 u45 45),Z2339,Z2339⟩,⟨Z3498,Z7049,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,Z7293,(R u65 Z66 65)⟩,⟨(R u84 Z952 84),Z4683,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1799,(R Z5296 u48 48),Z1799,Z1799⟩,⟨(R Z2661 u116 116),(R Z5847 u48 48),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4014 u76 76),(R (R Z7671 u52 52) u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R (R Z4817 u76 76) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5419 u93 93),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6554 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z547,(R Z4281 u45 45),(R (R Z7848 u52 52) u116 116),Z547⟩,⟨Z1337,(R Z4940 u14 14),Z1337,Z1337⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5528 u93 93),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3320,(R (R Z6861 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z787,(R Z4437 u45 45),Z787,Z787⟩,⟨(R u127 Z1598 127),(R Z5043 u14 14),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2435 127),(R Z5673 u48 48),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3545,(R Z7108 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3828,(R Z7449 u28 28),(R Z162 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4736 u14 14) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1829,(R Z5328 u93 93),Z1829,Z1829⟩,⟨(R Z2769 u125 125),(R Z5990 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4042 u76 76),(R Z7734 u28 28),(R u71 Z370 71)⟩,⟨Z1196,(R Z4836 u76 76),Z1196,Z1196⟩,⟨(R u71 Z2013 71),Z5445,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z6713,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z629,Z4306,Z629,Z629⟩,⟨Z1372,(R Z4961 u14 14),Z1372,Z1372⟩,⟨Z2230,(R (R Z5567 u48 48) u93 93),Z2230,Z2230⟩,⟨Z3359,(R (R Z6915 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z825 1),(R Z4481 u45 45),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1646,(R Z5208 u93 93),Z1646,Z1646⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5691 u48 48),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3589,(R (R Z7168 u52 52) u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R Z7228 u28 28),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z4606,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1706,(R Z5239 u45 45),Z1706,Z1706⟩,⟨Z2560,Z5803,Z2560,Z2560⟩⟩,⟨⟨Z287,Z3881,(R (R Z7520 u52 52) u116 116),Z287⟩,⟨Z1088,(R Z4778 u76 76),Z1088,Z1088⟩,⟨(R Z1869 u116 116),Z5360,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2851 u63 63),Z6182,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z443,(R Z4102 u14 14),(R (R Z7774 u52 52) u116 116),Z443⟩,⟨(R u84 Z1227 84),(R (R Z4881 u45 45) u76 76),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u102 Z2070 102),(R Z5488 u48 48),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z3058 121),(R (R Z6777 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z704 u110 110),Z4358,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u84 Z1438 84),(R Z4989 u14 14),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2274,(R Z5617 u45 45),Z2274,Z2274⟩,⟨Z3439,(R Z6997 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,Z7267,(R u1 Z38 1)⟩,⟨Z917,(R Z4642 u45 45),Z917,Z917⟩,⟨Z1773,Z5282,Z1773,Z1773⟩,⟨Z2633,(R Z5828 u45 45),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z326 71),(R Z3985 u76 76),Z7613,(R u71 Z326 71)⟩,⟨Z1124,(R Z4800 u76 76),Z1124,Z1124⟩,⟨(R u102 Z1953 102),(R Z5399 u48 48),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2874,Z6370,Z2874,Z2874⟩⟩,⟨⟨Z500,Z4244,(R (R Z7817 u52 52) u116 116),Z500⟩,⟨(R Z1282 u93 93),(R Z4924 u14 14),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2125 121),(R Z5512 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 Z3254 127),(R (R Z6837 u52 52) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4399 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,(R (R (R Z5029 u14 14) u45 45) u48 48),Z1554,Z1554⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5635 u48 48),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3505,Z7069,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,Z7332,(R u65 Z70 65)⟩,⟨(R u84 Z998 84),Z4695,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1813,Z5301,Z1813,Z1813⟩,⟨Z2665,Z5857,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4023 u48 48) u76 76),(R Z7692 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R (R Z4821 u76 76) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),(R Z5425 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6614,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z553,(R Z4286 u48 48),Z553,Z553⟩,⟨Z1341,(R Z4946 u14 14),Z1341,Z1341⟩,⟨Z2198,(R (R Z5552 u48 48) u93 93),Z2198,Z2198⟩,⟨Z3325,(R (R Z6872 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z799,(R Z4443 u48 48),Z799,Z799⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5049 u14 14),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2440,Z5677,Z2440,Z2440⟩,⟨Z3555,Z7124,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3833,Z7461,(R u84 Z186 84)⟩,⟨Z1038,(R (R Z4742 u14 14) u76 76),Z1038,Z1038⟩,⟨(R Z1839 u52 52),(R Z5336 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2803 126),Z6006,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4058 u14 14),(R Z7741 u28 28),(R u1 Z392 1)⟩,⟨(R Z1204 u20 20),(R Z4843 u76 76),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u71 Z2021 71),Z5449,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6737,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4318,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1384,(R (R Z4967 u14 14) u93 93),Z1384,Z1384⟩,⟨Z2238,(R Z5572 u93 93),Z2238,Z2238⟩,⟨Z3376,Z6925,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),(R Z4487 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1656 u128 128),(R Z5214 u45 45),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2509 57),Z5698,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7176,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7192 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4498,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1668 1),Z5219,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2524 57),Z5705,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,Z7469,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R (R Z4747 u14 14) u76 76),Z1056,Z1056⟩,⟨Z1849,(R Z5345 u48 48),Z1849,Z1849⟩,⟨(R u126 Z2813 126),Z6054,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4067 u14 14) u93 93),(R Z7750 u28 28),(R u65 Z415 65)⟩,⟨Z1212,(R (R Z4869 u48 48) u76 76),Z1212,Z1212⟩,⟨(R (R Z2052 u38 38) u48 48),Z5475,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3022 57),Z6745,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z683,(R Z4339 u45 45),Z683,Z683⟩,⟨Z1392,(R (R Z4974 u14 14) u93 93),Z1392,Z1392⟩,⟨(R u42 Z2244 42),(R Z5578 u93 93),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3385,(R (R Z6957 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R (R Z7246 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z897,(R (R Z4622 u45 45) u48 48),Z897,Z897⟩,⟨(R u42 Z1732 42),Z5249,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5811,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z293 102),Z3923,(R (R Z7562 u52 52) u116 116),(R u102 Z293 102)⟩,⟨Z1103,(R (R Z4785 u76 76) u93 93),Z1103,Z1103⟩,⟨(R u102 Z1898 102),Z5386,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u127 Z2856 127),Z6210,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4116 u14 14),Z7799,(R Z461 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z4887 u48 48) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2075,Z5494,Z2075,Z2075⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6791 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4370 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4997 u14 14),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5622,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3469,Z7018,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,Z7274,(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R Z4659 u48 48),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1790,(R Z5288 u45 45),Z1790,Z1790⟩,⟨Z2652,(R Z5835 u45 45),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z331 71),(R Z3992 u76 76),(R (R Z7628 u52 52) u116 116),(R u71 Z331 71)⟩,⟨Z1129,(R Z4807 u76 76),Z1129,Z1129⟩,⟨(R u102 Z1962 102),Z5408,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6450,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z535,Z4255,(R (R Z7825 u52 52) u116 116),Z535⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4931 u14 14),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2140 42),(R Z5517 u93 93),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6845 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4414 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1578 u63 63),(R (R Z5034 u14 14) u45 45),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),Z5641,(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,⟨Z3522,(R (R Z7080 u52 52) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,(R (R Z7393 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),Z4711,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1818,(R Z5320 u48 48),Z1818,Z1818⟩,⟨(R (R Z2743 u54 54) u61 61),Z5954,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4030 u76 76),Z7707,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z4829 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z5434,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R (R Z6666 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4298,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1363 u28 28),(R (R Z4952 u14 14) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2213,(R (R (R Z5559 u45 45) u48 48) u93 93),Z2213,Z2213⟩,⟨Z3337,(R (R Z6881 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z807 u76 76),Z4458,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1634,Z5195,Z1634,Z1634⟩,⟨Z2449,(R Z5683 u45 45),Z2449,Z2449⟩,⟨Z3569,(R Z7134 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3619,Z7208,(R u1 Z13 1)⟩,⟨Z871,Z4508,Z871,Z871⟩,⟨(R u65 Z1694 65),(R (R Z5227 u45 45) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z5792 u45 45),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R (R Z7484 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1073 u93 93),(R Z4769 u76 76),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1857,Z5349,Z1857,Z1857⟩,⟨Z2825,Z6102,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R Z4076 u14 14),(R Z7759 u28 28),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z4873 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2058 102),Z5479,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6752,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z690,Z4345,Z690,Z690⟩,⟨Z1424,(R Z4979 u14 14),Z1424,Z1424⟩,⟨Z2251,Z5589,Z2251,Z2251⟩,⟨Z3413,(R (R Z6980 u52 52) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R Z7252 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R Z4630 u45 45),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1750 102),Z5255,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2610 u116 116),(R (R Z5819 u45 45) u48 48),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3967,(R Z7590 u28 28),(R u71 Z318 71)⟩,⟨Z1108,(R (R Z4791 u45 45) u76 76),Z1108,Z1108⟩,⟨(R u102 Z1903 102),(R Z5391 u45 45),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 Z2862 127),(R Z6310 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4196,(R (R Z7806 u52 52) u116 116),(R (R Z488 u76 76) u106 106)⟩,⟨(R u57 Z1254 57),(R Z4895 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5499,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6813,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4386 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1541 126),(R (R Z5021 u14 14) u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,(R Z5627 u45 45),Z2332,Z2332⟩,⟨Z3489,Z7042,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R (R Z7288 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R u84 Z947 84),(R Z4668 u48 48),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1794,(R Z5293 u48 48),Z1794,Z1794⟩,⟨Z2658,(R Z5841 u48 48),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),(R Z3999 u76 76),(R Z7648 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z4811 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5413,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6514,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z543 u76 76),Z4267,(R (R Z7832 u52 52) u116 116),(R Z543 u76 76)⟩,⟨Z1328,(R Z4937 u14 14),Z1328,Z1328⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z5525 u48 48) u93 93),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3317,Z6858,Z3317,Z3317⟩⟩,⟨⟨Z775,Z4434,Z775,Z775⟩,⟨(R u127 Z1588 127),(R (R Z5039 u14 14) u48 48),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2431,Z5647,Z2431,Z2431⟩,⟨Z3530,Z7104,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,Z7420,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4722,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1823,Z5324,Z1823,Z1823⟩,⟨Z2761,Z5974,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z367 71),(R Z4036 u76 76),(R (R Z7716 u52 52) u116 116),(R u71 Z367 71)⟩,⟨Z1182,(R Z4833 u76 76),Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z5438,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z6698,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,Z4302,Z599,Z599⟩,⟨Z1368,(R (R Z4958 u14 14) u45 45),Z1368,Z1368⟩,⟨Z2222,(R (R Z5563 u45 45) u93 93),Z2222,Z2222⟩,⟨Z3352,Z6903,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),Z4478,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1640,(R Z5201 u48 48),Z1640,Z1640⟩,⟨Z2498,(R Z5688 u48 48),Z2498,Z2498⟩,⟨Z3575,(R (R Z7156 u52 52) u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7222,(R u1 Z18 1)⟩,⟨Z884,Z4598,Z884,Z884⟩,⟨(R u65 Z1701 65),(R Z5233 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),(R Z5799 u48 48),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3866,(R (R Z7510 u52 52) u116 116),(R (R Z269 u14 14) u38 38)⟩,⟨Z1077,(R Z4775 u76 76),Z1077,Z1077⟩,⟨Z1866,(R Z5356 u48 48),Z1866,Z1866⟩,⟨Z2832,Z6138,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4092 u14 14) u45 45),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u65 Z431 65)⟩,⟨Z1224,(R (R Z4878 u45 45) u76 76),Z1224,Z1224⟩,⟨(R u102 Z2067 102),(R Z5484 u45 45),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6757,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z701 u110 110),Z4354,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u84 Z1431 84),(R Z4985 u14 14),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u42 Z2258 42),Z5593,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3430,(R (R Z6990 u52 52) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7261,Z35⟩,⟨Z909,(R Z4636 u45 45),Z909,Z909⟩,⟨(R Z1762 u106 106),Z5279,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2626,(R Z5824 u45 45),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z322 71),(R Z3982 u76 76),Z7607,(R u71 Z322 71)⟩,⟨Z1118,(R Z4795 u76 76),Z1118,Z1118⟩,⟨Z1914,(R Z5395 u45 45),Z1914,Z1914⟩,⟨(R u127 Z2866 127),Z6350,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z496,(R Z4224 u45 45),Z7812,Z496⟩,⟨(R u121 Z1271 121),(R Z4921 u14 14),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),Z5504,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3206 126),Z6822,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4394 u48 48) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),(R Z5025 u14 14),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5632 u48 48),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3500,(R (R Z7051 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,Z7295,(R u65 Z67 65)⟩,⟨Z958,Z4686,Z958,Z958⟩,⟨Z1802,Z5298,Z1802,Z1802⟩,⟨(R Z2662 u116 116),(R Z5848 u48 48),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4018 u45 45) u76 76),Z7674,(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4818 u45 45) u76 76) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5422 u93 93),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R (R Z6562 u28 28) u52 52) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z548,(R Z4282 u45 45),(R (R Z7849 u52 52) u116 116),Z548⟩,⟨Z1338,(R Z4943 u14 14),Z1338,Z1338⟩,⟨Z2189,(R Z5529 u93 93),Z2189,Z2189⟩,⟨Z3321,Z6864,Z3321,Z3321⟩⟩,⟨⟨Z788,(R Z4438 u45 45),Z788,Z788⟩,⟨(R Z1600 u93 93),(R Z5044 u14 14),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u127 Z2437 127),Z5674,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3546,Z7114,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z163,Z3829,(R Z7450 u28 28),Z163⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z4737 u14 14) u76 76) u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1831,(R Z5331 u93 93),Z1831,Z1831⟩,⟨(R Z2770 u125 125),Z5994,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z386,(R Z4043 u76 76),(R Z7737 u28 28),Z386⟩,⟨Z1197,(R Z4840 u76 76),Z1197,Z1197⟩,⟨(R u71 Z2016 71),(R Z5446 u45 45),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R (R Z6729 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z632,Z4307,Z632,Z632⟩,⟨Z1373,(R Z4962 u14 14),Z1373,Z1373⟩,⟨Z2233,(R (R Z5568 u48 48) u93 93),Z2233,Z2233⟩,⟨Z3372,Z6918,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z827 1),(R Z4482 u45 45),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1649,Z5209,Z1649,Z1649⟩,⟨(R (R Z2504 u110 110) u128 128),Z5694,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3591,(R (R Z7170 u52 52) u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7231,(R u65 Z22 65)⟩,⟨(R Z888 u20 20),Z4610,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1712,(R Z5240 u48 48),Z1712,Z1712⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5804,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z288 102),(R Z3895 u76 76),Z7539,(R u102 Z288 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4779 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1870 u116 116),Z5361,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2852,(R Z6194 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u42 Z444 42),(R Z4103 u14 14),(R (R Z7780 u52 52) u116 116),(R u42 Z444 42)⟩,⟨Z1228,(R (R Z4883 u48 48) u76 76),Z1228,Z1228⟩,⟨(R u102 Z2071 102),(R Z5489 u48 48),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z3059 121),Z6780,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z705,Z4360,Z705,Z705⟩,⟨(R Z1443 u76 76),(R Z4993 u14 14),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2276,(R Z5618 u48 48),Z2276,Z2276⟩,⟨Z3443,(R Z6998 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7268,(R u1 Z39 1)⟩,⟨Z932,(R Z4643 u45 45),Z932,Z932⟩,⟨Z1779,Z5283,Z1779,Z1779⟩,⟨(R Z2634 u52 52),(R Z5829 u45 45),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3986 u76 76),Z7614,(R u71 Z327 71)⟩,⟨Z1125,(R Z4801 u76 76),Z1125,Z1125⟩,⟨(R u102 Z1954 102),(R Z5400 u48 48),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2878,Z6374,Z2878,Z2878⟩⟩,⟨⟨Z503,Z4246,Z7819,Z503⟩,⟨Z1288,(R Z4925 u14 14),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R (R Z5513 u45 45) u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3255 127),(R Z6840 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4403 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1555,(R (R Z5030 u14 14) u45 45),Z1555,Z1555⟩,⟨(R Z2347 u125 125),(R Z5636 u48 48),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3506,Z7070,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R Z7333 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),Z4702,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1814,Z5305,Z1814,Z1814⟩,⟨Z2719,Z5858,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4024 u48 48) u76 76),(R Z7693 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R (R Z4822 u76 76) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R Z5427 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R (R Z6622 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z555,(R Z4287 u48 48),Z555,Z555⟩,⟨Z1352,(R Z4947 u14 14),Z1352,Z1352⟩,⟨Z2204,(R Z5553 u93 93),Z2204,Z2204⟩,⟨Z3326,Z6874,Z3326,Z3326⟩⟩,⟨⟨Z800,Z4446,Z800,Z800⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5051 u14 14),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2441 127),Z5678,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3563,(R (R Z7126 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3835,Z7463,(R Z189 u76 76)⟩,⟨Z1041,(R (R (R Z4743 u14 14) u45 45) u76 76),Z1041,Z1041⟩,⟨(R Z1844 u52 52),(R Z5337 u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6014,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4059 u14 14),(R Z7743 u28 28),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R Z4845 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),Z5451,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4322,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1388,(R (R Z4970 u14 14) u93 93),Z1388,Z1388⟩,⟨Z2239,(R Z5573 u93 93),Z2239,Z2239⟩,⟨Z3378,Z6929,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z843 65),(R Z4488 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1657 u128 128),(R Z5215 u48 48),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2512 57),Z5699,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,(R Z7178 u28 28),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z7195,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4502,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z5220,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R (R Z5789 u45 45) u48 48),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,Z7470,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,(R (R Z4748 u14 14) u76 76),Z1062,Z1062⟩,⟨Z1851,Z5346,Z1851,Z1851⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6058,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4068 u14 14) u93 93),(R Z7751 u28 28),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R Z4870 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2055 u48 48),Z5476,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3032 57),(R (R Z6746 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z684,(R Z4340 u45 45),Z684,Z684⟩,⟨Z1393,(R (R Z4975 u14 14) u93 93),Z1393,Z1393⟩,⟨(R u42 Z2245 42),(R Z5579 u93 93),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3386,Z6964,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R Z7248 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),(R (R Z4624 u45 45) u48 48),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1739 102),(R Z5250 u45 45),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2596,Z5814,Z2596,Z2596⟩⟩,⟨⟨Z294,Z3939,(R Z7568 u28 28),Z294⟩,⟨Z1104,(R Z4786 u76 76),Z1104,Z1104⟩,⟨(R u102 Z1899 102),Z5387,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2858,Z6218,Z2858,Z2858⟩⟩,⟨⟨Z472,Z4191,Z7800,Z472⟩,⟨(R u57 Z1248 57),(R Z4889 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2076,Z5495,Z2076,Z2076⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6797,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4371 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4998 u14 14),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5623,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3470,(R (R Z7020 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,Z7275,(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R Z4660 u48 48),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1791,(R Z5289 u45 45),Z1791,Z1791⟩,⟨Z2655,(R Z5838 u48 48),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3994 u76 76) u93 93),Z7639,(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z4808 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1963 102),Z5409,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6478,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z538,Z4262,Z7827,Z538⟩,⟨Z1322,(R Z4933 u14 14),Z1322,Z1322⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5518 u93 93),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z754,(R Z4415 u93 93),Z754,Z754⟩,⟨(R Z1579 u63 63),(R (R Z5036 u14 14) u48 48),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2428,Z5643,Z2428,Z2428⟩,⟨Z3524,Z7083,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,Z7398,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),Z4714,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1819,Z5321,Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),Z5958,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4032 u76 76),Z7708,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R (R Z4830 u45 45) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),(R Z5435 u45 45),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6674,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4299,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1364 u28 28),(R Z4953 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2216,(R (R Z5560 u45 45) u93 93),Z2216,Z2216⟩,⟨Z3339,(R (R Z6883 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z809 u76 76),Z4460,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1635,Z5196,Z1635,Z1635⟩,⟨Z2485,(R Z5684 u45 45),Z2485,Z2485⟩,⟨Z3570,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,Z7211,(R u1 Z14 1)⟩,⟨Z873,(R Z4590 u45 45),Z873,Z873⟩,⟨(R u65 Z1695 65),(R (R Z5228 u48 48) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R Z5793 u45 45),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R (R Z7488 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1074 u93 93),(R (R Z4770 u76 76) u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1859,Z5350,Z1859,Z1859⟩,⟨Z2826,Z6110,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),(R Z4086 u14 14),(R Z7760 u28 28),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),(R Z4874 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2059 102),(R (R Z5481 u45 45) u48 48),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z3046 121),Z6753,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z692,Z4346,Z692,Z692⟩,⟨(R u84 Z1425 84),(R Z4982 u14 14),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2252,(R Z5590 u45 45),Z2252,Z2252⟩,⟨Z3422,(R Z6982 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R Z7253 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),(R Z4631 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1751 102),Z5256,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2611,(R (R Z5820 u45 45) u48 48),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3974 u14 14) u76 76),(R Z7593 u28 28),(R u71 Z319 71)⟩,⟨Z1110,(R (R Z4792 u48 48) u76 76),Z1110,Z1110⟩,⟨(R u102 Z1905 102),(R Z5392 u45 45),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2863,Z6314,Z2863,Z2863⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4199 u93 93),Z7808,(R (R Z489 u76 76) u106 106)⟩,⟨Z1256,(R Z4896 u76 76),Z1256,Z1256⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5500,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6814,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4390 u45 45) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1542 126),(R (R Z5022 u14 14) u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2334,(R Z5628 u45 45),Z2334,Z2334⟩,⟨Z3491,(R Z7043 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R (R Z7290 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z948 84),Z4675,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1796,(R Z5294 u48 48),Z1796,Z1796⟩,⟨Z2659,(R Z5843 u48 48),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z336 7),(R Z4000 u76 76),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R Z4813 u76 76) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5415,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6518,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z544 u76 76),Z4278,(R (R Z7838 u52 52) u116 116),(R Z544 u76 76)⟩,⟨Z1331,(R (R Z4938 u14 14) u93 93),Z1331,Z1331⟩,⟨(R u42 Z2151 42),(R Z5526 u93 93),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3318,Z6859,Z3318,Z3318⟩⟩,⟨⟨(R Z779 u14 14),Z4435,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u127 Z1589 127),(R (R Z5040 u14 14) u48 48),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2432,Z5648,Z2432,Z2432⟩,⟨Z3531,(R (R Z7105 u52 52) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,(R (R Z7421 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4734 u14 14) u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1825,Z5325,Z1825,Z1825⟩,⟨(R Z2766 u125 125),Z5978,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4038 u76 76),(R (R Z7728 u52 52) u116 116),(R u71 Z368 71)⟩,⟨Z1184,(R Z4834 u76 76),Z1184,Z1184⟩,⟨(R u71 Z2010 71),Z5439,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R (R Z6702 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4303,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1369,(R (R Z4959 u14 14) u48 48),Z1369,Z1369⟩,⟨Z2223,(R (R Z5564 u45 45) u93 93),Z2223,Z2223⟩,⟨Z3353,(R Z6907 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z819 1),Z4479,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1643,Z5205,Z1643,Z1643⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5689 u48 48),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3578,(R (R Z7161 u52 52) u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z7223,(R u65 Z19 65)⟩,⟨(R Z885 u20 20),Z4602,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1703 65),Z5235,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R Z5800 u48 48),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3868,Z7513,(R Z270 u38 38)⟩,⟨Z1079,(R (R Z4776 u45 45) u76 76),Z1079,Z1079⟩,⟨(R Z1867 u116 116),Z5357,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2837,(R (R Z6162 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z436,(R (R Z4096 u14 14) u48 48),(R (R (R Z7766 u28 28) u52 52) u116 116),Z436⟩,⟨(R u84 Z1225 84),(R (R Z4879 u45 45) u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u102 Z2068 102),(R Z5485 u45 45),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6760,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z702 u110 110),Z4356,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1433,(R Z4987 u14 14),Z1433,Z1433⟩,⟨Z2262,Z5595,Z2262,Z2262⟩,⟨Z3433,(R Z6994 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R (R Z7263 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z910,(R Z4638 u45 45),Z910,Z910⟩,⟨Z1765,Z5280,Z1765,Z1765⟩,⟨Z2629,(R Z5825 u45 45),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z324 71),(R Z3983 u76 76),Z7608,(R u71 Z324 71)⟩,⟨Z1119,(R Z4796 u76 76),Z1119,Z1119⟩,⟨Z1923,(R Z5397 u48 48),Z1923,Z1923⟩,⟨(R u127 Z2868 127),Z6354,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z497,(R Z4228 u48 48),(R (R Z7813 u52 52) u116 116),Z497⟩,⟨(R u121 Z1276 121),(R Z4922 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z5506,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3208 126),(R (R Z6827 u52 52) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4396 u48 48) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1547 u93 93),(R Z5026 u14 14),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5633 u48 48),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,Z7308,(R u65 Z68 65)⟩,⟨Z969,Z4687,Z969,Z969⟩,⟨Z1805,Z5299,Z1805,Z1805⟩,⟨(R Z2663 u116 116),(R Z5850 u48 48),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4021 u48 48) u76 76),(R (R Z7676 u52 52) u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4819 u48 48) u76 76) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,(R (R Z5423 u45 45) u93 93),Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R (R Z6594 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z550,(R Z4283 u45 45),(R (R Z7851 u52 52) u116 116),Z550⟩,⟨Z1339,(R (R Z4944 u14 14) u45 45),Z1339,Z1339⟩,⟨Z2194,(R Z5530 u93 93),Z2194,Z2194⟩,⟨Z3323,Z6865,Z3323,Z3323⟩⟩,⟨⟨Z794,(R Z4440 u45 45),Z794,Z794⟩,⟨Z1606,(R Z5045 u14 14),Z1606,Z1606⟩,⟨Z2438,Z5675,Z2438,Z2438⟩,⟨Z3547,(R (R Z7116 u52 52) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3830,(R (R (R Z7451 u28 28) u52 52) u116 116),(R Z164 u20 20)⟩,⟨Z1023,(R (R Z4738 u14 14) u76 76),Z1023,Z1023⟩,⟨Z1833,(R (R Z5332 u45 45) u93 93),Z1833,Z1833⟩,⟨(R Z2771 u125 125),Z5998,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z387,(R Z4055 u14 14),(R Z7738 u28 28),Z387⟩,⟨Z1202,(R (R Z4841 u45 45) u76 76),Z1202,Z1202⟩,⟨(R u71 Z2018 71),(R Z5447 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6734,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z638,Z4308,Z638,Z638⟩,⟨Z1375,(R Z4963 u14 14),Z1375,Z1375⟩,⟨Z2236,(R (R Z5569 u48 48) u93 93),Z2236,Z2236⟩,⟨Z3373,Z6920,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z828 1),(R Z4484 u45 45),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1654 u128 128),Z5210,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5695,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3593,(R (R Z7172 u52 52) u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7234,(R u65 Z23 65)⟩,⟨(R u84 Z891 84),Z4612,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u42 Z1720 42),Z5242,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5807,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z289 102),(R Z3899 u14 14),Z7541,(R u102 Z289 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4780 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1871,(R Z5382 u45 45),Z1871,Z1871⟩,⟨(R u127 Z2853 127),Z6198,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u42 Z455 42),(R Z4108 u14 14),(R (R Z7789 u52 52) u116 116),(R u42 Z455 42)⟩,⟨Z1232,(R (R Z4884 u48 48) u76 76),Z1232,Z1232⟩,⟨(R u102 Z2072 102),(R Z5490 u48 48),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3060 121),Z6782,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4362,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1458,(R (R Z4994 u14 14) u45 45),Z1458,Z1458⟩,⟨Z2285,Z5619,Z2285,Z2285⟩,⟨Z3445,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,Z7269,(R u1 Z40 1)⟩,⟨Z935,(R Z4644 u45 45),Z935,Z935⟩,⟨Z1782,(R (R Z5285 u45 45) u48 48),Z1782,Z1782⟩,⟨(R Z2635 u52 52),(R Z5830 u45 45),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3987 u76 76),Z7615,(R u71 Z328 71)⟩,⟨Z1126,(R Z4804 u76 76),Z1126,Z1126⟩,⟨(R u102 Z1956 102),(R Z5401 u48 48),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2888,Z6386,Z2888,Z2888⟩⟩,⟨⟨Z514,Z4247,(R (R Z7821 u52 52) u116 116),Z514⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4928 u14 14),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R (R Z5514 u48 48) u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3256 127),(R Z6841 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4407 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1556,(R (R Z5031 u14 14) u45 45),Z1556,Z1556⟩,⟨Z2401,Z5638,Z2401,Z2401⟩,⟨Z3517,Z7071,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z87,Z3789,(R (R Z7341 u52 52) u116 116),Z87⟩,⟨(R u84 Z1001 84),Z4703,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1815,Z5314,Z1815,Z1815⟩,⟨Z2735,Z5860,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),(R Z4026 u76 76),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R (R Z4823 u76 76) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R Z5428 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6638,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z557,Z4290,Z557,Z557⟩,⟨Z1355,(R Z4948 u14 14),Z1355,Z1355⟩,⟨Z2207,(R Z5554 u93 93),Z2207,Z2207⟩,⟨Z3327,(R (R Z6876 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z804,Z4450,Z804,Z804⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5052 u14 14),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 Z2443 127),(R (R Z5680 u45 45) u48 48),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3564,(R Z7130 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z194,Z3837,Z7464,Z194⟩,⟨Z1044,(R (R (R Z4744 u14 14) u48 48) u76 76),Z1044,Z1044⟩,⟨Z1845,Z5340,Z1845,Z1845⟩,⟨(R u126 Z2807 126),Z6018,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4060 u14 14),(R Z7744 u28 28),(R u1 Z401 1)⟩,⟨(R Z1207 u20 20),(R Z4846 u76 76),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2023 71),Z5452,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6739,Z3018,Z3018⟩⟩,⟨⟨Z679,Z4334,Z679,Z679⟩,⟨Z1389,(R (R (R Z4971 u14 14) u45 45) u93 93),Z1389,Z1389⟩,⟨Z2240,(R Z5574 u93 93),Z2240,Z2240⟩,⟨Z3380,(R (R Z6930 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z845 65),Z4490,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1658 u128 128),Z5216,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2518 57),Z5700,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,Z7181,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,Z7198,(R u1 Z7 1)⟩,⟨Z859,Z4504,Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z5223 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),(R Z5790 u45 45),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,Z7471,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z4749 u14 14) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1853,Z5347,Z1853,Z1853⟩,⟨(R u126 Z2816 126),Z6074,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4070 u14 14),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R Z4871 u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2056 u38 38) u48 48),Z5477,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u57 Z3033 57),Z6749,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z686,(R Z4342 u48 48),Z686,Z686⟩,⟨Z1421,(R (R Z4976 u14 14) u93 93),Z1421,Z1421⟩,⟨(R u42 Z2246 42),(R Z5581 u93 93),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3388,Z6968,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R Z7249 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R Z4625 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1741,(R Z5251 u48 48),Z1741,Z1741⟩,⟨(R Z2607 u116 116),(R (R Z5817 u45 45) u48 48),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3947 u48 48),Z7574,(R u7 Z305 7)⟩,⟨Z1105,(R Z4787 u76 76),Z1105,Z1105⟩,⟨(R u102 Z1900 102),Z5388,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2859 127),(R (R Z6226 u52 52) u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z483,Z4192,(R (R Z7801 u52 52) u116 116),Z483⟩,⟨(R u57 Z1250 57),(R Z4890 u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2081,Z5496,Z2081,Z2081⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6804 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4374 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4999 u14 14),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2293 u76 76),(R (R Z5625 u45 45) u48 48),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3471,(R (R Z7032 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R (R Z7276 u52 52) u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z944 84),(R Z4662 u48 48),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1792,(R Z5290 u45 45),Z1792,Z1792⟩,⟨Z2656,(R Z5839 u48 48),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3995 u76 76) u93 93),(R (R Z7641 u52 52) u116 116),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R Z4809 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1966 102),Z5410,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2914,(R (R Z6486 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R Z540 u76 76),Z4263,(R (R Z7828 u52 52) u116 116),(R Z540 u76 76)⟩,⟨Z1325,(R Z4934 u14 14),Z1325,Z1325⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5523 u93 93),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6849,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z758,(R Z4416 u93 93),Z758,Z758⟩,⟨Z1584,(R (R Z5037 u14 14) u48 48),Z1584,Z1584⟩,⟨Z2429,Z5644,Z2429,Z2429⟩,⟨Z3527,Z7084,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3809,Z7416,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),Z4715,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1820,Z5322,Z1820,Z1820⟩,⟨Z2748,Z5962,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z365 71),(R Z4034 u76 76),(R (R Z7710 u52 52) u116 116),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R (R Z4831 u48 48) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),(R Z5436 u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R (R Z6682 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4300,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1365 u28 28),(R Z4954 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2219,(R (R Z5561 u45 45) u93 93),Z2219,Z2219⟩,⟨Z3341,(R (R Z6899 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z810 u76 76),Z4462,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1637,Z5199,Z1637,Z1637⟩,⟨Z2487,(R Z5685 u45 45),Z2487,Z2487⟩,⟨Z3572,(R (R Z7150 u52 52) u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R (R Z7213 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z881,(R Z4592 u45 45),Z881,Z881⟩,⟨(R u65 Z1698 65),(R Z5231 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z5794 u45 45),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3863,Z7503,Z247⟩,⟨(R Z1075 u93 93),(R Z4771 u76 76),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1862,Z5354,Z1862,Z1862⟩,⟨Z2829,(R Z6130 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z428 65),(R Z4088 u14 14),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),(R (R (R Z4876 u45 45) u48 48) u76 76),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2061,(R Z5482 u45 45),Z2061,Z2061⟩,⟨(R u121 Z3047 121),(R Z6754 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z695,Z4347,Z695,Z695⟩,⟨Z1427,(R (R Z4983 u14 14) u45 45),Z1427,Z1427⟩,⟨(R u42 Z2256 42),(R Z5591 u48 48),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3425,Z6983,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R Z7254 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),(R Z4632 u45 45),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1754,(R Z5277 u45 45),Z1754,Z1754⟩,⟨(R Z2612 u116 116),(R (R Z5821 u45 45) u48 48),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3975 u14 14) u76 76),(R Z7594 u28 28),(R u71 Z320 71)⟩,⟨Z1113,(R Z4793 u76 76),Z1113,Z1113⟩,⟨Z1909,(R Z5393 u45 45),Z1909,Z1909⟩,⟨Z2864,Z6334,Z2864,Z2864⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4206,Z7809,(R (R Z490 u76 76) u106 106)⟩,⟨(R u121 Z1265 121),(R Z4899 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5501,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R Z3120 u128 128),Z6815,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4391 u45 45) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1544 126),(R Z5023 u14 14),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2336,(R Z5629 u45 45),Z2336,Z2336⟩,⟨Z3495,Z7046,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R (R Z7292 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z950 84),Z4682,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1797,(R Z5295 u48 48),Z1797,Z1797⟩,⟨(R Z2660 u116 116),(R Z5845 u48 48),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4002 u76 76),Z7663,(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z4814 u76 76) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5418 u93 93),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R Z2928 u128 128),(R (R Z6526 u52 52) u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z545,Z4280,(R (R Z7844 u52 52) u116 116),Z545⟩,⟨Z1336,(R Z4939 u14 14),Z1336,Z1336⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5527 u93 93),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3319,Z6860,Z3319,Z3319⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4436,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u127 Z1597 127),(R Z5042 u14 14),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2433 127),(R Z5672 u45 45),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3534,Z7107,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3827,(R Z7446 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4735 u14 14) u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1827,(R Z5327 u93 93),Z1827,Z1827⟩,⟨(R Z2767 u125 125),Z5986,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4039 u76 76),(R (R Z7732 u52 52) u116 116),(R u71 Z369 71)⟩,⟨Z1191,(R Z4835 u76 76),Z1191,Z1191⟩,⟨(R u71 Z2012 71),Z5440,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R (R Z6710 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4304,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1370,(R Z4960 u14 14),Z1370,Z1370⟩,⟨Z2224,(R (R Z5566 u48 48) u93 93),Z2224,Z2224⟩,⟨Z3357,Z6913,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z823 1),Z4480,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1644,Z5206,Z1644,Z1644⟩,⟨(R Z2502 u110 110),(R Z5690 u48 48),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3579,(R (R Z7165 u52 52) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R (R Z7225 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R Z886 u20 20),Z4603,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u65 Z1704 65),Z5238,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,Z5802,Z2556,Z2556⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3875,Z7518,(R (R Z272 u14 14) u38 38)⟩,⟨Z1082,(R (R Z4777 u48 48) u76 76),Z1082,Z1082⟩,⟨(R Z1868 u116 116),Z5359,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2838,Z6174,Z2838,Z2838⟩⟩,⟨⟨Z440,(R Z4100 u14 14),(R (R (R Z7768 u28 28) u52 52) u116 116),Z440⟩,⟨(R u84 Z1226 84),(R (R Z4880 u45 45) u76 76),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z2069 102),(R Z5486 u45 45),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z6762 u52 52) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z703 u110 110),Z4357,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1435 84),(R Z4988 u14 14),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2273,Z5596,Z2273,Z2273⟩,⟨Z3437,(R Z6996 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,Z7265,(R u1 Z37 1)⟩,⟨Z915,(R Z4640 u45 45),Z915,Z915⟩,⟨Z1770,Z5281,Z1770,Z1770⟩,⟨Z2632,(R Z5826 u45 45),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),(R Z3984 u76 76),(R (R Z7610 u52 52) u116 116),(R u71 Z325 71)⟩,⟨Z1123,(R Z4797 u76 76),Z1123,Z1123⟩,⟨(R u102 Z1951 102),(R Z5398 u48 48),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2869 127),Z6358,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z499,Z4232,(R (R Z7815 u52 52) u116 116),Z499⟩,⟨(R u121 Z1277 121),(R (R Z4923 u14 14) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),(R Z5509 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z6835,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4398 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,(R Z5027 u14 14),Z1553,Z1553⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5634 u48 48),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3503,Z7056,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,Z7309,(R u65 Z69 65)⟩,⟨(R u84 Z997 84),Z4688,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1808,Z5300,Z1808,Z1808⟩,⟨(R Z2664 u116 116),Z5855,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4022 u48 48) u76 76),(R (R Z7683 u52 52) u116 116),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R (R Z4820 u76 76) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),(R (R Z5424 u48 48) u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6602,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z551,(R Z4284 u45 45),Z551,Z551⟩,⟨Z1340,(R (R Z4945 u14 14) u48 48),Z1340,Z1340⟩,⟨Z2196,(R (R Z5551 u45 45) u93 93),Z2196,Z2196⟩,⟨Z3324,(R (R Z6867 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z798,(R Z4442 u48 48),Z798,Z798⟩,⟨Z1614,(R Z5048 u14 14),Z1614,Z1614⟩,⟨(R u127 Z2439 127),Z5676,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3550,(R Z7118 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3832,(R (R Z7459 u52 52) u116 116),(R u84 Z183 84)⟩,⟨Z1032,(R (R Z4739 u14 14) u76 76),Z1032,Z1032⟩,⟨Z1836,(R (R Z5333 u48 48) u93 93),Z1836,Z1836⟩,⟨(R u126 Z2800 126),Z6002,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4056 u14 14),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),(R (R Z4842 u48 48) u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),Z5448,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6736,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4315 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1377,(R Z4964 u14 14),Z1377,Z1377⟩,⟨Z2237,(R (R Z5570 u48 48) u93 93),Z2237,Z2237⟩,⟨Z3375,Z6921,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z830 1),(R Z4486 u48 48),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1655 u128 128),Z5213,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2507,Z5696,Z2507,Z2507⟩,⟨Z3594,Z7174,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,Z7241,(R u65 Z25 65)⟩,⟨(R u84 Z892 84),Z4614,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u42 Z1726 42),Z5243,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5808,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u102 Z291 102),Z3911,Z7547,(R u102 Z291 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4782 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5383 u48 48),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2854,Z6202,Z2854,Z2854⟩⟩,⟨⟨(R u42 Z456 42),(R Z4114 u14 14),(R (R Z7792 u52 52) u116 116),(R u42 Z456 42)⟩,⟨Z1235,(R (R Z4885 u48 48) u76 76),Z1235,Z1235⟩,⟨Z2073,(R Z5491 u48 48),Z2073,Z2073⟩,⟨Z3071,(R Z6783 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z710 7),Z4363,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,(R (R Z4995 u14 14) u48 48),Z1461,Z1461⟩,⟨(R Z2289 u106 106),Z5620,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3446,Z7011,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,(R (R Z7270 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z4654 u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,(R Z5286 u45 45),Z1787,Z1787⟩,⟨(R Z2637 u52 52),(R Z5832 u45 45),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3988 u76 76),(R (R Z7616 u52 52) u116 116),(R u71 Z329 71)⟩,⟨Z1127,(R (R Z4805 u45 45) u76 76),Z1127,Z1127⟩,⟨(R u102 Z1957 102),Z5404,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6394 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z515,Z4248,Z7823,Z515⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4929 u14 14) u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2131 u106 106),(R Z5515 u93 93),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3257 127),(R Z6843 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4410 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1558,(R (R Z5032 u14 14) u45 45),Z1558,Z1558⟩,⟨(R (R Z2423 u45 45) u48 48),Z5639,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3519,(R Z7072 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3801,(R Z7359 u28 28),Z88⟩,⟨(R u84 Z1004 84),Z4704,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1816,Z5318,Z1816,Z1816⟩,⟨(R (R Z2740 u54 54) u61 61),Z5864,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4027 u76 76),Z7701,(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R (R Z4824 u76 76) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),(R Z5429 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6642,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z561,Z4291,Z561,Z561⟩,⟨Z1358,(R Z4949 u14 14),Z1358,Z1358⟩,⟨Z2210,(R Z5555 u93 93),Z2210,Z2210⟩,⟨Z3333,(R (R Z6879 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z805 u76 76),Z4451,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5054 u14 14),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2444 127),(R Z5681 u45 45),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3566,(R Z7132 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,Z7465,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R (R Z4745 u14 14) u76 76),Z1046,Z1046⟩,⟨Z1846,Z5343,Z1846,Z1846⟩,⟨(R u126 Z2809 126),(R (R Z6022 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4062 u14 14),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),(R Z4847 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,(R Z5473 u45 45),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z6741,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z680,(R Z4337 u45 45),Z680,Z680⟩,⟨Z1390,(R (R (R Z4972 u14 14) u48 48) u93 93),Z1390,Z1390⟩,⟨Z2241,(R Z5575 u93 93),Z2241,Z2241⟩,⟨Z3382,Z6950,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z847 65),Z4492,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z5217,Z1659,Z1659⟩,⟨(R u57 Z2521 57),Z5702,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3611,Z7189,Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37418 ok37418)
