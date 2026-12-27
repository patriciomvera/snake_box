import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s34179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 3422871587) (lf 8412679151501408124952) (lf 3422871587) (lf 3422871587)) (node (lf 5570617411) (lf 8855491115348650704982) (lf 5570617411) (lf 5570617411)) (node (lf 15369543845) (lf 107763548586026) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268778629) (lf 3391845) (lf 10268778629) (lf 10268778629)) (node (lf 129204227498147) (lf 117661166649416) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311039013063) (lf 16442900502) (lf 119311039013063) (lf 119311039013063)) (lf 1941677)) (node (node (lf 14027071633) (lf 12080021511) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 8633977040986658373676) (lf 11879702701) (lf 11879702701)) (node (lf 1513254010252492816) (lf 93467615510536) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2023669)) (node (node (lf 10330573015638421454856) (lf 1144024264971190279) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12684976283) (lf 1117012566570106934) (lf 12684976283) (lf 12684976283)) (node (lf 8120901705) (lf 87970996813846) (lf 8120901705) (lf 8120901705)) (lf 17249067249))) (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 10773348927599370608674) (lf 9150620972045170425880) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6778560517) (lf 1144040763820064870) (lf 6778560517) (lf 6778560517)) (node (lf 16577781927) (lf 118760007204926) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206973497100812292) (lf 3309935) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390292645) (lf 139652339056726) (lf 97318390292645) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 1103492970386636836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 110621361578709332567834702)) (node (node (lf 14161240211) (lf 1785863) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 8781532959386884407304) (lf 123709085524113) (lf 123709085524113)) (lf 8121147495)) (node (node (lf 972865490711117960) (lf 139653010219134) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564735) (lf 8633977051981774651456) (lf 1564735) (lf 1564735)) (node (lf 1117012018962432152) (lf 7969849206241004863510) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 105565196386356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 9150639029324633423974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876169) (lf 130855843250256) (lf 1876169) (lf 1876169))) (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (node (lf 14027415693) (lf 16443293766) (lf 14027415693) (lf 14027415693)) (lf 9372026984762366017742)) (node (node (lf 47830836387863) (lf 16107266160) (lf 47830836387863) (lf 47830836387863)) (node (lf 169328347856932) (lf 8855401024664405458996) (lf 169328347856932) (lf 169328347856932)) (node (lf 729109) (lf 93467883945996) (lf 729109) (lf 729109)) (lf 16577781975)) (node (node (lf 6375596055) (lf 125354526933016) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117039) (lf 8412679177889687191624) (lf 140200686117039) (lf 140200686117039)) (node (lf 140752589619408) (lf 10738188320) (lf 140752589619408) (lf 140752589619408)) (lf 3260685))) (node (node (node (lf 1105927) (lf 3260753) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 125356540198966) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964805) (lf 1103490769484300296) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 7969930297422576746566) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 15033491467) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 8486313016404165951532) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 76974940848136) (lf 5302214727) (lf 5302214727)) (lf 16175194289)) (node (node (lf 7896026202252887867526) (lf 123157516566539) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578662) (lf 9371810780636921724982) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441649815) (lf 93468420816916) (lf 119311441649815) (lf 119311441649815)) (lf 2007229)) (node (node (lf 123705863954585) (lf 7084369463003828371480) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421873) (lf 9371999941716876279880) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 7969930278730879074340) (lf 15369789635) (lf 15369789635)) (lf 3195163)))) (node (node (node (node (lf 548869) (lf 3391789) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 9150548914451132366872) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 9372062999808240975958) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 130853293113386) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379382255801213173892) (lf 3539301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 126457259802696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 1103500666028621846) (lf 119310502125705) (lf 119310502125705)) (lf 62129856929871)) (node (node (lf 1543675923) (lf 12214255623) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 123159933452332) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027448521) (lf 108860778528776) (lf 14027448521) (lf 14027448521)) (lf 2023651)) (node (node (lf 119307280507029) (lf 1035945571099918422) (lf 119307280507029) (lf 119307280507029)) (node (lf 12013887643) (lf 8486529194683838267446) (lf 12013887643) (lf 12013887643)) (node (lf 12691900403601495359512) (lf 6494019608349008805910) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17249018081))) (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 105564659515436) (lf 12148056227) (lf 12148056227)) (node (lf 15369576645) (lf 1117018066946818148) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 118760409858116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11611021453) (lf 3441009) (lf 11611021453) (lf 11611021453)) (node (lf 130303739125901) (lf 15705260138) (lf 130303739125901) (lf 130303739125901)) (node (lf 1486246156383641610) (lf 1103500667102363686) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 132507192090831)) (node (node (lf 1677893637) (lf 1835143) (lf 1677893637) (lf 1677893637)) (node (lf 3691405347) (lf 8486322028001467220020) (lf 3691405347) (lf 3691405347)) (node (lf 712787) (lf 8781559980984648679432) (lf 712787) (lf 712787)) (lf 8523800663)) (node (node (lf 120407194820755) (lf 1080989262411497483) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956079) (lf 8412679173491640680512) (lf 69823350956079) (lf 69823350956079)) (node (lf 14698561690) (lf 891795195900248086) (lf 14698561690) (lf 14698561690)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 15033860148) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497987) (lf 9372026982006338224234) (lf 118210990497987) (lf 118210990497987)) (node (lf 1117024664420122824) (lf 7969876249829001691198) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1433739) (lf 3187075) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 131956831289446) (lf 7449485359) (lf 7449485359)) (node (lf 15906513037) (lf 2007134) (lf 15906513037) (lf 15906513037)) (lf 9372026984762097385646)) (node (node (lf 84023517546404981246148614) (lf 17046683655) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 1117012566435889204) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 114358605185036) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 12819112095) (lf 136349643374616) (lf 12819112095) (lf 12819112095)) (node (lf 17114325175) (lf 9371909869724328706120) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214162190496) (lf 93469494558756) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3211535))) (node (node (node (lf 581639) (lf 3473749) (lf 581639) (lf 581639)) (node (lf 1368201) (lf 136351656640566) (lf 1368201) (lf 1368201)) (node (lf 48933166964745) (lf 1103512759717183496) (lf 48933166964745) (lf 48933166964745)) (lf 1071986469458493610)) (node (node (lf 5435957257) (lf 810731504870522904) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 8412535047308448284716) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 7305586267904576503816) (lf 7449731143) (lf 7449731143)) (lf 132507057660081)) (node (node (lf 18143619768341) (lf 1080963973643681803) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 8855337975369133785142) (lf 105015642841239) (lf 105015642841239)) (node (lf 972895731106496662) (lf 108861583835156) (lf 972895731106496662) (lf 972895731106496662)) (lf 69826438225983)) (node (node (lf 123708011454617) (lf 9371765728147973521432) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557105825) (lf 1026940576170016854) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007331) (lf 107763280150566) (lf 15504007331) (lf 15504007331)) (lf 3211553)))) (node (node (node (node (lf 548875) (lf 3178801) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 1026943870544150552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 131956429504624) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012120989734) (lf 114361021104176) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 352267) (lf 3457383) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 139651399532616) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 16442982432) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574799)) (node (node (lf 5570224147) (lf 12885426183) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766673) (lf 1117012565899018284) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353743) (lf 9127575560) (lf 132506252353743) (lf 132506252353743)) (lf 1859763)) (node (node (lf 88520954912905) (lf 15034171531) (lf 88520954912905) (lf 88520954912905)) (node (lf 103366039781530) (lf 8855473083357955145782) (lf 103366039781530) (lf 103366039781530)) (node (lf 119311441666201) (lf 107762206408726) (lf 119311441666201) (lf 119311441666201)) (lf 17248821441))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 15033794604) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 1144050659827368056) (lf 1630279) (lf 1630279)) (node (lf 16712081639) (lf 114362497499206) (lf 16712081639) (lf 16712081639))) (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 15302656100) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504387) (lf 1103486374122078256) (lf 14698504387) (lf 14698504387)) (lf 140203907735727)) (node (node (lf 810731505810817156) (lf 15301640203) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 7896071253637961613364) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 6051207673089068548108) (lf 14430134419) (lf 14430134419)) (lf 7986667575)) (node (node (lf 1302559) (lf 94568200896536) (lf 1302559) (lf 1302559)) (node (lf 11732417495893667069982) (lf 9371909865326282195008) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825364418591) (lf 111061009776666) (lf 69825364418591) (lf 69825364418591)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 131953475846196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023109831) (lf 1103464381204840456) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098538) (lf 8781541996272953114686) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 136355146301546) (lf 4228243495) (lf 4228243495)) (node (lf 129756332376204) (lf 1103496271069052996) (lf 129756332376204) (lf 129756332376204)) (lf 202317723713616)) (node (node (lf 118207768879251) (lf 1026915279751708683) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098977826827436180) (lf 9372026952319524274228) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641470535) (lf 7231799298206673846292) (lf 52232641470535) (lf 52232641470535)) (lf 25233924184)) (node (node (lf 1318945) (lf 7895981166252251250712) (lf 1318945) (lf 1318945)) (node (lf 140200551833759) (lf 1053965471529648200) (lf 140200551833759) (lf 140200551833759)) (node (lf 6778806339) (lf 114360215797796) (lf 6778806339) (lf 6778806339)) (lf 3326223))) (node (node (node (lf 1630343) (lf 3277145) (lf 1630343) (lf 1630343)) (node (lf 1450121) (lf 14631305280) (lf 1450121) (lf 1450121)) (node (lf 48933703852041) (lf 1103500665357533196) (lf 48933703852041) (lf 48933703852041)) (lf 15906726117)) (node (node (lf 9731940489) (lf 119856969080856) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 7379562415175108132908) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730831) (lf 90169080578056) (lf 16040730831) (lf 16040730831)) (lf 141303419117745)) (node (node (lf 48930482233367) (lf 963875882433953856) (lf 48930482233367) (lf 48930482233367)) (node (lf 855784546461073558) (lf 8412679167994082541622) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108003719927611542) (lf 130851816718356) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358887615)) (node (node (lf 1008911880453079192) (lf 8486367048604578218008) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231151776) (lf 1035951073959657558) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 118758396592166) (lf 1876069) (lf 1876069)) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 8634103130781108699160) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 1080989269525135460) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 107764890763326) (lf 16577847527) (lf 16577847527))) (node (node (lf 1400971) (lf 3457387) (lf 1400971) (lf 1400971)) (node (lf 11068262641749675245580) (lf 126458199326806) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14564335817) (lf 16443015204) (lf 14564335817) (lf 14564335817)) (lf 61030076833839)) (node (node (lf 14161191059) (lf 13422362631) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 9150620983040286703660) (lf 16174817457) (lf 16174817457)) (node (lf 16175079633) (lf 7969849198544423469064) (lf 16175079633) (lf 16175079633)) (lf 2007269)) (node (node (lf 720660063086346376) (lf 126458870685798) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548461) (lf 9372062982216054931510) (lf 1548461) (lf 1548461)) (node (lf 136904298930329) (lf 118757322850326) (lf 136904298930329) (lf 136904298930329)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 131952938975276) (lf 15369412773) (lf 15369412773)) (node (lf 56630151028807) (lf 8855491123045232099428) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892553) (lf 114362765934666) (lf 1892553) (lf 1892553))) (node (node (lf 647215) (lf 3252619) (lf 647215) (lf 647215)) (node (lf 8707655931444491223180) (lf 16644833400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314768067) (lf 1103500667773452336) (lf 129207314768067) (lf 129207314768067)) (lf 140203773485263)) (node (node (lf 98966046916740) (lf 15704342535) (lf 98966046916740) (lf 98966046916740)) (node (lf 12282388627) (lf 7896107282434980642868) (lf 12282388627) (lf 12282388627)) (node (lf 5973368901) (lf 87970325725196) (lf 5973368901) (lf 5973368901)) (lf 16712130743)) (node (node (lf 6375612447) (lf 109961363914776) (lf 6375612447) (lf 6375612447)) (node (lf 17114341567) (lf 8634103152771341254720) (lf 17114341567) (lf 17114341567)) (node (lf 141302345441489) (lf 107762877497376) (lf 141302345441489) (lf 141302345441489)) (lf 3326217))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 109963377180726) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489772093574) (lf 1103478674856214536) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307900334251) (lf 7969885260326791331908) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 7600842271574581133446) (lf 3539327) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 139654620758136) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 1103500669518282826) (lf 5436465227) (lf 5436465227)) (lf 202317723467824)) (node (node (lf 118209782145171) (lf 119858847449099) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307680295) (lf 8412580088802280210486) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511405016791359471638) (lf 720657310548230164) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2105589)) (node (node (lf 1297054836638023696) (lf 9150359763266782461976) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 175926223028272) (lf 8855473093253559795784) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459523) (lf 8781532974780047196196) (lf 7181459523) (lf 7181459523)) (lf 3277079))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 128655746220096) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614661) (lf 16442884116) (lf 114912455614661) (lf 114912455614661)) (lf 1974509)) (node (node (lf 10805715081) (lf 1143997877296545816) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446929) (lf 9371810775139363586092) (lf 62126769446929) (lf 62126769446929)) (node (lf 1071971074416656582) (lf 7969732104954111623176) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 811091)) (node (node (lf 48929945329673) (lf 1026930675263766600) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107989974220062870) (lf 9371909859828724056118) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401625) (lf 891794096388620308) (lf 5973401625) (lf 5973401625)) (lf 140754603131070)) (node (node (lf 1335331) (lf 8633977029991542095896) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 9371972927815693402198) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 8781532975879558823974) (lf 195719848296484) (lf 195719848296484)) (lf 3227943))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 8486466127796380549144) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 9150639020528540401750) (lf 6644359235) (lf 6644359235)) (node (lf 9003074083391570215076) (lf 108863060230186) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10268844169) (lf 3424613) (lf 10268844169) (lf 10268844169)) (node (lf 15772000427) (lf 14631370824) (lf 15772000427) (lf 15772000427)) (node (lf 14027399367) (lf 1103489670912180246) (lf 14027399367) (lf 14027399367)) (lf 1957999)) (node (node (lf 14027202705) (lf 12080701492) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 9371846803936382615596) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540187664) (lf 96766150443016) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2007267)) (node (node (lf 10330573015638421438472) (lf 1144024265575612488) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819259563) (lf 1026943872557416502) (lf 12819259563) (lf 12819259563)) (node (lf 5973286937) (lf 6272631657866327261206) (lf 5973286937) (lf 5973286937)) (lf 17249067233))) (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 9371981900930087698456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940559313576148996) (lf 1117021365079048298) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 130854635290686) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652990688889487364) (lf 3342703) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 1835226) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1103500666968145956) (lf 1663051) (lf 1663051)) (lf 110620845065368920025317422)) (node (node (lf 7748434236364146507923) (lf 1785867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 7379517383576880857140) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 7674737322161552801800) (lf 132506252353681) (lf 132506252353681)) (lf 8121147479)) (node (node (lf 1270031589404983306) (lf 1035953267681312868) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 35738356211759) (lf 9150485886046581620800) (lf 35738356211759) (lf 35738356211759)) (node (lf 1117015867454455960) (lf 855766398881218582) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 109963242962996) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9150666050922397696102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040049) (lf 14496284760) (lf 2040049) (lf 2040049))) (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 13624713357) (lf 16443326538) (lf 13624713357) (lf 13624713357)) (lf 9372026984762366017710)) (node (node (lf 47832447000599) (lf 16643981319) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856916) (lf 9371909858729212428340) (lf 169328347856916) (lf 169328347856916)) (node (lf 5973254165) (lf 96766418878476) (lf 5973254165) (lf 5973254165)) (lf 16577781943)) (node (node (lf 6375858207) (lf 126454038577176) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117023) (lf 8634040106774604464200) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709555343520) (lf 130852622024736) (lf 123709555343520) (lf 123709555343520)) (lf 3293453))) (node (node (node (lf 73735) (lf 3293521) (lf 73735) (lf 73735)) (node (lf 1368229) (lf 126456051843126) (lf 1368229) (lf 1368229)) (node (lf 40136939708425) (lf 1103492968507588616) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 936859779476357194) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 10201653272) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 9371756731943835041836) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 81372987424776) (lf 6375989323) (lf 6375989323)) (lf 132507191877809)) (node (node (lf 7896026205551489900678) (lf 1026920779659116598) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512784544503578646) (lf 1008916279908171830) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415255) (lf 96766955749396) (lf 135804250415255) (lf 135804250415255)) (lf 1941693)) (node (node (lf 123708011454623) (lf 7896026202248525037592) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 9372026963314640552008) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789603) (lf 93469628776486) (lf 15369789603) (lf 15369789603)) (lf 3277083)))) (node (node (node (node (lf 548871) (lf 3440941) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 9371909843336049639448) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 125359359737956) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 104465416306736) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1138699) (lf 3359079) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 128656283091016) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 16442933274) (lf 13490512009) (lf 13490512009)) (lf 62129856929839)) (node (node (lf 1812111379) (lf 12214919222) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 1026940573351444524) (lf 12953460909) (lf 12953460909)) (node (lf 15101206735) (lf 111059801817096) (lf 15101206735) (lf 15101206735)) (lf 2023635)) (node (node (lf 88520954929289) (lf 1080981567373705302) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466222563498) (lf 8634103147273783115830) (lf 104466222563498) (lf 104466222563498)) (node (lf 123709622509769) (lf 93468555034646) (lf 123709622509769) (lf 123709622509769)) (lf 17249018049))) (node (node (node (lf 1204363) (lf 3522871) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 109962706092076) (lf 15369281699) (lf 15369281699)) (node (lf 13490495621) (lf 1080990369439416422) (lf 13490495621) (lf 13490495621)) (node (lf 16175128805) (lf 13154107460) (lf 16175128805) (lf 16175128805))) (node (node (lf 11610988677) (lf 3457393) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 16107913328) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 16443064362) (lf 13893198019) (lf 13893198019)) (lf 132507192090799)) (node (node (lf 3556974613) (lf 1835019) (lf 3556974613) (lf 3556974613)) (node (lf 3691405331) (lf 8855256909476329340980) (lf 3691405331) (lf 3691405331)) (node (lf 679955) (lf 7969930263337716285448) (lf 679955) (lf 679955)) (lf 8523800631)) (node (node (lf 14698143899) (lf 1144039658738401380) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956063) (lf 8486466149786613104704) (lf 69823350956063) (lf 69823350956063)) (node (lf 14698496154) (lf 7969930271034297679894) (lf 14698496154) (lf 14698496154)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 125356405981236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118211393167559) (lf 9372063010803357253738) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 8781532989073698357310) (lf 1925227) (lf 1925227))) (node (node (lf 1695883) (lf 3219847) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (node (lf 15906414733) (lf 16443621486) (lf 15906414733) (lf 15906414733)) (lf 9372022478413690945710)) (node (node (lf 84023517546408279848181766) (lf 17046790270) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103915996881045) (lf 8855473082258443518004) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721031) (lf 118756651761676) (lf 52232775721031) (lf 52232775721031)) (lf 206716307161176)) (node (node (lf 10671579287) (lf 139648178307096) (lf 10671579287) (lf 10671579287)) (node (lf 17114325167) (lf 123159933681736) (lf 17114325167) (lf 17114325167)) (node (lf 1859683) (lf 96768029491236) (lf 1859683) (lf 1859683)) (lf 3244303))) (node (node (node (lf 1122439) (lf 3490133) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 139650191573046) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852101) (lf 1103472078054785036) (lf 48933703852101) (lf 48933703852101)) (lf 1062978719843958954)) (node (node (lf 3288604689) (lf 819738704125280280) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 8486322023603420708908) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 7969669054559328321544) (lf 7449862223) (lf 7449862223)) (lf 17248952529)) (node (node (lf 13745439023113) (lf 1144014369366392843) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 9371846809433940754486) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270019068054) (lf 114359142055956) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1720444884563640414)) (node (node (lf 123708011454609) (lf 7379562404179991855128) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197630113) (lf 1117012568717590614) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772442819) (lf 108862791794726) (lf 15772442819) (lf 15772442819)) (lf 3244321)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1117015863091724312) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 136354476015736) (lf 14161633475) (lf 14161633475)) (node (lf 16040911075) (lf 118759067680816) (lf 16040911075) (lf 16040911075))) (node (node (lf 614411) (lf 3359083) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 14631485526) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 1103489671583268896) (lf 14564270277) (lf 14564270277)) (lf 69826572574767)) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 8634103141776224976940) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101206729) (lf 130851011411976) (lf 15101206729) (lf 15101206729)) (lf 1728691)) (node (node (lf 119307817394325) (lf 125358956118027) (lf 119307817394325) (lf 119307817394325)) (node (lf 104465551409306) (lf 9371981917422762115126) (lf 104465551409306) (lf 104465551409306)) (node (lf 136903762043033) (lf 108861718052886) (lf 136903762043033) (lf 136903762043033)) (lf 9482770504547611443392))) (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 125355869110316) (lf 11611185285) (lf 11611185285)) (node (lf 47833655337027) (lf 8855473108646722584676) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175128777) (lf 118760544075846) (lf 16175128777) (lf 16175128777))) (node (node (lf 385031) (lf 3391859) (lf 385031) (lf 385031)) (node (lf 130303739076749) (lf 15436873830) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246211) (lf 1103489672657010736) (lf 15772246211) (lf 15772246211)) (lf 140203773485287)) (node (node (lf 83572884127876) (lf 15435874311) (lf 83572884127876) (lf 83572884127876)) (node (lf 12148170899) (lf 8486367063997741006900) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 6272568601973985820684) (lf 14698569923) (lf 14698569923)) (lf 17114800375)) (node (node (lf 2214846491) (lf 98966247473176) (lf 2214846491) (lf 2214846491)) (node (lf 12953575607) (lf 123159933616192) (lf 12953575607) (lf 12953575607)) (node (lf 1576312102153994270) (lf 114359544709146) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3227913))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 136351522422836) (lf 12282290339) (lf 12282290339)) (node (lf 7896134315035445444742) (lf 1103472077786349576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1630363545428901930) (lf 972881979425620030) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 139653681234026) (lf 7449468967) (lf 7449468967)) (node (lf 129755929673868) (lf 1103500669115629636) (lf 129755929673868) (lf 129755929673868)) (lf 202317723713584)) (node (node (lf 100615985504407) (lf 1053936877918584843) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 7379562420672666271798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 675621314274443284) (lf 52232641372183) (lf 52232641372183)) (lf 16712130777)) (node (node (lf 35736342749209) (lf 981879286967664664) (lf 35736342749209) (lf 35736342749209)) (node (lf 9371810785588483047582) (lf 1117015866312949832) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778806307) (lf 118758262374436) (lf 6778806307) (lf 6778806307)) (lf 3162391))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 15033958464) (lf 96768164659336) (lf 96768164659336)) (node (lf 12101460473106039095364) (lf 1103472078591655956) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1941739)) (node (node (lf 10805715085) (lf 1035911486239457304) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 8633941012189639344172) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198023) (lf 7231862342004387381256) (lf 13893198023) (lf 13893198023)) (lf 9445818464107209818288)) (node (node (lf 48929945346057) (lf 963880277192015879) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220161190) (lf 8486466144289054965814) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 7674728321559367811092) (lf 1777753) (lf 1777753)) (lf 140204310388927)) (node (node (lf 1008911880453079184) (lf 9150449835259330035736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595480224) (lf 1053965472469172310) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 195719848542276) (lf 11140841510) (lf 195719848542276) (lf 195719848542276)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 8855464059666025971736) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899512387) (lf 1117018066544164964) (lf 4899512387) (lf 4899512387)) (node (lf 16040911047) (lf 108864402407486) (lf 16040911047) (lf 16040911047))) (node (node (lf 1663115) (lf 3539307) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 128657222615126) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311039013001) (lf 1103486373316771876) (lf 119311039013001) (lf 119311039013001)) (lf 69826438324303)) (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 9371981911925203976236) (lf 16174686353) (lf 16174686353)) (node (lf 15101206673) (lf 7305793433487435923464) (lf 15101206673) (lf 15101206673)) (lf 2007221)) (node (node (lf 972865490711134356) (lf 131956428636167) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953559221) (lf 7896107289032050409536) (lf 12953559221) (lf 12953559221)) (node (lf 1117015867454570696) (lf 10067099670) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 136350985551916) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 9150639028225121796196) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175112393) (lf 130855440597066) (lf 16175112393) (lf 16175112393))) (node (node (lf 81605370723245044590002182) (lf 3375481) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486540) (lf 17047486590) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8634058124478159274122) (lf 1103512762401538096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140203773485231)) (node (node (lf 98966248267908) (lf 15704342539) (lf 98966248267908) (lf 98966248267908)) (node (lf 1466531) (lf 8486403092794760036404) (lf 1466531) (lf 1466531)) (node (lf 680005) (lf 90169349013516) (lf 680005) (lf 680005)) (lf 17114783975)) (node (node (lf 2080595991) (lf 117657945423896) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 9150611986836148224064) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709622460577) (lf 108862389141536) (lf 123709622460577) (lf 123709622460577)) (lf 3178765))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 117659958689846) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 16442785800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307900137643) (lf 7969930296323065118788) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187857) (lf 83571943604235) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 6715425585324827770924) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 1103500669920936016) (lf 5436465223) (lf 5436465223)) (lf 16175194349)) (node (node (lf 118209782210711) (lf 900819990092513334) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 8486367065097252634678) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 90169885884436) (lf 119311441748167) (lf 119311441748167)) (lf 2105581)) (node (node (lf 1297071879269629968) (lf 9371720692151699734552) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 175926223028256) (lf 9371981927318366765128) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181459491) (lf 7674737337554715590692) (lf 7181459491) (lf 7181459491)) (lf 3326231))) (node (node (node (lf 9740205143286557491204) (lf 3342687) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 131954281152576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 1103500665894404116) (lf 119310502125765) (lf 119310502125765)) (lf 16175177901)) (node (node (lf 11879456905) (lf 1143997876691730443) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 7896107278036934131756) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 8781388844198808289288) (lf 1712209) (lf 1712209)) (lf 811059)) (node (node (lf 48930482233353) (lf 1035937874518523976) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 123159933534262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 909808494898135060) (lf 66526426882121) (lf 66526426882121)) (lf 140754603065534)) (node (node (lf 2617548835) (lf 9150485864056349065240) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 8634112172065223917654) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 8781541983078813581350) (lf 15369789637) (lf 15369789637)) (lf 3260711))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 8634040080386325397528) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 9371999949413457674326) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 114360618450986) (lf 1892455) (lf 1892455))) (node (node (lf 13490069641) (lf 3457381) (lf 13490069641) (lf 13490069641)) (node (lf 15772016811) (lf 15034024008) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 1103490770423824406) (lf 114912455614601) (lf 114912455614601)) (lf 62129856929895)) (node (node (lf 7674638256168252833928) (lf 12080021515) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460911) (lf 9150548925446248644652) (lf 12953460911) (lf 12953460911)) (node (lf 1513271052884099088) (lf 104462731952136) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2007251)) (node (node (lf 88520954929301) (lf 1144024264971190283) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819259547) (lf 1035951071812173878) (lf 12819259547) (lf 12819259547)) (node (lf 8120901657) (lf 6493992586751244533782) (lf 8120901657) (lf 8120901657)) (lf 17249067201))) (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 98967589650476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495683) (lf 1117024663613931632) (lf 13490495683) (lf 13490495683)) (node (lf 131407143526599) (lf 108864805060676) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988890464952330) (lf 3375473) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 95119232770189) (lf 15302606948) (lf 95119232770189) (lf 95119232770189)) (node (lf 1486230763019452426) (lf 16443031590) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 110621361578709332299202606)) (node (node (lf 1220629) (lf 1785995) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 7896026217641687826484) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609906933904) (lf 7969885227341442498568) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8121147447)) (node (node (lf 1270031589404983306) (lf 1053967664244621323) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 35738356211743) (lf 9371846814931498893376) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410684874907) (lf 7969876227838769135638) (lf 120410684874907) (lf 120410684874907)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199971) (lf 117659824472116) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821735768226848774) (lf 9372063008604333998182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974473) (lf 130856380121176) (lf 1974473) (lf 1974473))) (node (node (lf 1695889) (lf 3506553) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (node (lf 15906513093) (lf 16443375696) (lf 15906513093) (lf 15906513093)) (lf 8855513644349823500462)) (node (node (lf 84022336846697872777953286) (lf 16644104312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 123159933517876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 565269) (lf 107761535320076) (lf 565269) (lf 565269)) (lf 16577650871)) (node (node (lf 10805829787) (lf 128653061865496) (lf 10805829787) (lf 10805829787)) (node (lf 12819292335) (lf 8855401035659521736776) (lf 12819292335) (lf 12819292335)) (node (lf 140752589619360) (lf 91270471270436) (lf 140752589619360) (lf 140752589619360)) (lf 3326221))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 128655075131446) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852103) (lf 1103500665089097736) (lf 48933703852103) (lf 48933703852103)) (lf 1071986469458690250)) (node (node (lf 2214731785) (lf 10200743947) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 7379517379178834346028) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 666607517949919240) (lf 7449731147) (lf 7449731147)) (lf 16175177937)) (node (node (lf 7896026205551422750854) (lf 1035927978913873974) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512780695877238806) (lf 8486403093894271664182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 104463537258516) (lf 118211661586583) (lf 118211661586583)) (lf 140753864851644)) (node (node (lf 106113677861009) (lf 8412535036313332006936) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691323553) (lf 9372062992111659581512) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772475619) (lf 96768163708966) (lf 15772475619) (lf 15772475619)) (lf 3326235)))) (node (node (node (node (lf 155659) (lf 3457325) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 123159933288472) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 126458871365734) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 107763951239216) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 106507) (lf 3408231) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 131954818023496) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013061) (lf 1103472079396962336) (lf 119311039013061) (lf 119311039013061)) (lf 69826572574823)) (node (node (lf 1812127763) (lf 12214255627) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1035947772606201900) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 114358336749576) (lf 16174948559) (lf 16174948559)) (lf 2023603)) (node (node (lf 119307817394327) (lf 1117010364392734806) (lf 119307817394327) (lf 119307817394327)) (node (lf 104466222563482) (lf 8855464076158700388406) (lf 104466222563482) (lf 104466222563482)) (node (lf 136904298930391) (lf 96767089967126) (lf 136904298930391) (lf 136904298930391)) (lf 17248952545))) (node (node (node (lf 1597579) (lf 3244351) (lf 1597579) (lf 1597579)) (node (lf 99517413499043) (lf 117659287601196) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543813) (lf 1144040764222718054) (lf 15369543813) (lf 15369543813)) (node (lf 15504023753) (lf 130855037943876) (lf 15504023753) (lf 15504023753))) (node (node (lf 774698310208405636) (lf 3482023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511117) (lf 16644784248) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698537163) (lf 1103500667370799146) (lf 14698537163) (lf 14698537163)) (lf 140203907735783)) (node (node (lf 99516071190675) (lf 1835147) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 9371765743541136310324) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 8781623031379431981064) (lf 14698602707) (lf 14698602707)) (lf 7986798679)) (node (node (lf 14698111123) (lf 1144039658134208523) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672815) (lf 8855401031261475225664) (lf 69823216672815) (lf 69823216672815)) (node (lf 120410617757850) (lf 91269800181786) (lf 120410617757850) (lf 120410617757850)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 126455917625396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 9372063014101892137072) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076604459) (lf 7969885257028256448574) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 139653412798566) (lf 4228243499) (lf 4228243499)) (node (lf 129756332376260) (lf 1103489673596534846) (lf 129756332376260) (lf 129756332376260)) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 900814492534374444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098981675319574692) (lf 9371981916323250487348) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52232775720983) (lf 130851279847436) (lf 52232775720983) (lf 52232775720983)) (lf 25233924214)) (node (node (lf 12819095707) (lf 6715389545532692463640) (lf 12819095707) (lf 12819095707)) (node (lf 17114325151) (lf 1117012567778066504) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 107763145932836) (lf 6913040483) (lf 6913040483)) (lf 3260687))) (node (node (node (lf 1237127) (lf 3539285) (lf 1237127) (lf 1237127)) (node (lf 1450149) (lf 109964048269376) (lf 1450149) (lf 1450149)) (node (lf 44535120437257) (lf 16442818572) (lf 44535120437257) (lf 44535120437257)) (lf 1071985919098699946)) (node (node (lf 5436088337) (lf 900803493189845003) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622125) (lf 8855256905078282829868) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448523) (lf 84671522357256) (lf 14027448523) (lf 14027448523)) (lf 17248952497)) (node (node (lf 48929945346069) (lf 900825483422728199) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 981902378725457974) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 118757188632596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1720444884563640382)) (node (node (lf 864779649745617040) (lf 7896071238244798824472) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 869299194305052832) (lf 1144034166481862742) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772442787) (lf 111061815083046) (lf 15772442787) (lf 15772442787)) (lf 3277089)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 1144037460855996440) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235375299) (lf 1035953273251348580) (lf 15235375299) (lf 15235375299)) (node (lf 15504007367) (lf 130853695766576) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155211) (lf 3391851) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 15034138710) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 119310502109321) (lf 1103500666699710496) (lf 119310502109321) (lf 119310502109321)) (lf 69826438324327)) (node (node (lf 10403094675) (lf 12885426187) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 9150611975841031946284) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948553) (lf 7231979435594699227144) (lf 16174948553) (lf 16174948553)) (lf 1108019663920054450)) (node (node (lf 119307280490633) (lf 136354072559623) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581245) (lf 9371999931821271629878) (lf 1581245) (lf 1581245)) (node (lf 136904298930377) (lf 111060741341206) (lf 136904298930377) (lf 136904298930377)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 126455380754476) (lf 15369347237) (lf 15369347237)) (node (lf 56629748359235) (lf 9150621013826612281444) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974503) (lf 13288325190) (lf 1974503) (lf 1974503))) (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (node (lf 6936768500368374268044) (lf 15705309290) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772377291) (lf 1103490772168654896) (lf 15772377291) (lf 15772377291)) (lf 131407411994831)) (node (node (lf 98966248267922) (lf 15436144742) (lf 98966248267922) (lf 98966248267922)) (node (lf 1499315) (lf 9150449850652492824628) (lf 1499315) (lf 1499315)) (node (lf 14698569875) (lf 6493929530858903093260) (lf 14698569875) (lf 14698569875)) (lf 16712130791)) (node (node (lf 2214846487) (lf 100065759117336) (lf 2214846487) (lf 2214846487)) (node (lf 12953575599) (lf 1026940574693621824) (lf 12953575599) (lf 12953575599)) (node (lf 1576329145188204574) (lf 91270202834976) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3260681))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 139650057355316) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 1103473177297993736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630361895557480490) (lf 8781623061066245931070) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (node (lf 129756332327052) (lf 1103512763743715396) (lf 129756332327052) (lf 129756332327052)) (lf 1657386792661942320)) (node (node (lf 118208171548823) (lf 900818890580885556) (lf 118208171548823) (lf 118208171548823)) (node (lf 1098981675319459988) (lf 7896071254737473241142) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511432038939215151174) (lf 87970862596116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018073)) (node (node (lf 35736342700049) (lf 8486276976612030644248) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 1144037464077221960) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 130852890460196) (lf 7181492323) (lf 7181492323)) (lf 3211543))) (node (node (node (lf 9739988966106397196292) (lf 3211615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 125357211287616) (lf 1400875) (lf 1400875)) (node (lf 12101460469257547055112) (lf 1103473178103300116) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 15906726061)) (node (node (lf 11879456909) (lf 1080947482513244184) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 8855301941074556616748) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 7305649318299359805448) (lf 16040714443) (lf 16040714443)) (lf 974947)) (node (node (lf 18143619751945) (lf 123158724673543) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220161174) (lf 8855401025763917086774) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973401673) (lf 882786897133862932) (lf 5973401673) (lf 5973401673)) (lf 140754603131118)) (node (node (lf 8265006124671624741008) (lf 7896107267041817853976) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1153027620231053472) (lf 1117015867252473942) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 195719848542244) (lf 130853024677926) (lf 195719848542244) (lf 195719848542244)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 8634112137980363456536) (lf 55528894275589) (lf 55528894275589)) (node (lf 6778560579) (lf 1144039664308437092) (lf 6778560579) (lf 6778560579)) (node (lf 16040911015) (lf 111063425695806) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 131955757547606) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027399305) (lf 1103489671851704356) (lf 14027399305) (lf 14027399305)) (lf 69826438324271)) (node (node (lf 12013723795) (lf 13422362635) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 9371999926323713490988) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174948497) (lf 7674728314962298044424) (lf 16174948497) (lf 16174948497)) (lf 2023543)) (node (node (lf 972861642219094152) (lf 136354475212807) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 981894682815037504) (lf 12953559213) (lf 12953559213)) (node (lf 1008925627905540248) (lf 130851950936086) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260675))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 139649520484396) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883331) (lf 9150666049822886068324) (lf 56630687883331) (lf 56630687883331)) (node (lf 1974501) (lf 118761215164496) (lf 1974501) (lf 1974501))) (node (node (lf 1187979) (lf 3408249) (lf 1187979) (lf 1187979)) (node (lf 8707709974640019669132) (lf 126459138850916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415749) (lf 16443228222) (lf 14027415749) (lf 14027415749)) (lf 140203773452495)) (node (node (lf 1237015) (lf 15704612970) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 9371846808334429126708) (lf 1466515) (lf 1466515)) (node (lf 679957) (lf 91268860657676) (lf 679957) (lf 679957)) (lf 17114783959)) (node (node (lf 6375596059) (lf 14630977560) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372703) (lf 9371972915721065496640) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345441441) (lf 114359947362336) (lf 141302345441441) (lf 141302345441441)) (lf 3195149))) (node (node (node (lf 13221666949) (lf 3211601) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 14631223350) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1103486371437723656) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 972885277960503364) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1140957193) (lf 100064618266635) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 7379508371979579588652) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 134704670687320) (lf 6376005711) (lf 6376005711)) (lf 17248952559)) (node (node (lf 6715326495144419672198) (lf 963870384875814966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 8855301946572114755638) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 738671709057744916) (lf 119311441748119) (lf 119311441748119)) (lf 2105533)) (node (node (lf 10625612834976808763408) (lf 8486313005409049673752) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1441187619047604256) (lf 8855491107652069310536) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 7969885242734605287460) (lf 15504023779) (lf 15504023779)) (lf 3490073))) (node (node (node (lf 9740205143287027277830) (lf 3514795) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745468587) (lf 136352327729216) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 1103472078725873686) (lf 13490512069) (lf 13490512069)) (lf 1941733)) (node (node (lf 14026940553) (lf 11543085067) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 981894681472860204) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434569) (lf 91268592222216) (lf 62127843434569) (lf 62127843434569)) (lf 679987)) (node (node (lf 10330573015638421454868) (lf 1053952273028038728) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819341491) (lf 1026940574022533174) (lf 12819341491) (lf 12819341491)) (node (lf 48934106505241) (lf 936830092662407188) (lf 48934106505241) (lf 48934106505241)) (lf 140204243271870)) (node (node (lf 2885984291) (lf 9371846792941266337816) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 9150621006130030886998) (lf 5033730115) (lf 5033730115)) (node (lf 15369789605) (lf 8781559997477323096102) (lf 15369789605) (lf 15369789605)) (lf 3309863))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 8855401009271242670104) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 9372026971011221946454) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365607) (lf 118758665027626) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 13490135177) (lf 3506533) (lf 13490135177) (lf 13490135177)) (node (lf 15771984035) (lf 125357748158536) (lf 15771984035) (lf 15771984035)) (node (lf 14564270279) (lf 1103496267982045206) (lf 14564270279) (lf 14564270279)) (lf 69826572574827)) (node (node (lf 1204243) (lf 12080734260) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 9371909854331165917228) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226540187664) (lf 107761266884616) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2007219)) (node (node (lf 84122774184073) (lf 123159664713814) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819194011) (lf 1144037462869262390) (lf 12819194011) (lf 12819194011)) (node (lf 66526426767385) (lf 91269531746326) (lf 66526426767385) (lf 66526426767385)) (lf 17249018097))) (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 100067101294636) (lf 11611185315) (lf 11611185315)) (node (lf 15369543875) (lf 1144050659424714872) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 114362363281476) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940485) (lf 3408241) (lf 9731940485) (lf 9731940485)) (node (lf 103915460059277) (lf 15436824678) (lf 103915460059277) (lf 103915460059277)) (node (lf 12175328513094792527882) (lf 1103489671985922086) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 140203907735787)) (node (node (lf 3556941843) (lf 1835015) (lf 3556941843) (lf 3556941843)) (node (lf 3557187603) (lf 8412535051706494795828) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 8781541966586139164680) (lf 1728595) (lf 1728595)) (lf 8523800679)) (node (node (lf 10671579283) (lf 1080989263955099748) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 981902379396546624) (lf 69823350956087) (lf 69823350956087)) (node (lf 14698561738) (lf 7969885235038023893014) (lf 14698561738) (lf 14698561738)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 3260743) (lf 2483200005) (lf 2483200005)) (node (lf 56628540137507) (lf 14631206964) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768159698950) (lf 9150666053121420951658) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040009) (lf 7305793463174249873470) (lf 2040009) (lf 2040009))) (node (node (lf 1302667) (lf 3539321) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 128658296356966) (lf 4228259887) (lf 4228259887)) (node (lf 14027366541) (lf 16443441240) (lf 14027366541) (lf 14027366541)) (lf 9372026984762365821102)) (node (node (lf 84023517438318590189256710) (lf 16643981323) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347742228) (lf 1035947773143072820) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531272257321074708) (lf 108861046964236) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 9372063017957162926262)) (node (node (lf 10805829783) (lf 131951596797976) (lf 10805829783) (lf 10805829783)) (node (lf 12819292319) (lf 9150548940839411433544) (lf 12819292319) (lf 12819292319)) (node (lf 140752589553824) (lf 8781397866791225835556) (lf 140752589553824) (lf 140752589553824)) (lf 3162383))) (node (node (node (lf 319495) (lf 3391829) (lf 319495) (lf 319495)) (node (lf 1450151) (lf 131953610063926) (lf 1450151) (lf 1450151)) (node (lf 44535120453641) (lf 134699301978120) (lf 44535120453641) (lf 44535120453641)) (lf 1071986469458690218)) (node (node (lf 3288473609) (lf 10201686040) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 7896026213243641315372) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 82472499068936) (lf 6375989319) (lf 6375989319)) (lf 16175177905)) (node (node (lf 1253401) (lf 1080963975187660854) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 8633977046484216512566) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004270019068102) (lf 107762072190996) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2089087)) (node (node (lf 123705863905425) (lf 8855256894083166552088) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744817) (lf 123159933796438) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 104464745218086) (lf 15504007363) (lf 15504007363)) (lf 3178785)))) (node (node (node (node (lf 286731) (lf 3522861) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 1026940572009267224) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 128657894621290) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 108863462883376) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 221195) (lf 3424615) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 136352864600136) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399365) (lf 1103478676466827296) (lf 14027399365) (lf 14027399365)) (lf 62129856897071)) (node (node (lf 3422740499) (lf 12214951990) (lf 3422740499) (lf 3422740499)) (node (lf 16174686381) (lf 1080983768879988780) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573321) (lf 118756383326216) (lf 123709085573321) (lf 123709085573321)) (lf 1859795)) (node (node (lf 119307280507017) (lf 1144031962157006934) (lf 119307280507017) (lf 119307280507017)) (node (lf 104466222497946) (lf 9371972910223507357750) (lf 104466222497946) (lf 104466222497946)) (node (lf 123709622509721) (lf 104463671476246) (lf 123709622509721) (lf 123709622509721)) (lf 17248952513))) (node (node (node (lf 1335443) (lf 3309887) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 14631141420) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 1144046261780856944) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 111063962566726) (lf 1892581) (lf 1892581))) (node (node (lf 253969) (lf 3539313) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 17047437438) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772278987) (lf 16443113520) (lf 15772278987) (lf 15772278987)) (lf 140203907735759)) (node (node (lf 99516071190661) (lf 15301927012) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 7379562419573154644020) (lf 1482931) (lf 1482931)) (node (lf 14430134467) (lf 81373255860236) (lf 14430134467) (lf 14430134467)) (lf 7986798647)) (node (node (lf 981871590588432522) (lf 1080992560946429963) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216672799) (lf 9150548936441364922432) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364418639) (lf 108861986488346) (lf 69825364418639) (lf 69825364418639)) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 128654940913716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023044291) (lf 1103458883646619656) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 891817186132803646) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433735) (lf 3359103) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 131957099724906) (lf 7449468971) (lf 7449468971)) (node (lf 114362766885004) (lf 1103490773510832196) (lf 114362766885004) (lf 114362766885004)) (lf 62129856716849)) (node (node (lf 100615582834835) (lf 119858311290924) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098981675319574676) (lf 9150666023434607001652) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106488855) (lf 82473304375316) (lf 48934106488855) (lf 48934106488855)) (lf 206716307161176)) (node (node (lf 12819095703) (lf 7379472332187444281368) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833775) (lf 1144034165542338632) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181475939) (lf 108862657576996) (lf 7181475939) (lf 7181475939)) (lf 3293455))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (node (lf 1351817) (lf 117660629778496) (lf 1351817) (lf 1351817)) (node (lf 48933166948361) (lf 1103490769752735756) (lf 48933166948361) (lf 48933166948361)) (lf 16175177963)) (node (node (lf 5436219409) (lf 963853892201398296) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688749) (lf 9371765739143089799212) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027448519) (lf 87970057289736) (lf 14027448519) (lf 14027448519)) (lf 16174948529)) (node (node (lf 18143619768329) (lf 900825483422728203) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 1008923976489680950) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270018969750) (lf 9932881940) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1720444884563509310)) (node (node (lf 1008894837821472912) (lf 8412580072309605793816) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1153027620231151792) (lf 1026943874704900182) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8634112179769926238370) (lf 114360350015526) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178789)))) (node (node (node (node (lf 548899) (lf 3260721) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 8486529178191163850776) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 1053967671760863332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007335) (lf 8781623053369664536624) (lf 15504007335) (lf 15504007335))) (node (node (lf 1269899) (lf 3441003) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 125358687682646) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13490495625) (lf 1103478676735262756) (lf 13490495625) (lf 13490495625)) (lf 61030076833871)) (node (node (lf 12013707411) (lf 12886040640) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 9371972904725949218860) (lf 12953460881) (lf 12953460881)) (node (lf 14027399313) (lf 7305766411889671651336) (lf 14027399313) (lf 14027399313)) (lf 2040053)) (node (node (lf 119307817394313) (lf 125359358771207) (lf 119307817394313) (lf 119307817394313)) (node (lf 1548469) (lf 9372026953419035902006) (lf 1548469) (lf 1548469)) (node (lf 123709622395033) (lf 114359276273686) (lf 123709622395033) (lf 123709622395033)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 128654404042796) (lf 12148056197) (lf 12148056197)) (node (lf 47834058006599) (lf 9371981942711529554020) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040039) (lf 130855172161606) (lf 2040039) (lf 2040039))) (node (node (lf 647199) (lf 3539315) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 16107962480) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129207314800843) (lf 1103496269726875696) (lf 129207314800843) (lf 129207314800843)) (lf 131407411994799)) (node (node (lf 810731505810817156) (lf 15435874315) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388643) (lf 9371810779537410097204) (lf 12282388643) (lf 12282388643)) (node (lf 981902380672499858) (lf 82472767504396) (lf 981902380672499858) (lf 981902380672499858)) (lf 16712130775)) (node (node (lf 4228128799) (lf 105563317338136) (lf 4228128799) (lf 4228128799)) (node (lf 12953575583) (lf 1117012567241195584) (lf 12953575583) (lf 12953575583)) (node (lf 12913288357382309134366) (lf 96767761055776) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3293449))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 105565330604086) (lf 12282355879) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 1103475376321282056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13355938164155175485482) (lf 7674737355146901635140) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 139654083887216) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 1103500669249847366) (lf 1695823) (lf 1695823)) (lf 1657386792661942320)) (node (node (lf 118209782161559) (lf 963869285632622644) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 981890284097372214) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 7231844334202947633172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153058410315284696)) (node (node (lf 10625612834976808763408) (lf 8855211858086892765208) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356162593) (lf 8634112164368642523208) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024035) (lf 7969849213937586257956) (lf 6913024035) (lf 6913024035)) (lf 3227927))) (node (node (node (lf 79791760533807327459983364) (lf 3277151) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827026571307) (lf 126456722931776) (lf 58827026571307) (lf 58827026571307)) (node (lf 12101460473106039095304) (lf 1103478675661520916) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16175177957)) (node (node (lf 14026940557) (lf 1116976279532273688) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 9150449846254446313516) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 7674584199774221926408) (lf 16040714439) (lf 16040714439)) (lf 974899)) (node (node (lf 48930482233365) (lf 123158725189704) (lf 48930482233365) (lf 48930482233365)) (node (lf 1107986125593821334) (lf 9150548930943806783542) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901719) (lf 7969885233938512265236) (lf 8120901719) (lf 8120901719)) (lf 1153061708850118846)) (node (node (lf 1008911880453030032) (lf 1008916277894905880) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1153027620096835744) (lf 8855464093750886432854) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1603336999258325028) (lf 7969849215037097885734) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 8855473066865280729112) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6778593349) (lf 1117019166055792742) (lf 6778593349) (lf 6778593349)) (node (lf 16577781959) (lf 114361960628286) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351106279510409228) (lf 136353804124246) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14564270217) (lf 1103490771363348516) (lf 14564270217) (lf 14564270217)) (lf 69826438291503)) (node (node (lf 14161207443) (lf 13422911560) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 9150666019036560490540) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353737) (lf 7969876220142187741192) (lf 132506252353737) (lf 132506252353737)) (lf 8523817079)) (node (node (lf 972865490711134344) (lf 136354475335800) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685058221) (lf 8486403099391829803072) (lf 12685058221) (lf 12685058221)) (node (lf 1117015867454570648) (lf 7305766419586253045782) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3293443))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 100067638165556) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687948871) (lf 9372026978707803340900) (lf 56630687948871) (lf 56630687948871)) (node (lf 2040037) (lf 13959413840) (lf 2040037) (lf 2040037))) (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 128658162139236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513099) (lf 16443277380) (lf 15906513099) (lf 15906513099)) (lf 140203773452463)) (node (node (lf 47830433718291) (lf 16107044875) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482805) (lf 8412679166894570913844) (lf 1482805) (lf 1482805)) (node (lf 729157) (lf 7453232280287582666764) (lf 729157) (lf 729157)) (lf 17114783927)) (node (node (lf 4228112407) (lf 15033630744) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117047) (lf 1008923977697640520) (lf 140200686117047) (lf 140200686117047)) (node (lf 141302345375905) (lf 118757993938976) (lf 141302345375905) (lf 141302345375905)) (lf 3244301))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 15033876534) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 1103489669972656136) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 8781623064364780814404) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 117656804573195) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 981883686356418604) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 1103512765085892696) (lf 7449747535) (lf 7449747535)) (lf 16175194321)) (node (node (lf 7895918115861830975622) (lf 963870381587218443) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 9150449851752004452406) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 91269397528596) (lf 135804250415303) (lf 135804250415303)) (lf 2007277)) (node (node (lf 106113677910169) (lf 8855247886883911794712) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926222913568) (lf 9150639012831959007304) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 8781541981979301953572) (lf 15772459235) (lf 15772459235)) (lf 3162395))) (node (node (node (lf 9731907717) (lf 3375461) (lf 9731907717) (lf 9731907717)) (node (lf 11611234467) (lf 139650862661696) (lf 11611234467) (lf 11611234467)) (node (lf 110514274869385) (lf 1103478675795738646) (lf 110514274869385) (lf 110514274869385)) (lf 15906676909)) (node (node (lf 11879587985) (lf 11543863340) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 8486403088396713525292) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843385361) (lf 8781397851398063046664) (lf 62127843385361) (lf 62127843385361)) (lf 1666396739890462770)) (node (node (lf 10330573011789929414664) (lf 1080973870792310856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819341467) (lf 1080983769551077430) (lf 12819341467) (lf 12819341467)) (node (lf 66526426882073) (lf 972858889681436692) (lf 66526426882073) (lf 66526426882073)) (lf 17249067257)) (node (node (lf 2886000675) (lf 1008923974476415000) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 9371981935014948159574) (lf 5033746499) (lf 5033746499)) (node (lf 15906676933) (lf 96768432144426) (lf 15906676933) (lf 15906676933)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p34179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2084406c8ad10193f2602a81329e8f039c7a34fc789923a2a7e2c39d056d3f0e03681c7031605727e0c39f1f7f1a0415b4f31858e03ac1eb82fa90073cc44014e7b8f220e7473d4fbd8d0213327ddc03102713ee6012803108a93ede2dd852488b701c422d482f8d4e20b63c0877a8ff321e441743f58ff222e441643ed87ea1d741f64fb59bda0d746ca4859906221623efc8c90fbd1ff604680e10526010c04f479f80321e7c3fe4fb3821205a40a24fb1838e03627d7c14f02453eb6202842e9f5711342b64e8780a63a1a7d4c2e30d951f3614980e11e110936033824c81771f3405d4fa78b2e17227d2c10309de0362051cf3f01453e8e18280d8860f0c1c06c4fa187ae075a7cfc8410f5d1e8e03180930f463e0a7cec1ed0b893e6e3058f99916622323e4c0bb10a61f227cbc095013613427cac05d02653c2e1658f0a9f27210c429c8cb10a53e2e04c82d701b13ca618a80d8908b03fc0f747cb81763ca40a347c781761f1c3e588c911721ebc4228f8b088112ee04d84ba9f23216c2804f8f88da14027c6c6cf0a053e2e00480789f1300e40514f878d0a2b327c2c7b310093e0e26c806307fe119c22147d18fa202ea7c0c0bb0f8e23243d780789eff018c0b781469efb1ecc42f4f7b8f8e02ea786cf0d049922ce46688b30dfd3dde0318f769ef31ecc40a407d80c601f27bbc03d00e93dd60318f069e3b006405d8f1d0f31201e43c8806909720c44254f3f9e7e02ea7b9c7c901753a3e05d8e8f0a013dc605d85071d1f3a3c3e34f6f9ed20f7a7b6c7b30f7d09e604882789ed7219441887c49e33025407a82ab1e313da645f88368f431e844324f67949e3d9609589c48f3f21e43cf4f638ae206342b347a98f5221aa45fc8c1117d1f3e3e780ba90cf23344334ec38c6a1b2a400c8011d860bea7b0c25f06e53d7e77a83409ebb14643794f5b8e3e1d327acc3f71df703cc79148cf91a2233c77d4f3d89e20362781c0f11e79031e06080c71e053d5e13d80bb1e3a200a7aac8c910013d4e45c87f89ea31fac3d9c8b90f653d1e0338f469e9f019405d8f2902993d3620384d49e970d047a4cef50e993ade0278eb69e8f00ec03a4ef79dee1d323dec8cb0f79204640882fc9e8b39b443f4f118dfe3c4443f4f378122019c0ff8f3704f61fdc46588029e87019c79b4f41812a03dc0564f3f8f8e23243dd4f3d812a01340564f25946a293410d8abc8feb1a1c56647a390961e8605d87a30fa11e5e3fa87fd0f2e1e843d788491e493cee3e580ba9e4b3c9403c4f399172211279bc1ff04993cd604f82fb1e671ef4798c8cb10253cbe04d8f2d89da0362795cf2901753c9e79380ba8faf22e43eb4f298fae22e43e54f278f9a3ad40a248198f422062792c00908853c8e04a8f028fa723243e94f2180ca00f4072816f1e0f01d405d8f070f5d1f8e44f87e29e273c4c3fa4f1f91921fd23f0c8cb0fc1210646488409e3b232c3e44f1b8fce076278cc05701593c5e089815c8fb31f6444f87fa9e2b1f4c789c8c90f5d39d673a88bb1e2323444584f0f8f421ff244ac8cd11293c363fe80bb0f421f3a785c1ff04953c2617d881181762044783c8c90f8d3c1613683f69e07015405648ab91ae1b4c3d3c7a711551eb638f87ad0ed93c0627d84cc9cdf08e4764482b8e3e39ba3d5c7ab10550836105820d0e291ea63d488c48f5b1eb44674eff82ae0dda77ec7210e953bee38f876e9df31d3c77bc3431deb22f440ec8cd10393bc638d8ef08f4b22fc3d2883707b11eb63d688bb0e9d3bce17583d88aab1cb421d85549de30cb41a74eef8e723b7a776c71f0e9d3bae10280349dd31cac3b748339066209e46888269dcf1c5c197834e903f207c1ed87a5106d3b9646788d110353b8e19183429dc3050c1b14edf8f161d5e38b8756916b22d437f4edd8a3a1bca76dc7330eed1f763d487dc90df23444374ed9871a0e3c19d82889daf230440f4309863a0c2406c46db8db61d9276ac02f006217ba769c2f903aa0f7a16fc2df05113b4633984b509993b3e39583a706c13b361c683910132080c17082889d97026c279840d09753b2638d839b06993b1e0c28ec5822604c2761c8c910213b061cc83909d7f1e1475ec39d0ec93aee06280d503dd3ae603884550e82114a75bc06b01f206440444847908e3ad644f87d89d671154758c6150c3e1c52103c397065e0d32102c205040e1c522b4c7410ad201c427984549d5f01c427984529d5b01ac080819709360222755c0f9038e062c0f64ea9823214da753c7090e1e15aa752c4d90a093a8e0188409081604e41a487149d4303e40e3818b03dd3a7e07c806b032e12540444e9d8326168a439c8c910e53a6e0c28e99822604ca0fbc0bf019a07ca0f8c1f7018207c274bc7170e661d5a74ac0d303e53a4e1f48e9181fe0c7a747c8c910b53a3616e86c88adf15bc38585689d1716fc3b24e8989de01c423c840508a93a0e2778e829d0f01ac07e849101113a16277848508a53a0e24285249d031d342fa8e7f917a220646688809cfb1c1473dc6810ec939e6389870b04b20dda73bc7130e16072c0e683749ceb173c37f4e738a1e148406c4e718e3e18a43418e6f8e9a1db445d8e6d91a2233a735c7230afe1d3a090c121035d39a6392874e9ccf0bd436c4e6584120b7c12e429785ea0a5a239c43b08e5) (ReplayFast.packedGroup 6 0xa4413c50d98f061dd286bc0f9032e022286ac5e721a71d0c38a431186220e7434090d181520aea401c2c305f6200c13c4f338526027c79982fca19f072c08d8164a16313cc8584f2b836a3cac0a550cd8ca2432e1d090c984ea0e2a863c3b3066a0e2a455c8ab0ed943162e685f4a1871834860c88b10fd42fe18583f6a17b08c41a650bb8f161d9209dc52d0b5104d609d801f026942e6343876ca16f0b841e950b58e2e1e1c80550b38cde1d92858c40d08a942be4418896a15b1e1c3b250ab868a42a637d85f6a14f20941a050a58e22180a851c4b5207d42861978390a13f0234048906ca13b055c3a28570a1371d141ba5099873608e41aa50978f22170284ac78d0ec9424e04381a0a1231e3428f85c8a11f0c8c1d38362a11b0e6c3b2508b865a0d42844c39b069d421e25a85aca10b1d140ab8374a1070a0c76046538d0e194a840c5df0cc941fe25a85a6a0fb12c42d3507b8f1e0c641fb4fd18e323f4283cc78f0ec917862f185e1006941de38585a69e53024c048865286070c0c794507587321d92839c6b101b141c6391874f20df3da41ed506d85ea0a6a835c2e90d8941a61bf8764a0cf0e841ed50658506199a831c283071541861018288a0bf024c0489056a0bb22fc44b505b86160fba82cc8bf0e9d415e2e78654a0ab019c4248f391e1e3cec007824ca0a7024c272887ca0a3025407980d8a09f101423d84529f333e643064f4d9e9a12ea421c7bd1085110e2218f9f00f141363e987baa097179433250498f9e1fe41d85047807e118c2218f9f00ed411616e86e309e21b127e1c11b1f85410e2cb85c29ff3027c7fc81d8a08306fc1ae814484f7039c16581ff04f540fe29685a6a07b038c022809e9feb19c47fa42ab9df6015415682aaa07716f43b25039807a01e27e7c5ed1f9d189e31286270e290fa61f48efb00aa0aae1559008a06f034c0f64fb585b60c7a207c411081e1c5270ecfb51c390fae1f583e90ec940d62778454a067120422c50318226061c099502f8d5e1dd2789c1fb1eee3c4c125502d865a0d32815c4df09b638ec717861b205311f422a502789ba21f2812c0f51e45408e03681cf01b1408639e901f8f061de280ec6730cd5406e15680ac9e371f4c78d50198cde405e3538668a02b06140f6501386163c0a7d8c06d1f611bc601c8fec8dd31bc43748764a023037401c8074a01f0f4c19a8390a01b0edc06c500b8cf21d92804c1330276045c1a650078d921b1c802c5e50cd5400e1fd8440a0031aa406c4fff822605927e9c1cf00da3f4a7fec15f0062114a7fdc1d901423fe63de87e89fef3cdc217436986de0da438a4ff58bbe19aa7f9c66f0cd53fc67be85009ea33d440ec4fef8c023f627f6cea300e93f7e2948fde9fd713bc2294fe98682207441a83d88033051c75a80188dd71bac372876485670acc15887649fcf21f478d4fe585d21b2213dc28f007209ea7f1c7b300f13f8620284549fbf1e7440d4fdd87f6110a7e3cfc703e53f6e0e782b98226057215ac2b90ec60ad27ecc40508fa10ba7ddc05701e60ac40564fb38ce61d927d2c601085d3e3e3d9807c9f0b1ecc03a427b84f63e1403a4f898cea0aea400c091051a07f44004f7f9e2a01d27bdc83b07b53cde20584090e293cd60de887c9d2f1dfc74b4f21839207b2786c7830e7a1dd2759c0e100860a4c4664ea38f620de63de80a086e30dc4386837890030b0c40048d180463eea466c08d1e691f3604687cc8147023405148cb80ce3c32464c0711d65230602e8ea28f4713843d1479780d21e5a45cc1b51e4115a62b4856a916f03a47c748b589ba141a458c1b51f6522b60388fa4914706d47bf48a1811a3e2244fc2cb1e6d01e6031807880eb018c03a407b80c601ea03bc06300ed092e033824a84f7024413d41a5811e0692221c0690885027e046809e894f024c253444180d21102223c069088d1116034844484a3019c128424f80ce093a0a6c0650299051e0328146829301940a4414b80ca052a0a2c0650289129604984a48953024c25440a1811a0282052c08d0149227646088b4911f23044474829918220a2441c8c11105202646688088f3722e43cd487d91923dea3cac8c90f292146464889c907b2324428483b907a20ea412c83d1049203e41e880e90d721f4435484f90fa213a44cc8ad113122464568890909b22b44264885915a22123cec8d10f39224e46888929117234444548319062228a43dc83110f52196418886490f321e445047f390f21fca43bc89f10ed21c644f88708fdb227c3f6479991961e6241fc8cb107d1fc646587f08dff22dc37f479d91621bfa00cc79d00311e6e3cd80188f331e6400c47958f2a0062785c0671e15068e0d981a29dcf0e5c77342df81320b7a742c0711d093a0e07e8e8286a31c6c1a843538e360d4a12ec06f04b90a2604c828888ab01c422a415d80da05720b1c06d02c505960368164811301ac04440ad812a02b20b0c06d02c1057e036815e8c071c64301434f8e360d3a1aac71b06a90d3638d834c8243025c09041af812e06ba22bc07108ad1166038845888a701c422942078e36081a757c40d1d5d3a7e0298e9e9ccb01bc7324fd789921d927eac7830ec93f4e1748f3c9003200413d4fd18cfa1d9278bc1c700da061478b41a3811e042c0d14fcf8bd600d27e6c29d1f97)) (q (ReplayFast.packedGroup 6 0x3304237854d02e6389447784c51d16067a8fdd21321da1174036806b08c611a490b8d991c52154c2628e8b033e47ec477521380e2484c90f84692443119c71e521f9c6648762388e30a4371a0418f51bb83fe232a200c401237647321a5c01b004e0d2c120521984360d1c89e85f8a42f35d466951bba37611a47215215919e3d6a909c07100d6342468784651a19204e3f888129aff0b140fd82931afd46f605f801b015935fe051809f08721efc7a9824c9afb3d247714d7b804a006c09c4d758052006c38c842e880347342008463237510064948d7508010896014801b08ba10bc2f880e500e201bc01284671bd63e946e7803d03f63ddc3d887f1044a0cfc09c4d799b7a119c6dd4d7580e238d422e84671c7e16e47158029003610bc38c867d1abb47dc3b24d59804a006c0b381329aa718f42924999917a100e40e8ee2880301c46bc840108ce11742018d7d01a202fc0378525229e35c46af86090c6a2662201c45d0802118c234846708053396317842e880701b46bf8d7d1aa635d42dd8d59237a039425e8d7b09c20ffc25288551f4a1ecc7bb8d5c880301ac672435f8c120b4c79d8f39088e005420184011e9e0d7c1ad92118e96483e3ce88baa41b05c42a788eea417423409852098e1e1c242b65207842601bc0358272a40b213c46252038f1e45e2900c81d068d47fe01c8f06a3fb05bc6dc51fb9b3205bc6df51f99c6241562318e269f4b00a400d8fa4802341540088446a3ef009400d8397027147d68bd8750a3e71c7c3b551f1896a1992795c35d05a23caa8f7c1fb235147b61ff84a4a22f06ec88b51eb903a0d028f4c5cd0be5479e10d85f8a3cb01ac046809319c2130c68546e185a60b1468986e11a05110e8ee8d08800f005c0038442a3c7108c41f87b08aab14a42aa51e1873a0c4c1fb51df80d6341a8e3c06d00d6471a8eec46708da38928edc7af108211028ecc029003617fc21751d78cfe1d928eacf770f5e092443e4fe986463fa2823c3fb208d474e89e85f2a3a3429c86251cf9ef20bf28e6c06b1a21472e687817119cd471e8e191c719c601b403591c982d2339a8e3c06d238601ac67751c5804a006c09951c3a38605bc0ba8d4ea38735540b58d808fb309443ec814ca38305ac6cb46e581a202fc37251bf819a02fc0f751bd82d605bc6ac51bb80e238d28dcc3d9107623628dbc01b004e19f43408240a36b20741a151b3872e1d928bed17d11c525de3238976a36301c4036806b1b2634240b78dbaa14b42941a651af80de01b4196837692ef00a400d86430c7e10bc06880bf0a4a01c40358e311a1a389c2318976a35b01b40358d971a1a05bc6de514f81a202fc8a751ab80de01b41df8370a0ab0b1482a51a9858a232a3cbc7970499469e3878713042146961cc838ca347072c8d0c561031e057a8cfc3fb08c211028cec1fb23370b4c1264fe38a023f8c42f5199809a03c4044519789ee1152817c781205d465639f8776a3270b240708f3aa32303cc056518f8a5e463620a8714a31706140af5189895a40fa418c609012619340ff88cb049a227c3ff82f710621a8a8c3d06f0ea1460e8c190210e4a0f2453351858b1617048768e72a3071c8c54e50c7872a431a8c0c1eb0a36171a8bfca4b025627028bec12b120545ee45e88810be545e61ca8764a2ef1ab4855c73b0ee93af63a2871490db1e4475e4869883e21a42a386f90dfa17dc89e834290d321a44368885104a42aa8bac41f22e7173c2f951718e7e0efc894516f8a5a169c8588570a2db0724872516b896a134a8b4c7450acd459e34285d50c9d401604d8099200945961f7916385d61b4a8b0ce2d1a26118c71b515f99fa37a42318deaa2bb378c6f6864d1be9456e44188a8a2b3173c2fa90a7a14e22228abc095013219fc11e82bca2ab08c41aa515387421dda6a0c2931a8145461ff8f1ca29f1b7c29246e58dca14928a6c58d2241452e0f483f6a29339b43b65141813602647fa8095005a00743399140a28f3b8449250178cde405a8a2c66b0cda19bc36451438b0a04ac77c51398cf244e28a0c4d309a2144c217513f8bea44f64428820a27722f43a65137873a025404c8313226d3eae3a08faa8d4b1a9443c87cea273026c04a851909a13b8604d80970b55239e473812b120d1cc63988ee08c27184c38a5131873e44c289bc67b057544d62c99120929f026c81f894ea02f026c04c9016a267173c2fa513184620af2897c785225b07a42e2512b8e7a44a63c28778a24f09ac1fb508d8e364232892c52509a1447604d80972239437e01c90df00ed448e28985c8a2431cdc3ab50bf873a42fa88fc7370b263b7a88ec52d0b593c5678a8144a237024416187cea233019c0fd8794a05310148145117821a1f2a88ac13b0975444e04984e310f9444616881c31e75443e0978354a21b192c144510b8e4e1db2884c0ff220f072406c51059c5211b471e51039ad611b46b3510189ee116287fc0510111233e46788baa1fb17e487dce7f0e9943b603690eca1f3173c2fb50f7a1ca036404b8390a1eb417432850f38da643c63d388c2a1df41bc73450ed80e215ba875c28d04f13696238846d1b4943a632684a6a1cf06ec08681a49e67010c79950e581320b8406c50e381ce01d2870c7990f61437e3d887bd11411f2e03287caa1bb017c01a50db83fa) (ReplayFast.packedGroup 6 0x14948a786cd0dde38dc70782c901ce3d1c3db881905fe0f540f946d791c2001403680711b2620c40b5898d007611746ae8e3101d21b5c418800500da01c46c9816b0212117401d898d11c2357471880e91ae638d40e084dd11ba16f466087df1b52383c1f28d530eca0dfc8738dae9b5301c40378deb00c20b1443e8091011e380c1c38dae9ae720c4002806d00e2364c0b5810908ba238471a81c11ae6051c2a48029003610bc31f859a9ae720c4038845d000a00ec4c6806d1b2605ac4708d5d1c6203a475a87b51eee3e946e748dd80da01c46c9806f1bd601841b88e1b05a20d7446e8f269abb01b40388d9301a202fc03085bb098e14948a78d47097a1bbc71b808d01ba38bc03a8e0f059213943d7887d038238d2470c831000a01b40388d9302d601ac0928e33033a43b44708e349ab30bd41ef4d578b7646fa6a9c0cf017e19e490d498d80e226346dd46e5836a0394372498d931a06d40368071037236a24c6c831000a05d4072803b131a35467c287ea931b20c4002817501ca0762470c54d11dd237e38285a6906301c40358d08880302440ff879886bf037c050434b815a1342112c74b240a11d2002c0d1069602fc22e88df0a4a0014112840100e201bc036806b00c2316c6848cfd19ce341c27381c10aa60fec8a786ef0dc245846818609088e212c1af8ce109821bac68591bd10620a9c68048df800a0894038806b1a12341c22f8d0c86bf023416280e10fa10d2e1af8005044a0d2c038806b1a12341c677845f0b7634321afc35f000a08941a5840100e201ac0dc8c5b19c63424683845f07f6343429588e119c2237c8de839f1af523863e280df008a0282295c06b00e234240368ce70aa6139c06880cf109621ec22385b70c0a18243b3852b1a25237e2dc8fd68dd343c4368452b8dbe1b221afc00500de01ac67e400580e201bc0028deb000a0d2c038852b0dd20d7c2dc8d69198235721afc35f000a0d2c0388d691b76064c8df435f8dd211741af803f000a1004038806103a203940dc91b1229e01d471b87af09d60b4c470887c8dd30d7c236800500e238c2372c16f1ea201d2295c35f007e11b400282250696100422e80cf00e201b4030802723f2364c25f852b038238bc8d88dbb0d0219cc04984e301ca0a2470182cb1e0d1b5e3d780748a5716ec372435f800a08940388e248023230c3a84005800a059c2338463044a35cc008800508c608941a5806d0b760d7c6a8816f1aad0d7e6ac800480230014231822502ce01b46c891bf23f9001623384630802139c112834b08ba034405f807100de01ac0308d530382154c8fc8de906be14948a786ef22c2383430480e7002200121afc06f1bd2154c0e084e70ae6018428c85bb0a5636e42c7859901ca262c46f86e9131a0d7c3a890f10dad35ce8e28d728a5723bc0e085730b1a23dc3a888bd10ce151c29581471aff16cc43d87da9aa701b46c849a18b7636e23d0c7a10a09267e0fd824a91e31a3430547a98f521d423b8c68d074e442a112c45d1aea0d2c06880bf00e2089426287711ad223c429291f70dd51dc6112845d098a01ac6ba834b0ee2338c478806b01a202fc2928fa50dde481c67847718ee2089422e8029003610bc1a5899f01a202fc6a9499f898a35d4478c5b91ab91dc6112845d098e12f4035834b0802034405f806f00da01846a78d5f1a5e07042a9803901ba3e946ad8d7f1ac61bbc29285bb0332471c477903f11e10896035834b08021174037806d00c2089427387711ad634346cb8def0382154c7d28e931ba246b46de803d01ca01d43d788410fa6052c451800d002a4754223477188020894273845d003601ac1a5807100de01b4012846719c633f467391e51f4a3a4c0e0855319de03b43b885c70eba1d543c1899f026e1684745834c933f15cc03081670b1e3cac4c69217131d1dc60358e9319de01b467385530382479427391d91aea3574035806d19ce01bc67e857300c21d542d1899f02ce0d7c7958d130f5a34143b889a0844b0d2c0388d691c620894749c1932389089603580711a1246c41128dba9d171c4c38685709313261c684846f1c49261e23484611a0d0d2e1a592128dd3139c03081c10aa6237c002c0e7058a21f43e587af000a01d21a5ce93080243b422e80d1017e01c4036834b0a4a453c37484691b2615344c346e9a1da01c4037806d1c6636646f88e450aa6182431a898886973a4c03886e9080243b4037806d00d601847458d6d1c6636646f88e1309ce118c8fd81c10aa60b140738e290eba237c2e2887d04e61eec3008fbb0696352c14588a09d1701c420090ed00de01b4035846f08d238946b48d93198213140b9854d11de09cc0cf86011d160e641a54e938dd21004876807100de01b40358e931a06342467e8ce71a1e139c2a58461058a070468384c5130e14644c584c719c2483406680bf004a006c2df921f241607b290fc8df00c2059c0f4897105ea0be405180050f95485e1af87ac9d2701ac67146e980d61ba467186e91d2611a46b64e9380e235a2374c6e924261d7422e80d1019e02fc012801b0dde14942e28e93073e04e2374c40121da117406880bf00e201b40359213242e34246738d0f18b611843748d070a4a1314745920d833e48346775217a42643b422e80d1017e01c4036806b0dde14948fd8e331b26))) (q (q (ReplayFast.packedGroup 6 0x18cc7d4519b861a0afa8cbc27d035603628c9cb4b0d2a2d428c5c6fd068545ee17186c69fc703a47f14ff981be3fe2466c0e111991b5e06f86d691e31c9c4785177811a464a888c06722211e8e07487a29b2b1c8c6ca49778cea25da8abc1bd0349442616d9108a25f163c897514f8f06171245ac0ed116933b626c8cec91bb03d446e435f80820d7a88dc78f23c144360e3918aa1cf046c8d14ee9874e3ba2450c0dd11413e163c28f849e870cbc7a150818ce24202871c39f22ad430e3c4914ca0771e048bb4edb8efe3b6a818c0570481001e3048006a03716a43898390a02b0b8c06c4fff8e1a0e2a7ebc21b05393eee45f874c9f4b0cd41b94f85877e46527a8c8a70da53d1e2c8856e9e870e5c1c54e93803e00c42174e8ba0ba1d3a717c6d921e21d4270ec71306ed37061978397071936be0b18fff03411e5e27a82e30cc21b12003c0070f2d36a639e852d0acd366e02d81389b2b15dc29485589b1b1cb439187291889362e6bc8bdb0d0a2f826bcc68d0d0e2f5a6bac5f91ae7456c3694d5d91f21eb447b4d5383f60b441254d3f809e40c269bc5e9006934462028fea9a171e3c3794ced87fa129216fc61b232d082610482de9343071c0799014931b19cc2f584b30cc9261e01d90e28d87073c1e946c18d82035c361497785060ada470c5cd218a1a3486148dd8546236e02c80ac916311ac07184db0af2467c79c886d90be140224bc053092e0222428c1ef10da07b2418c7210b9a45ec3a64807a41e1d32376c60923351b9e38287010ae11b862d484ba8daf01047fd46a38fee092a2dcc7a50ea114ae0da80eb0f950bfe2dc8764848b09e4403911a83ef02340498d3e819b0b2443e40b78f021d92030c0cd017e07b2002c00500d6018405b81f702d605b468741f7816e0bfc036806b19ce11a46cc40b7800a049403091c702ce01ac17f806d016e339c2338d57238102de002806102d602dc0358005024a01848e3816705fe477c22f8d571a1902de0308005024a471c0b380cd017e07b405b806b00c200140b5845d024a471c62d85bd23b245e205bc061000a04948e38167237d018617f800500da01ac05b8ce702120914686845f09b6341c36b81c10aa61b9c68186a30dda01ac05b845d000a01b46738109048a343417f84db08be341c36b81c10aa61b9c681852b0faa1ef40fb806f19fa316c06780bf00c247647d28cf103f61e641ff8d0b09860fac67080e3013e1f2c14586e1063d1bb605b806b05fe0914686845f23ca341a373c06b00da339c0378cfd058a03bc8f287ca8daf02dc8e6452b816e01ac17f800500da339c08484331a2107de05b806b048a343417f800500da339c0848cef036a03b429587d703ee051a351c04704da33c2295c06b00da339c0da84018fd60762122c06b00da02dc673806f19fa0bfc2008d0707f609143ed884b0d4633bc0da852b1a211a8e17f806b1a0e0fec4c38d0f00da339c0378cfd08ba01c42dd914f22c213a430481f7088d091617f806b080202dc22e89871a1e09142dd80d1017e14940378cfd00da339c00281092082341462d80cd0dd60f8c0f9424580d602dc002806d19ce042467781b5028e15241224401800a01ac03680b719ce04240378cfd18b60bfc22e80d1017e131c6708041097a342c27083ff0d46149420087d520821b5c68281bb19da0dfc3754401811a01bc0358cfd019e018401388530f7a1e6420084a703f634043258cf105120a2c150809f01c2340a36bc0b700d600140368ce708ba0bfc35184fb0212051c2a4854f1162343a351c00500d602dc2638ce1008201b467381090d4633bc12281b506be15243df87d7028d1a8e05b82ff000a0494036806b0b76343c0ce90ed1a22152c477424580d601b405b8ce705fe0014092819911de07de2a98d10816f02dc07380dd05fe119c23181f71c2238342638d4283ef02dc07280dd05fe118c234845d01a202fc0fb86ef0a4a091426389a11c51091669c85bb1a9507de05b80dd05fe119c05f801b198a35240fb86e70dda406c3b241f7a42601c417f846723f202dc06e8d4901ca35e466280cf017e132c1f5831f055a40ec0fb40b7800a00ec03a87af0fa60bfc233800500da02dc6cb8109086638fa05bc6d7048a1ec43de87af10a2001401d82ff08d2117406880cf017e01bc0368027098e02dc6c38d991a6e16ec292914f097a1b343778d9d013e36546c684e90c120b24351864d0516192c1448d8a816f11746ba87af0fa6001417f846901a202fc037806d021220c42dd8525097a1bac46d8147029202dc0dd88dd1b620dfc70e48dd8f5e20f48f648db85fe119c22e8549116325dc2cd483180d60bfc002812500da06748768e430aa623ba122c7b50fda01b41228d811b3610de0dc81d8848b01ac002812500da066446d87af0fa60bfc08482451b8210ce0e08553028d091600281090f5e1f4c3d8803b05fe01bc03088a3116206d42198553086e1e646f9824510f91b5e3d787d305fe119c2318469000a01b47148e271b22042436b85bb1c5636e42a988a28daf0bfc231806f1bd2119c71387b710321ebc4288f1f08ba034406780bf00e201ac0138525229e1b3437791611c1a13a430482c905fa3d0c351828b221a380217fc00508ba034406680bf00e201bc0368831131a37ac6c9816b11c21b5c8ee8e310b76) (ReplayFast.packedGroup 6 0x18f411745398a721d3a44dc88b117514e646188910c1508be29c8781251e40ec117889b149e28dc55f8ac714ca2ca610d85cd227e41e244dd0690d061e048c6928f09462ca481d8ed70b9e193c44b8883113628a453b8a5704361cbc19190f90a76227244dc5cf0c9e226c41d8897110622fc81d8781255628c49548519245246c4833c1d120cd4aae10d9132a55328d451d8a270e5e1d3276bcabd14c2175439783230c9e225c76b889d0a7a0d0a594c4a31496173c3278897117e40ec3c08a490a3217042b98b290c86294a953c5cd0e423a02952c3230e5e1e72834c781105a1dd4385870120d216a2594ce6916514a8e2ea8695242d3bce1d08ef2a54322f440e83410df63a02909c31907dd14e631e853890d31d0c1bb4539845e14e4950878d0a3217042b984a325464a945278a3715a2086c909859915163d9443452a5a54a190c51d8ad9043644cc43f88931cea18d456552a58f1a294c52a921314864a9444b888322e94a9673a863114994a8e3218ac2a5432ad429c822f1562128c5248a3104362ae455d85cf0c6217d4559887f112639d2948c12b137114e611792910a722ad428c878d0b8215cc5698a37157e1c7c10d874f117a4a26440881d068e0d042a290a89ebf3d7c7344539a52208bc25185390a321e342e085732512173c3a888bd110245d42fa821b0c8a28aa944cac50e3e1d3c45e88951cea18d455e45399562173c95085730aee161454a89bf157628c4296928914be1c7c10d832320f2208440d88850f3a14e487c52a1957628c438f821b0e9e22f4440881d21f215141a35291949e292428c878d0b8215cc525929122ea4a7e3228a42a52322144618eed14a94a2e1048fa4a5131d140ab856aa50f0c6468552858a32171a929c5190b810c1e18d8306a4471d042268566a3bf09641b951978e661dd28c6c395252143be390874ca15b086c83cc3230681406e209918c9d870e5485d4bef8aee2fba73ac5d50d2a193a319c4f501b10c561ca833507660e32181c7431f4908be1cc90ad045e1e049479291244e48c483a83a10e0a1c042d48775070e4a2494384c100e2244c49489451216494c91481d121dd08be25684b125260e6418a901b03563b0c1cc90ad01364a144948ab515722aec11783030e3e2ac415b85cf04263a02293c00512b50c5604d8399252612c413f8315095a42b473a85270f1e41e438287010b52465c0368071125215c43194e7587324a4c13f8315215a2ae44a285190f1a477c911452781360e6494984b104fe0c5425685270a321e342e092291cfa16a40d5919703da165c48d452784fe09f49498a4912522ad455d80d9006a465c38f928b0b5204ec1e385270e1e2a5452f91fd0aee0c8c5588e750e9d4a7617582b696533bf4594529b89da17025d8c72317614a6620a85eea52f084c1a0529589da13d437952938a6a06b42d452918772489a947c3c90e7e1de2946c33521a94a2e2d4871323494a2604d84f505d243427bdcf7b11b1403e0d7900e9fff3ffc3bc5283866a0f1c1c5422f86064a0c11782b6a50f0c3c15d4f5f86463d7a942c3990a321e3483a87070e020e2c942806d00de033c1bb83d2a50b0c0c86882e90de54a0e1818035250302ac15d4ec3895a0e6483c83130e0e0aec1c584c1076a3b0c8f050d18606434406c527f8dbe1dd293ec73d0e2949ee39a86289af30e746bc5241a4821d3a77acef50ea149e625d84ed09a949de06a83d2a0b31c7c82c5275873a42ea939c77f2361260e0028982a4670e6413e8029205e1de425d8383079a101c87b80a9246549c60188023026d145e34a8c1481a3145c06c402980520342937c7170f121d92936c52f00693dbe7b7874aa4d70c3c15f52698e560e9c3b652678e4a1d32068c0d1097549963c190aa900f17543908806a4c713ec2e352618e7618a2745c7211d16459a92fd24923f347e446a525d8e1e1c242b3525b8d1a1eb292cc37524af072c08d81aea4ab040429251bd877246f2929c5730aee16042e0856724a3144c540524f8a261702926d18f0975492e44a88a70da1470618591c0a4931c9c346876aa207440c67152479dae0d1a5ecc6870d2a2f62615c6870d2a30aa922c12b13952d2e34386951695490e18786f2a483480445e523f806a0cf491ec5310e2948ee399902ea47320ec1ec5237a05e1e049125235825626da919c51d09a948c61e69226a4470e643c692290eca45b4911522f81de3dc2916c3df1ed21d32882d1051a1d42b638b90aca45714647a652298f1a171a913c7810ef248963808764a4471c1c8d2521f8a1a13d46854daf9b5e067a8dec785237942ee38b90baa437034c0fa48cf919e1d3a90bc43b0c1541e61ce90789af30c2c15f4bdd9af22f72909c5130b2a1702907c4290c05483634387ac93332664734520b904a3b8a902c89911ae1db28fec42d047e180a8fdcd651ae21da46b751f9917e3d6a8efc27f035a0e648ef4315817e02a418a80348c67146418985c10b8e18cc0f485a0a3ef1a3488551e5838a03628f0c3131a15477e8cb80350a3602a42e384d501fe477a18ac51d062a13548efc05f057d476609589be92ab00144aa51d5a0ba3bf287ec41f21f9473638f8e80a38308d415f491b800a246a8dfd05d0ca546f63bd87790e761e5a8d8c7330ef146b608a8138a34707140f946338de6)) (q (ReplayFast.packedGroup 6 0x4d5e9ae935698631d1429883390e292f565ea8c30a6e3055c1b85169a2d21d143898372a13b168c84e859a97ab16045ea536f9c42384c1eb8dbea6db14d42d6536b822e046438a4b778e3e2dda9b4c0c501aa07d29b3c72117fd4d968fc91f2a6c71dcc38a5361874e1eb29afc52509a940361da900ca6b34d642c1857514154d6e9ad85830aea27b29aec5770b0a27b29adc9eb0af22e6a9accbc90af227f2865d0cb21712f1e1d090b8941328242c18579178d4d5e5d7857913e54d561d3882aa6a71c7c9a8c53f06f9273e2c08585139d4d3e2bb858513a12bee2c0857715f52f0e2c0857717854d3625f8764941327ec2ba8a08960b2c142bc89d8980f1c7c3918c06a6971c7c3928b96929b00144a653498d9e1e829a3c0c301820f4a9a2c40508ad4d0e2e7864ea683050c6cc533f85b60f4a865d0cb248d4cf698c834ca6770e9c1ec53398d0e43cc77650918b2e424290bc685242d4cde1dc9020a66b1e0c2e053339ed614125a7cb1f04362d3a6bac41f1ae94cc617a91b896ef1ca43958b769ef73dec934532f90a62172891c7890b2a448a996c789265716643ab53299e2243127d3c5131f4d4aee1e592bb07154c9e28d850b01b14c962b8844d0b4548ce10d9232a14f429c2fa53238e821c5469bc5e71a6d48b691680348023084c0085321a3f24aca467c71f119d4c7e09e8370802300442fa531d858e03bc78452138f1e484a98dc3c90e7e489a98cc229046e00d298bce8104263b2277fc7451dfd4c5629785e71e994c4e29790d4a5ff3dac28052e9907a1eea008c885002109161618244a4231c94908434586460d1273fc74b1cfe44ca4ffc5850aee27fa805c781201545268a488a490ef02ec43b85b2a44f0cd49138fa4a1f32224440883b114e0f6497f86d2868b173c294879d10fe206c87c8545068930be1318376985730ac9748c2ea6230c8c0958342a61f3d14899530d8946133a985c213069948169029246a61300cc0178536a48f173c328429d8436491c14e4b4b96961a145a6480f901e222289ed079227a44ca982c21b22b1142698283d881a314240684edb87963b6c1718f42a60f015409b53058f4e20e2981c11f02c14c0639d8776a5ff1a0c1d08edaa5fb0e8413a8f42a5f714bc93e52f9800a25fa780c4a31e014bde2978714a5eb1a1c95652f389461332978c4a308321332977c68724d142de1c890b707194bb617a86d2a5d7222c45252e98d0a30b2973c1b9183d4b9616b838aa5c709d432852e19186224430652df8d061dd23cdc1fd0f36201413c52dd8d0e1b42869c7190bba434a96dc2f50f494b66213860297a72f4c50949f78b0216144fb50f5a1ea1d325e9c58317a51ea63d48546a5af0c8c3928360a24b025404d80bd0196449296ad2c507152efe96a85770b022efa96acbd30aea2fd2969c323100d4b4638f87250e422e4a967c4f5232d4b362ea86850ca14b2e392872316494b261c6838f01324b12963c09701320e3a962c33b067a00d2961c5e304214b06392872316a94afe1dc83f0a4f349e426952bd85ea0f6295dc2e30eed4ae6391872516dd4ade3c283b90ef102de38c8677016d4ad638f8ef8a5671a1c8f9510b8e320cec2f187148dd31ba477650cd8baa1a54866910aa3bf1d0c8ef51b9a3721db2958c3b31f494ab68798f5aa5571a3436850c9866a4322954c4f708a5491e923880aa52b0cd41e4838ca5170cd41e4838aa487431c1d9928aa47710ec478523784361c7c91951978efe465a8dec395237a1e149544fe985ea086c7f44ef59dea0d1a919d2a11eb5429e37b90a6a46319ec83a4c358baa30d2916c7430bd21c52913c2090715487e19a92ab022a0e428f0c391071a47561708288a30341642fa50fb8e220e2a868c5730ea1416673f874a9e9b1d0438a4ed9866a0f141c54c1f81d647ba5cec717066a1ce438a482d8cf647823d2c7a50e990f7e34182eb0de50f761d38fe886fb43ec8b9422fa3aa39d2014c3df0f0208bc01487170e6646c491d84bb0826105438a837d216900a61ee83df105a1e0411786790052487c28c922903a23d3481792950e3a0bac53c922d15a10f761ef882d0c8618f41ee482d845e00a460f43dd845e487c28c83df0cf200a49148f4d205e13d441686790f02170491492950c8a0e84175871d0ae607441ee8bb70e9622f44408b9c87bb0f7441a8837110222fc3a58ac322ea2f3276bc52917d500a633c8781045e00a404d839920ea48dc91392310e020f2c91990d0983f1e041ca83b90ef63ffc27a86b1230212ea1efc67907bd2ed6095924087bf08bc55486430c7a08bc90f851920b2490c3c684a3245217047a68573252a2abc1ef8b1118363b5c34a8635183d0f7e17581d11dda231c41d83df1db229c25cecb9d22ea2ed2921c22f148d3d3625d8f4d0046464282cd21f0f1a08bc25192ad0a3217042b992430d062a9455685cf0c9e416444b52af80be10ba956c22f155d4846191921086070964181521f845e2a8a8c0c03305113b661ca878f013614648c092032452035c06a921f0e0e0f9476c838b035e00bc14452ab866a0e4494181aea30312ec011922b230202b2807c1af201e0e3a117c679045d4aa61dc8ffea31b1ce41b94539887615ec29c513f912e42be447860aa0d306ac1e685a90e161de276bc5cf0436193c8579132845f) (q (ReplayFast.packedGroup 6 0x19cc5588ab524663d42493c3ef074247dc46b89270c7e2ac25e3c2990cfa29cc14c90af156219e455b8749178d47ce14c867914e60a6485791f2a093412485c523391024fbc89951f3956e18dc5e3867d15612f1e55c871f0ec61d6c7ad88bb1cda47cc518830b0cea0fbc5e38ab4a3e72ae438f923327d942be53982130cfa2ac48578ab30c6e2ae438f8e810b9e19cc55a50af8ec61d6c88d8ab7215e45963218ab8a2371a348628f4511020e844539164a15f431444288c31eb541261d093ba9ae71a346b990c49e9713740e1931c9d1b0e8412183729c170e6c81649278d1a173444288910f4e17cc47886d108be191c542429994e63a3445e88c3117622043d38e6d053218dc3c58ab30c7e2ac44938643156e1a348fb90c50da60e8417583ef073a4fc2493ce8d117a18fc5588637156622049e1429995720a645588927125718f455b492794e63a3445d8e6d0e3e382c3b683a123e60e5446187a7117a225440e8f4b124e180c3178ab3117a225445d8e6d0e3e1db41d0892d1252109c21692c5071643345518ab525260a1c01a4927838624ac4938235047228c452492970da24ab419184dd05de0bdc8244f4b8b961c442ef838b25c62ad2705c63d156e1a343b7c62f1565174e1cd83ad847240b214cca7315721c7c74688bb1cda230c3d388bd112a3d2c55b83ad146248cc52482990eda1b4c1d082eb07da24b44948f43271e081c6e0827500b608a408a81c5248e00d40d78ab50a660d8e25c85a685332ae438f8f4b156e28c49198a49215e3a3445d88271cda230c3d388bd1012220449589290d061a1c34886930d1a2ad455985e52096199c13a938f040e0a1c142805b042617d42e9911b0ede382c1d98a5f06c20d8c0e088cb05ee1b6407182989c17081c3418dc104da0fb47058f2d0d9e4d7288dc92d12520e846e08115006a12e455150af8df60c8498b43ad94e63d2c55b8ab91d1a22ec73688c30f4e22f4440839d06160eb48578977156942be34393bc875b0a2c38f8a731256249c10985f52266172c55a828320ca431c3418a5f0da247cc3b686d303860eb49f14f4b95721c7c3c78319215e28c41ce91611492446c1098f4b07de0c8c1d98a5ea2372ae48578a31073a0c644948d79056e02a41ce878f22360fbc1d0916d10561434341882ca2c308c410350af95721e3c38f9233211a2922746d3e5156e1d9c7ad8ab90c6e18fc3238ab315622a142e6868d215e0bac13886d3114e22a4440888f0be623c420c843108c6117c8b08d0d09e23a32857cf5b157218fc55890af27ce4fc41ca93e8a7e328c49f7c21b27db081c52453e7a7ce2adc9f2c64327c94f9e9f38ab304261a347ad8ab90f1618fc55890c51e8a22041d088a70da60bac9f5c39507dd4f9e31b93e4a15f0e7418593e7156242bc10993e527d318dc3c58ab307de0e847a28643156d3d168fb8f45218942be9f38ab106160e7415f8f5b157218dc3c58ab307de0fdc39385cd074203cc0e481ef223e2a543218647156e2a148fb868d087642bc46a53e78c7e4f967ad8ab8a7c703bc26e8f08a77b173c4428899277a17d29f0c39d06261e3c1f9524ba496193a796c1c5012e04047964f8d81de3e327c0c0631f014e5e01d810b01ca06949cb8076a7bf07042a69388a33f139c8cf53dd89b6153c8cf53db89c20ffc22053d98cc245ea9ebc5df0ccd4f563538666a7a737c41ae8e20a7a3039c03c53cf8c7225929e6c5e520c94f2e038806d12ba256c7a388eaa7930924306497192e20e9c4ae53c78e8a1cfc4c753c58cf246f29e1c213218943c6878874ca78301bc03687110e120dda870d0e100f14efe3c09194a77b491c1098275056d418e1cc9062a7770bac1f750658cea4192915c67924551e7e0fd879f1aa547061ce91c091c31c9c47053b582d24ed295fc785257d4ee61cd907aa3fb1a048fe4977873225da8b5c67322d546c63bf91b0a71f0e5c9c7510d822644329dbc73926593f1e07b8fc69e57019c7954f2780ca3c9a815c4d920554ed60da9388a76711b401f8076a22f023c88b53b18f06171a8d8c7330eea0ba48d853af8b42331a9d6c04f011142f61cf90bca7571a0c368532b8f064caa9d4c39f0ec94cae399932aa3cf0ccc1a7507385ea43e48f3506f83d60f02357d06f0e990f0e357907287830f0c1e080d8a57f0e5495f53a7810e055c2c8819ca74b35b4687816b1b314e8e04a809b09a54e8604b809b0b594e7e0ac856aa6ef4dcc9bb539d829e0dda9cdcc090aea2f925cfcb9f0d2a2e822f1c5e304564e661298210a72f1f843d8521b8186486a9b3c05d026d4bde19a8efea47b1d1497b4d8d9b1a4d9a86ac32d21a947263558666a387470c67791c919c539763a0923c9bff025c04c83909b9339747244d419bfe35046e4538b81364e2a72fd3731d79397672e87691cbd3af62968ebca72b0b5c16e8666a727374c6a582931c254e460e5815ea71f0cbc1a7538d8396046c0ae538b880e00d29c4c109028d380e18982be9c030ddc1b981cf02bd34067008d0108c6380a40fc81f0681423e395908ea70f12c426653859c42390c3b48e44a7071d0c9b98714a70300ec03b537f880a4dd29bec37726f7047c38a53799c26374c1468e06a6ef1d1491e537586620ccc01a5373866e4dca365c0c3018a1b2a9b9c33900694d7672087691c3d) (ReplayFast.packedGroup 6 0x180aa78c68325c550963178c0aa2c719d4a1282b70d06458a919c5cf242139ae1919233117a39aaa77c675050619aaa76c4b5203953ae05680c301ee3b4414454e98eb61334a73cf4109a55396388870906e5533626e81c310f9441e174910690b3059c09a91c28fcb04540d747e381d653320d2c10906ba1e7a004c4dd01c606943f287e310b21f0425280090141538e16e86e3063d409e0769026a9c30e6c77850e987fa43a2a6fc6c10d9213d433554dd895e530aa6dc32f06a153663028444a9af00fc23691baa9ab186c88054d3831a057aa68c46723751ede11187f30f6d533e03880d9005a1152a66c2c91e753f7626d845f1fb90dae06d80788417082c1b5825ca997177c301425182021b7c27882509a57101469554c98372444a79ec1031e79531e3c290aaa98b0d7412546e18cba1b828d2d1a50511530e339904aa9831dcc32f8714a97f1ee443288b6a96306e4a5854bd807e3f8aa5dc4df05aa3cea98bc4db262d3cf616e8f3ca97303940bd8076a96f008c04454b588be400a6a9c35d1aa552ce20682de9f6f1b8c29247d98aa61112128c4991f6d004e0e78164801f13641fe84a6801b06fc032835d001a3cec7a78f5300260942006c00d001e1f62917c6cf245d4dee08e937aa96313747b854af8d9e0bf2a56c1b7058e21f2742c40d1d09437679b90dca957004c1254e5b9cb618244248f0f233946ee07480789e6302448dd489f851a227a72dc60907f613a422341db9e620f5c0db81da8c2718643094d2b88fa0b7a68fd02f01b12f4e5e98d1f08ce396a5e9c45f08c634aa4fbc9f717a5526e1a68ef100b604ca2afc55f0ab61c526c0cdbf19de05cc6c04d859cd22e3a69ac399293534c66988291051a34d2698cd31051e3612a54c9b10256289284ec7590e2e1c142e3909ca94f06d42a7814aa3d747ac66d50df81ba437aa52c0550271528e02e8138a94306ec3f181a4a85f0164a17549f880e10baa4ec0150881526e76081cd071552664e1812b149949169228a54a92f1c541c1866aa92b084c4bb527b8bca49eaa49c0fd275952460108033085d3b1602e8ec4a91f026c04c8ff2a263025404c9130925b44e449651c18cfe4702a46c0ef1005522e04a80990eb61d7415e4dff872a37fa802c6752009522634090749f3f00e47cf9404a90f401c334548582d635928a8c4e122a1520e33e912508524e8aa40c099012e0cd4760547f8f1e4232a3ec515085d451606580c9013602648a2547b90a61292a3cc099012e51da82dc39d20b50e3e04c809707320e3aa3bc395071d428604c8097072e4282a3ac09b012a144c2685473a16240d426854718a66169aa37ca7b14fe47dc53b546da0b245caa35c39905460b6c1c881cd01b151a61cc946904fe4b52a34c035035a4b22a33c4ad0b4d519604c809b1fe9518e1cf8231056d518638c87030e021c5c32482670c51203e1518f028bef0a7c40785f6a8bf13d47f24f6d9eda2282a2ec0f921fd516e862860d0426090c139545984861832a2bc7190e2e096432454558c521922a29c1090382051a8f5c46719ad42a644090a923d532de07480e7196d05260848148840307ec10083409e931c947a49078a8a33e7c9ed544f8506431a788cf110be546163ac9184a89b086c8e8544b84ce0fbaa24d2b1219d511e14c8abaa1e307a4878544583f6510e162824ca8831ec4a1fc7bd06bd50f626d8500a87713747f153b381d24eca8e4c7030ebe4722a1cc759286f07842e254358e4a1abaa19c3a10ef150c60298faca85f1c647d6542d8e021c140e3856aa85704ac52954298e0e1d846ff54278b0a28021bdc74306f54c3e98790b8a84b19d42f28666a1eb175434290f4908b07144225423877249ca94ec2752539508617593bca83f0bd487c541d8f0a0e741df905aa8370ee41f7541987920c0a8a9c2f50da60f6434191529f0b086c8534ddb8d063e1267bccf708d2376aa0bc0e71eed4dde9bb8034a82b1cf43bc4ce980c633a2192c325068533a6032806919d1504e1eb82c71d6550467bc8f76a81f45d42c09058a81b055c0ce540b8d0e19427c6c4df1f1950263fb87bd0ff9501e08a81190b512ff628c84cc94432ff42bc8a20800f13a400351e3807e0ff48f1940581ba01e2a01c1b701da1f42a00c7790d814ffe2778458a7fb1e141e08778a7f71bf42ac53f98b8204042e250f18f22171240bd0f10db1076e0ed87ed102d472e8e5817b02de36629fbc069087221f29fac10d028d4fce9b58130a7e3219428053ef897a169a9f6c60121753de67bc82fa9aa335440ee53e988f234429f3c03900ed4f9625185a68fc31f843f4480383fa0a344014f0981220b0c1468f08a7af191c8cc41f581f2071c0fa53bb8f1217229c8c11b27214d760278136a69f03e40fa531d82c60584060801f0111116e279840d08b54c5e2328500a5c719c49eb436580ca019c1b252a1a33209ca7e2c67b1f894a6e0898160a52f073c0b15233825646d28f9d29b0b4d473e1ca900d1e863e2c1f7515b82ae067a853d15b0dea429a8add2a10e99435607391cf00f142ee02f8240a15f4dd401a812d069d3d46389870d0ad52c169a78b0490eb1c6c86a45b38b6606943f08874978f19cc85d49278da2456c2f9429994e60a6485791f3178e2ae43218ab715661d8c3ad868d124e0bac1858a310cfa))))) (q (q (q (ReplayFast.packedGroup 6 0xce47d7436186c20f6aaa6c0870b22456a8dac6f72369552e359904aaa931e543f78222aa8f025415a4f6987b63da47ad55458036009403595449fdf017c7f7554582720672119c227046600d27ced3f91f39550e30a9028a66b1de499a9341229d50aea1589c8859b0b441668de2aa8307eca0494c4aa5303e45e954ab8e4a1c7c5bc41b3836652aa9a0c1012681541e3939528981b0ce4606539783664e5aa62c2d129891f6627387d8a94f05c4a5354f9896251c28f6c4e123d9538e38195409f6f040c7db41418f160502a5ac4db2969303e3c08c0ea9a7040ca715405838e534a5fec67917f94f9e06e93e69f8b0c4c7e253df807250120fac18b03e94f6627a93d8a7ab05b49ef519f8a96467a9bec66f27a936363a48d8c941319ec504502b8f06541a610c49b1841405619c937c8a731c8c29c4f3381c23cca701c4d72055363638f8d8c94130e7470149f593ea2822688ceaf1a221342335c6650cd613dc80a4eeb80b63baaa55c0df03b14fd60dd93f4a083019c72c94f904923c1a72cc84b0f7201d272bc5c91c3b1d6c2664d238fae3d4ca5590409a3b01940df87ce87cf073487243e187c20f9c3b24d1b85c619848304c4b8e163872352c1c30ed21a925e9cc4b17a611a423284611a39312e6258d1b08de11ac6914d1b9cae11c468d4c4b98963962221c4431c6155063848711212954fe33e851308521332929c78d24a554563c59514aa7b0bc434786d2aa7713ec36c52818e164ada0bec14302f90e26340838925024b12a9cc48705bd370e3678dc2aa6f096c108553582be4edc0b255338e7e4a5419a83c924b154c62518513099943ce879874caa5f1a34415552d82ce3622a95c68d0e4e3d5a927c597249d050639a8756827f050409f8f1ca3af1c648eb534189e2441a942c57f26814636692878d03c2079c1e187750e02349428c86790f1a48c40148bfd09a2398602c91909c13163c2b74d258f1a4a12626c5cd0c15312e6928e60988f0e743c7918c988738246a6828f1c2931066208c430d2a311a620c6870d1a3102622cc45189a1a1462551ff811a018c06e91fe9f6f13c47db55298baa1a54306477d837206dc467466d81b21ae42d585a70e161c3c3be83870cd9147e2cf851f0b41549e25a85a70a6a04cc02e805522d554962c28a0aaa4719ac332952185c61b228a4c79121193d5e8a486d0924f1a3449349f58b0216142bb89f49b0702447ab4d3380ba10ba698cd831a6234caa8fc287042154766da8d8702de33f2a8dc2732a330b9412e5517839a0f4aa8ac39b10670d34386875686c320cc1b055138d1a4ab2a88c3b3066a4212a87c1e52a11532e33894caa8371e141ca941aa8b7173446988d51102223ca2d550d89b6140a944c21b2511542ea76870f210d3fce7e78ff2aa130c5c1fb539782ea4e5a37fc5cd0e5a1bfaa75c5df29da19f4a65916b0406015c15294eaaa0f1cec35ec6bd0ee94dfe038937ea1d313948744d8980ba49c42174d83813a34c46c182931b11541604e828f1a8133ce01c8043008a33caa81c40f08a50086010802f026540de0619036aa0301747fb54ff80b23fdaa7ec79122f153ee3439246a9f3139c2a98446a6e31cec3bc533789c612928edd4d109b6476a8a8c09322a149b603182c51e0d48b61298efea3eb046493651f1865a21d491651598bc208f4a7950d1822a07140d75095881e115a82cc78d2165400633991f09cf71c0473d45f9a0b217e2772c5ed29d930860ca9492983b19d414183990579305e33c90948a2f307428b8c16981f1a9c3bb4c0d87660c545f3c11b06e92f3e83c8ee524d12ece3559000974f0e7c9ba835296f70e6c1aa4b6d8736382c02d8ef08deb0cb409783508d5b1ab439083bf181a1c945bd872317ce096431c8bcb0dea161c9b889be8deb0efc3908c0d0c5e302c31c8bcb0dea2db2356c3bf0e4a2dec1e486ac877f1c8c35683bf1e1a2a4a5b6c41f23e905f63a8817d0fba23124c8c05b00a20672457c32d1dfd0efe1df86ad8e3e1c8461086f50d5a307431c8bcf083e17cc44289908d5b1c7c390862f18410efe34194fb29fa1afc35e86ad29f222bc6078b6d17960efc99b875b0eba1e145d98ba71323230c2c08750877f26443928b7b12521bdc37a83d1077e03645d994ff05d60bd4584862f181602a4a0a8b4522b2084c15a82750ca2226486854ff8e4a2dec1df8bb30742142436954258d024ea2a0ac39f046240b299bd4fd0d5a53e44578723282a2f9a7b0c39b065a382c7b083eea1a3230c41083430a821d425d3c7a70da60bac17a8b09277a50925b6c63929f92d5e27d85c2915f1c944578b6d174e4cdc5ab4ba7a2e229c25b6c8af0e461c945b69171174d419e104837a915f1a0c38e94ff09f61b4445488af117e20ec80f906721a2453aa7fc7830e3a407c2e085c7074215cc0e89186a9fb1c8455354fb8e421acc55354f9a3063042a7bc12b14a115e62c285788c67026c03782e70c652fd63ad876307dd15e62bc8bf4a897144c26a53a59b2e35ac0b58d0c94270e541f849ff93fe284a673d3a52896353c0bc8ce6a89705cc0b68ce2a3971c2c3898374a31b0c4c1f74d2597a611b46924fcb8f16512c8c64811811a0b0c1478810924f17344934f3185963cc26c0d1cb1b010a5614a8fcb06814ea638d93a8a9eb1a1436854f38cfe) (ReplayFast.packedGroup 6 0x3afe38d8c1687d729b45428a8d1d7e1dfc38b948907d540f62f592fa9d7f2a145368ebf20420f341e583a1151e1e0c9478005123e296499385c703a250d275fca85150e2a0481e8ebf0f0614a45478a8d14da2a2c39185770b9e4a3c3a58a591186231c90887a71076290ca128a2b20bb356473381d1273140f61cc839714562a3c7e7cf8514853afe33987830eca1c1483f8a829cd73abc3144d7ba0ee43626aec6a721b21974417870b26fa0e1c2d44d5789f6399a679c5cd0e5a4ca2625c4b50b550fae399901f0742465c34183eb14552e763408ebe93571e049d449a78d0249d24d1c09d2619262e3d394210da5259e05384d092cb0a0c87d94ee867b0cf40a8903c92bb41fc387891a928b0494a6d4929914e4bb248dc4b529da0e1c2d54363800a370c1b180348cbb1c3c38485a70cba4362481ca4304362a1a47bc0051f9d23ce0028ee1266a4362477c12d0afd23ae2a9887691d3079c9d8457f800a4cf2284c00504524c642f5957687d74bb417a8508868309d4a7840bfa56e1c0438583950b4e4f147ea40718b421cf4037c13b271a45ba036c6b3215501ae33e84d4804f044c0af4025a6f6057a002c91b0c8e001200dc5d5242d001600290ed1252162c48d4005804e2514036806f000a0d0400d802511ee15fc0988071238e0f941b8831913160fac4b34027928a01b403780050682006c01288f70afe04c403891c707ca0dc44ae806b19ce355c9d280bf061602b417585a122fa1174697802709261d3467988c30f4e1b4c26f8fe319c501c64a288f70afe001447491ab27822e74002806f00da0dc41d08341063223dc03888f30e8618a43418d5c91d323bc39188eb173a23a4191917d1df10fae7358902804f0d04002830b0036009c12091b7238e1c641f5457f868200141cd857f04da0d522bfc8f7238905f62bf817c91ef24a41a0826d040e35ec47b4935873623e63c881e907e10d064948341128a23e448d492f8cfa452247cc005073601c4037806d00d6190431c8273189624d410988f9069e1c4c3868571173a1d2c45e8881125d258e3399148926b1c748d78962925f24bc862893492c71c9439093ce8683240c4a2891b06824174002806f00da01ac4b18371283a09cc32283a10c8218e410990a7134e26aca9789a292c701bc03582730c8218e41098963254e259282ec06f00d6006c01382730c8209021a0c9450e4a1d3445e881d0646481c1a04f478ce6423247cc005004a006c3c8813902660e6c8a548f7800a01b403581e9033123d69c78193257d23ce47b88f511f2496c4794e4f8cea199a6d1c67928fd312e002806d00d607a42cb819e973b16142bb88ee931f0cbc82e49838d0a4bb24bfcf1f0f5e4f424bec4db088125ee01c8fe292e312fc2d3495b8e421a14879490b9c9e368a471c681057d01863c19300800b00144a280611216238a489c133271d242e4948913123601bc036806b0b2e067c0e8895b12e215dc4bd8d991be20d7448549719236165c035806d033e01c44be8f4712e2263c3c1924e92fb0744030891b08ba244ca1a93ca92b701ac036891b1252165c0cf81d112b6244c0378371235e0e844bd8f69278d25ee2bb907092f303940738f6e92b701b4aa24527a7a63662030c16700c247148e3406182ce0182067c78d27510016002806d00de312c9e08b9c800b190c31f85270c8e244c03580cf0e5600144bf897912b649a446b87a70da60bac31b945b12f5256e038806f0d061a34343897b24f625f2067c0cf0c8e260a293c6470a4d25562e6843b0be64304478494d8426081a067c6370c7e190c3bf86470e2e244c06780bf00de01ac00292f912b625ec4bc894d04e6522418f494d84264314444882520f22554118941f1299563627d8816a75319ec9d452e18b9a4b82ac5d0012b131c3c83f4da19c9e3682ac3c7131b860a1c1c8495d8e461c944ae558584c651520c1c1d51ede039c0c155838d1213f436855818e32442c91f557f9f7a3c0a8f2c09723c955f63ac85c0aaf755ec6a480ef1a8555ee07080e31c2155e63ac876107ed398e26f84eb09ca398a69dc28d1a7539de04b8e772aee1f92a55c4e908894dde1cc838aa4131d142b692090e2627fa7b5c7232955394e26c85011ed6027a4ffd23d26ed15e62bc89fe9c9f393c2a9854d1c99393e727854f1ca555de38a8dc38a6a14cc01a4db79b8636da43ace450d9e384a209c41310e955d6340944aaae707240f9557181fe0f9418f53358f064cd2ab7c74d117a2254879828d0ca1200e390868521de43d495390f31186200c3d380ef0da143d639090f4aadb53bc27a9064aad70baca4a55698a461bcaab3c3d71001559623d90b0a90b52146824f8987320a0c7c45155873e4552ab1c16b23fd40f60d685350245210ea5a884320793cd60478f349e0f15349fa4b6f81ce018c16484e91e0d2d8e5b18b8508762dbaab0c0c101aa149282ec3b916430e541c54b1f9dfa4174966436d86da546258cc52d0ad52c5658a8b1f16423d1458c555f810e1922a7bd4f7138d48be26f922eaabb10949c3555b807603940ba8074aab302441618f3a988b040c2924c41988231127c9d1ed1f264f6aaabc28325c5367e2a5854d1b3d555626888db099953ce11a94f2a73313ec9d845ed850217b49cc5553810609caaa8c4b52985553ea8186289f5f)) (q (ReplayFast.packedGroup 6 0x4c64569421184aa08428d3c275234d488e2c59222ab8b2b14857c68726c141be857802f0afd30fe3ad875d056d30e63c1906e986730e46198c3f2b871a549b055c1935e417c4d45193a326293aadfc58b244d11362c58521089a5652837c73b205641ba477c39711de4e3aadec1e9126a56ee6d781cf033d2dee11b812f16f5084613f8210ab7315dc54b52238a5a488aadbc79103d23e9a503c5770b0a281aadac73b11e5424e2cb90928a1f15dc52d444d8a1e113429055b383d20682835c39d0616452a290d02120d63c32226c521089a4084786858b1fa615baad8c57717ed56be391872516e956b60d08113033d1b1e27886c6ab5706ac2d545ad835616b2872c13522fe35b20d3c3990062007c8d590e504fa069c06c559b8e42566aad4c5851445569e27a9554ab4b0cbc86655a38e26159aad0c1e30b8d1a9627586a4aa2f0cbc1cb82072b3e545c766559f865e0e5c10390610715567602d8034876f034c14483b69b830cc46e043b7876e3d0aacdc7230e4a2dca8c1d18326950e161c2901eab331c6433e8fd4a47f0e9c85c51af826a34ba894c741247d206e40d88271d9d41be89491af20de5422acbd0711509450e392832322853d3638d832f040e4e3c1148237025a34dc7a65595a57e170aac9c0c5063d4efe9b581329c13055c70446b1879e1ac49df559187660fb2ac7cdc30b4d561e22d84ccab030cd48665577847608ac01a53e5a7ca39d2288c5230a22408a618c7190bbe30c20a9c153078e0dc2ab5c45b099d4e7e3a2939e87e70c241f94dbf9a1e35b40ba8dbe8a3b147428680d8aa9f40d42675545818a03540f955259daa4daaa7fc73f07a1509e2bb9426940716142bb8a0287a30f443bc54f18d064efaa3cced5186151de1878976a8d70e541d99212a8d350841bb5067866a0ecc18a90c724ae419aa2dc3c5078e0362a10c32d02be044c1a7541f880a4aa2a0dcd9702de3432053c4d10b4e029c6e153fd899a53fc2684bc18aee2f029e9c511257e48a29e7c5772a494f2e09a8d6c980f460c6035259866a0ecc92c8314a78f079c8835209a93600840ac9208a78b10942664a138766284a9cec74304b20ce438d86f523e10ce619c939ca44f1e0c91353c1a31e40fa9c5c3b30605142639f83c90a1254ca991c14f0339481e80a8e008deb08dc37a50fba1f627fa1efd26907be4cea802d38f065e3b24114823722c21c6c8fa8f4d240e179409693829e9b47d47a6452f8a5e481a1c4d00526520e245438a43246e28aa802d00507d64c8c45e8a87271624729d4d4670f22428419783951d923b340d5917d273307aca8452fd917639b445e889529f64bf485c538b865e2204764821322662a2a9c1c32f072a3b248a4c2371d9a4e3c803c1150265401648e867322922a121c4ca8d07d64ca499188c3150e24741ca83890d024c9c545438991861e9c9c18a8905060c4433a8395279a401434186b50d6e401c369900d09660bac590838928ed4e0e46187a7117a220434690c52ad61b4a9bed48d0da1247652c938326522a345368f5b118e20ec45d88271cda1c941d392691dd21dc485c8f6907b21a0c275937d03723d2496b891d183d4e0e5368a5926522a347ad88c710764cec17a916114554df69be931915b94df659d93cd149d4dee2b99252a6eb07a41f65341827614b49a0903ea6e7128c81f53418b464e342b4c56f0ad2113c85852e78f4a1a44973514b8f22452a99ec68726854cd62f294eca6530fac54853278d0e262a991c74d1eb61c945b5531985ea4cea986c6b50d6e036276ec03d0dc939ae735904a863b0c7476e489390fe224c92353018e764ada927c78320d23e72913d24f0ee914262849226a5f30c0418680d89d2b030c74a52d58eba1dda964c1c702c54afe06280d503d90f068a383c08d7b1cf435e528185ea43ca8dec70f0e26553a895c0ad099d0fae1f58a849b8300841a948f5863a1e1447a43eb87d602fc54148f587861dea336c3b911ea44ac3364991a50246f42d3466d877251e41979171131e370476490cf28364afc9c782a11322080c16b81df03ca04b48688035051212e43364fa3862e3e8a962ca8f0aee2a0293dc781216500160029586a3cb00148f25209800a482273bc0051ced49d600295769b8700146e1524f800a4cd24ffc00513fd48fe00295809dd700147754233800a08ca335c0050cd519b6002866ca42f00149a043e7800a0f9a8c6c00523190e260028388860f00141834ff3800a3fca5d3c005174d45660029158a3eb00148fa4d37800a34da903c005264547c600291f0976700145d94f2f800a3cba86ec00521b93cf60028f3ca20f00148834d1f800a347a8e7c00528d5471e0029468a38b00149c145e1800a17828dbc005247d3e8e0028fa2a35f00149fe51ab800a4b521e0c005078141be002906e9e5b0014796517d800a473a857c005215d0f0e00283c2a2df00149c54e5f800a397a806c005201945b60029374a213001499350fb800a4dca068c00501a143de0029318a1db001496250e5800a4b22846c00522d93e2e0028f8aa0ef00148725051800a43da81dc005221139ce00290508613001418440d9800a03626aec0051ce500d6002803487d72a141f58643000a41dc81d83eb22722a0c6ae918ca0770fac3c08a830a32170481d928f00e141de1f59071872e) (q (ReplayFast.packedGroup 6 0x15140bf42fb92f24382123c529048e18e432082fb13ba48cc50b42fb8baa48444d94279943e4b4c4ef42478c8a088431c8e69117a2074988845d14a22934122c1431cd223143ee88c30f4e224439285d5279210fc4c190f50d0a256ca7a860d05f2019c123824504f2074c402817d03021ecc01d91ba84434b043a588bd1102200c1108b5322ea2d643178b5316aa4b043a588c311222d6c00d863d16b908863a492c10e9622f440185a11102088431a862f07120bec409917517510bee8ba89ee84431d24960874b117a200c2d088c30f4e224444089eb17362eac8ba8ba905f60cfc11c863d175a08846e949eba5821d2c40188bb10de230c4488b3113e227ac294835b8baa201c21d860f06b63652598c8030e9227b62d088139b7e4c7494248038c7219143208a7714f6200c53a42fb93da450c59842218baa4f2487a868512b653d40fe956f01de0bec40982209b7f4a140b1929b038e36fa34bd3c3128905fe0a1817d02fe074c0ea8f80887f175434b843f0c154f262ea8699279125164a289c4a9ff1d2c46287dd117621bc0a1817d0ab205fc0ea83fb21c152b65c58b6897272dc47c28ae6970b1d2c463883b11861e9c73392ed1ab213ec34381d1170a4ec45c952a1846a2e2a5c6c2b7057e39949504731958228e49448a508df321bc4138a79138a2b1c54d81430876156439886f907420e9c29c8ad30d062e32a50ca6714b6006c5314b8d8f061dea5c5c5d521ea1a144ad82750c1a0bac15a824325412e265c68b891716006c5b84945928a05f2a4dc783284950de39e95be91df0cbc47741a78056069a18ec679063950863c19436a8231cf491353a98f1a55a22dbc4dd0b6d10563878414a62f03b498b43858e1a0e124b2c39912c94e7616d9570a6c31e2c82d534b8f0653fa820c4e7208104fe032813e8f8f01a43e341a580ce06923cfc0670f3d438603190e0a2a301a48a8481181c22042936c0e724d947c638d91f0a64b0cb4a4d52c7821a5282917c2c9245d473e04a91cea2fb42848be45b3837a16ca8edc46723b5409e1759504944303aca5646e18372409a2dbc1b90b6d0036168800c83b703ac0ed4009837a002220ac4150dc1280e5018a20a38f039ca08400785a6001a8acd0e322b10e3e1c791c6a3574b1c8d5401b8e5a006a48ec639076e04d43a485a11ada18d4317917f1ece247498cc751262722f44409174a5fb290452890af14a94ae63c69230a49b017480451bda53605841999088a3371c2c8de4f438d0202a48cd4c07873e1a0438d8fd529b62adc5518a5f0e4a3d0c60343b7a2c20eda8c0d3251d4d3d0e34080ab00ba0afc26a82eb2b19301ea03813294031d0438892b922d90e1638983850b5117e67ad932711850ede3178635076e4bf450043b7876e301cad78f43040e084c31c8ac10bf20e227a1cf432b6140162e78f4d929a3a027a1d5af0aee14fc1be8c00980f3d34500ca01065a1d0c12c837306ee073c1db871b1e86057c90381130b96422c1098ab7140e301c8c08ac08f3b173c1be853b0f3930e68a39004940328041db934b158218e41c4940f159d28061db8a010736451c61c8ab694030edc5008ab7072e4284815832f0e761e0c95d95c701b2146c50395af0e96231c41d874926e20e8453d83db0c7207442d085c894030edc31c8ab714020cbc92645f9883e17e2926c237076e18e455b873b0e363fdc9264a01872e0cbc39d871b06a6540492643b7876e280497ec20721420e5c7788229065a1d0c12c83390dea1c6c9ce8d371cee47825e4c5810aee2f22500ca01076d4ae622786289e870cb43a1825906ee1c6c0ac8ae9a6264284ae74a01865a1d0c12c837306ee073c8508397040e50844d1c32d0e8609641bb871b02b24c4c87b43b7a57218e41c495cd1ed6268c500839b228e2dec837803300620cbc10383b723c2084c0d78533275243f45584a01a1420e5c19788ef040e545c0188ecd01a653e40d749a3ab9a18e41c492b91402268c9c18f6b0e964c6453288c30f4e1a1c97e8b5925da2ba2502d3611cce28da4d1c3891402575a14dce6705ea13ec1ec83a11e8609d482b89a3053528067b5857b0b0e282c5008a0525fa3d6aae6c63907124ae485090050b02575c77688bd1102575498cceed118e20ec38f95cd25fa28dc98c8a78ab9b3bb4463883b2b9a2c4c98c8bb8abaf29ac392874b117a2204562917515a55756532917514c15746551839b228e2deca7c906eaa53149426752b9a5720cb412c873b07920dca9a0c23700ba0d5295cd3410e7618e438d90a1072e0cbc95c87832b8e54a447782070066008c2f38ecd0e2a49d409055298c724d0495c902b065e1cec1cb878325764284ae380d90e36540c1f5874922121684ae895290b91574e2d095b4a5734ae41f58ab1281e2ad28a9c8c71076230c3d39152a6834d047a6d0a11e994d0639d863926825744926d02b072e0cbc3c195c721421cec95d8f0d0e3644242e38e73099e49342968612aba30cbc38d8ff72a0208dca6d53418e924d0455155cf872e15faae6d0af14e9572e34390f2a81753e455153fb8e4a1d2c46187a7117a225473f85cf0d0e4ce49bed37d2815412634388a711a641243695361a6761b3c9b0473182864fec39855c9879a0f2c8285149a292081aae3c3cd26e101f603e84d91fe141be8b6906e84ab) (ReplayFast.packedGroup 6 0x49f213cc21520e2086455a42158e4a086410a874a848b549409941838c6a060a110ca7904331c94094822104f20edc122874b11861e9c10c84210d2e11248578acd130628f21d7c7251222245453b8a6d14fe51bca7a93c92b064acc1d784ff10ed08661228279076e088409487490cfe10842ab8449215e2b3458f821912b510861228279076e04a453d8a770df229c213cc2210252113429c82450c5e1c943a588bb1cda230c3d388bd103a1a5c13c90af159a10844c18a248d2f1a5c40185219e1a148427892bf2761200e5598aa30df34dcc7454697956e3c34290867d018a13c4ad34539889a1c943a588c3112222f440e8749044204a411a862f0732060c29c90af0aae2b343208b8a8aaf0e64317867f0e323f5432086f88a7353dc7718a50889b1c943a588bd103a290491a8ee288430c8c77193110a7a201c511427985363b8c988853d04f10a6e8c9926916a1091631e82218e4a1084122874b11861e9c1108539076e29d45608a3313062af2110c725048a1d2c463883b11861e9c45e889510122204210812922ea45cc1c4841904421fcc21f83b70aae113422490af053628f22abcab31462260c55b443fa5fa241ca1b8a4884431c94122874b117a10840948221076e204c4409175100a0e22110c7250e9622f440e82211481091621f82450a7110fe392843f281e1914acb443f8e4a1d2c45e888122ea1fcc94f4421887e108434b83b71006155cae28c328aaf200c34b83b70e9219244018697076e10840948ab1089b155c22648038d2e0edc210843f10062af4ae18ac4900726ac34bc4210a7339a445e881d22fe3b8c5254421887e39a446183990e4a503c40183b70842191434085391cd2230c340871b07323f5434b417f80961a1487a94f50c1607f40bf94b490071fcc7348725281e230c1cc8a430d021914528898b0d0a18e452647f39cd222ec39287d0887f29d41cc87250fe60edc4018813061e19ec322874b117a230c44093bd22ea10fa409ca7b27f629fa401c7f302521c9440183b70c8a201648b844d14e5200ea0783ea830719140c147f38e4a1d2c45d8a410fa30c8c3ce46f98b462a8c6d490b1207d1a5e55b8ab30d0207522abc0cb0a4114e622490af1f0e262a224cad72b862b2221fcb9f17490ca638695a3089245b2110d0ad145104a60948a6502522a6c1108129138a1d2432089ec844308841db812915360ca421f87490b42204c54d4329825227140948221076e566c3a588bd110222ec194852908ba29e4463883b10de230c3d381431b2a155c03484e70c8a2afc563893b146e1a5c5678ed303a654f47478e66887f27e450e8a19083e20c2194c12904420edc194959b0e9622ec54586f915690ca60948221076e566c3a58a79117639b41cf871b0c8a0ca45fd8c010ee230143408fd517e50ca60948221076e08c4acd874b14f2191445d8e6d065225140e88ab50657144c2e14329873e1c6c3a4859f158e2b3c34087711faa2b4a110c12914ca04a43a88215917a207410a421f883e151a10aca4f027f3d947714129844204a4195813f076e566c3a588c30f4e085410f863d0fe6566c3a588c31122528210fc215027e0edcacd874b1186224445e8895065604a433f863d29422d945b4895b259a0866175827528c5085609f83b72b361d2c4618891117a220419587490252168410a8a5922ea494c5c14215ab360e24a078b88830719ec1878b8c827f0cac09482210ea2230c3d383290c5e18f4acd87d1043e1fcc0c18b2b13ce04fc5da41838ea2230c448801b170a2baa09fc5290ea223143ee88bb10de230c44888bd10ce2cac4f3896917222bb409585d5087e14e421d82150432060c2a386991b2a106c09f47f396ca2b944c18b688fa318bc31e82350ea2230c448959b294252b45b243298e9204a4194891d0c910ca63a485a10c6a566c194443d9cca09ca1adc5290e4a0d6a195c43d065616d611c8206865710f41db832b0e9204a4324443d8656088473488c30f4e224439287490252168421e862f026a35b4a7b949913064a84a54443d8e9204a42d0872506510cae31e832b0e4a04a4acb940f0489108645d8e6d117a22541f58a912b4a2a22195c7250e9204a42d0863d065304d48728d6d281e0bee9488a42848b41c4558417d929a39fa094c221025205f41db959b0e96230c3d38645048a091e5318a271306299a122c64502fa0edcacd874b118604a41cf86810c82298c53381d514c1087e5ba8b7313062b9a0bec6450252088409a891d136a1d4446187a714ce298c51f89830d0a04ac52f8a271ae231e41cc86811faa1b02094c129137604a4110817d0c8a19041db8e6911861e9c10f8a99153a260c516421f873e1a0454e8a99152e0756342898a82ff087c3f9884882fb04a473488bd103a4c4452241298442091c1db81290c8a190473488c30f4e1c944e389c31382260c87a895b1cfe26c413a82eb04263f02094c6450442091c1db845d0c8204a449b8abd0a5239a445e87250b9e51b421088b30a8a0cac19494fe82531c940a182211cd222ec43785290aae36542738069076e230c44888bd112a4f241228807087a5704195832902fe30cc3b3812903a607543e8887b0b6904a60a18e69118a1f74392817d030204a417d417f8e4a050c73488bb10de14a42ab8d9509ce23143ee946d0842)))) (q (q (ReplayFast.packedGroup 6 0x292214dc3af047a10fc067817d067a1c943a688bb1cda163c14d88bd2142504434493510a750cf6067817d075e10fc11e835305371c943a688bd0806163c39885db0e7a50443c19153129d08f606783990bb208f4067817d075e10fc2ec833d07325664392874d117639b445e881d05364bbc52a894b06463b8c55785410a7a14b481f9211100e12c42e58acd23fa44a214dc0cf02ce05f41d7843f0bb20cf41cc95990e4a1d3445d8e6d0a921134317829a889b1c943a688c7107622ec4138e6d117a20747718127127e2b5c1d3933b1ed249a4847869d0d3614aa19ec7190e4a1d3445e8895103a1d2455b8a491546520ca448ee30a5a1e4c092873d207e0cf488584a30962459c01a844d156517668b0843f075e05f406784030b1e17642edc7250e9a22ec73685db0d132b049778ac48bb71c943a688bb0f3a4d4419192fc8bb31a041cc8fd52852504221fc63d087d14fe04c8095057910fe0be80cf06b6100c1a9c7250e9a22f444083531561100e524862715610ebe20185b5075d100e53a8725200a0eba1a9c94d226508f6871823d025e04b48ac842720dd08f611e868106a6100c38892d8880708f48718353174e1c448fe43af82fa033c201843f14e614fc2c785490e4a1d3446188bb11221e9c736864114f6245ca08862f075d14fe392874d117a20745148a75215a290221fc17d080610fc53983992b321524392874d118622ec44887a71cda190453d83af14fe177453890b923fa40fc1d084b1071d11362ee91fc887f05f4201872514ea0df4a07838926a215144cc843e880705f40678a7306b7163c929417d819e1d241ad817d080611348b088050b024b12226c17d0e4a15dc29f837d152d100e3a485d90e4a40145f7417d82fa16d41ad417d8bb605f41ad872508061d3445e86890a761c943a688c71076230c3d38ac114664174226453b872e51b429d86f88d1305f4838835a8bb745841ad444dab8a2b020bec35b0b6a1c940be8ab087bf417c9a19057059e1e6a1adc3df089a176c1ad85810aee2ce21adc62d06b5176e22687250e9a22f440e85411dc517663208bbe889b0f7c226862f06b71c943a688bb10de230c4488641148a290c1ad8a4c889b0f7c4018403019e059c22685db100a18bc392874d117a20747718f490bb208bc34448058cfa165c31684292a7e144ca25845b1e0612822edc7250e9a22f440e8ee31e920a2c31785d9824e011c392874d1176209c19183650be214f490888070bb2176c49b95488d131c943a688bb10de230c4488a9d151a0d6c564422f8e4a1d3445d882706460d94463883b11861e9c45e8809213e356497682f51cce03b43458689045e1e92401ca4907be1c943a688bd103a3b8c45d862f1566175429e92a4889b18f41efc3df089a200c2bb8b3e90071c949a8444d889a56e23f9c58117810f7e20180cf10060f7c52587250e9a22f444a88c302ce51b482f84190fe64bf45288783048e1a041cc907513161c0496f47f3912a1c943c685190cf22ff425193430d061bcc1758f6f03a24244a078a4287bf1fcc392874d117a20747718f49064620141ef8ac1215e14f45628a33100e1e0c8a9873b1e490f7e392874d118e20ec45d8e6d125a1e3428c867907bd201639287f30e9a22f440e8ee31e92011c45d882706460d9414581270a7a24c490885d90bb655221efc3df231a2b12401ca490fe62ac2123c7250e9a231c41d88c30f4e28944808d5925da0bd41238e668fa30c1c3794557817a032418f44038806190431787250e9a22ec43788c31122155a37cc5cf110222cc89983212615100e53a85cf08061c943a68e81117a29bc10987250a5222cc190839706991a5e22d84a088071c943a688bd14ea0df42a284028c4f1c943a687d11175100e2018a408aaf29b4537835b14ed033e06785571389033e06785571369033e06785730e4a155c313874d117639b44df89bd249e494c4e5923f138d189e2ab89b6889b1c943a688bd103a113477145578b0a033a290d0a1282111362a1837c84f3189c2b8424787b203b43458689045f0e947f3422193024fc4a0141838b46159a0bfc161238504fe2d481298e16407a067c13f14ca05fc317813f0252033c0c1417f827e04a4067817f076e060e0c1875111861e9c1234183827e295a0bfc751117a28fc5309289144d04a631e813f0ea2191445e888114c245d452c40cf827e033c0c183b7073208c4094867f14c6299c58f929d12b504a609f80cf03060edc13c8129067e0a2c2a48751117a230c44088910f4e50945318a6114ba1e0c39085d522e644cc81f817f094608bc5cb40cf8306033c13c41838ea2230c448813f044209e41cc8235030618bc33f87191faa4b4453186411716299a110c129073209e409f8751117a220444a8221030611343a08a6114ba26d43408f43207e04ec8c484a3271a415c58c82750b160adc15e83012332479442c444d8ea222f409f88950252298c52e903f0946459c5334279827e297a110c213046a44cc53042198d0e4ce490692b31e961b4210ac2c727c504fe094872504321d2c45e881d04f2088410a813f149e0edc226852115691136392874b118e20ec46187a7159e281456942158442086413c8215076e08c4226453987325662226c7250e9622ec7368acf180e2b4c3b88ac688930fec8ed44219daa) (ReplayFast.packedGroup 6 0xfb2226c5d9089909ee13d82068feb421c551427b84de09ea27fc09b096641ba25dc42f080e134213dc27b07361c6c4a7879d11fe09ec1cd84ff126a382c6e084bb0fea532c324493584f608e427f839b178e1922489cdf102e6361a424c9890a7913fe27f82068d3719d46bc44ff91fe18dc13d85e50d3618bc11b852109fe0e245474521885e00c448944ff89fe08c411b88ff0c6e16845e98eaf0736133ca748521271d13fe13d8963042623fc31b85a104f6179434d862f109213fc6c0893512d30e244fd48ff91fe081a3fac78b0c6e1fd247fc27b07361c6c47f894f8f1e42ca47fc23916f609ec1cd826d129e192447f81e503be451c837930d1319253e13d878b1e8d252e5e98a84928b38cc9108d0e928337ac2338dee91ff564447f4667a9be199a49eceaf0c36420249ac9c1139226d439290fc925f01749df491d99f237842338ddc84f709ec33c947f04f521ee06e80e51a7117467078e0d08c6340a21fcbc3180615d45ef441d887e2b3a13dc5d1126a09ec497887b15a109ee13d85d1083909ee1cd827b228e2dec83788e9123924d62e88ab4923b21ec48e427b87aa0cfc2e8823910f609ea48ec33f0ba20f5413d49178062008c099489ba0120d522e8c5d111360e6c43d82392132402402e867d2149242606180d303dd23fe1cd914b07da166cadd489b8736226c1aa812f0ba221ec8a3906f11d319f421390a491671c6c850832f24e9226e11c85d110f71d241db864890930e6c8de8833865a14ea409c4ef1889201e1cd832d0e860dcc1de832d0e8651a234dc39b0e361a6a402c03b007234ba2eccd8b0bb1200e07281dc8feb546c1f747a58e3604cc19981191daa1c523cec26d040d1e6e3c893988e631a1c7ab45219df6542405644438886148482a8d0c8df3390471c864d1c091a7634e8d0d08ca342234ec46924391a4e0fd94092885105e38884168ba31744349469ba9c24c943a1936a8a7b14f47144693a2c24e0a345c72925451a2631f83ea8cdb1a0442845d997b22f8a2e8c5d10cda1a242ec89350d1618bc1d0839b153e2b6456185290d0e1ca43b686f911a51a2e49786488d132b542ecc39b22961e449db8599106609acade45d195720e6c3c585d91dbe545474b81410e1a1b041a785d1185639146898a8508de11a471693451c6d176e34287f48bb31e2c1cd8ee7040e064c7824521a3ba117c683427b949e148413d453b869a0d3c02d8e988a43191c568427b94f2148413d8ad10ae60e6c3c5911f1dbe3bbca8a870d069e1744ade8bd10aea2fca13dcad10a7609ea2e8c191224d14f668784631c6509ee1cd8edf0e1a0d3c09795150f16059ca8790bd04da098c1378229015a384c1f78df11a1e352c13d91d51c0d14ee2cc8ab48a57107c2948f108a4329e420e8ad08a1f01746998031026513fe75d9254883b107455a44bba49a0d52226cbdd17c11076567841d017e2aa221fcabf15a6446c563441d8c6e1b04861841d237a2a6c53289c515a62b1c0a1868d1b3910761cd8e0b29c20cb439c9325022630ba201c7450b1e055c58c43df91361d321d7cbfd27a612ea12ac0870a26095219ec881112a45cc9789342847b1c7c100c6872add05f647480d8819f0fac59e401182fa29940be80cf047a0044100858f14ba40fc88e84a3282229ac317871f2276225473a8a62840305f452b8011047a033c0b3833d100a0804533890d0a1e296c4848a2714b21c8c17a8e2f21e63dbc3d284fd09fe1a2c123433d82fa004419e850f0ea2230c320862f1122528452c433d80221c6495c823c840318f4008c0cf02fa08f410080110b1e14845358a5d207e128c7ad88bd112a39d41db8a62802305f453085cf019e05f411e820100223dac7a640118b9e29741c2833d075e15cc0c9801106a10ebe3c188f324a6170438e851306fa107c1c4433d8f06453c7d38d250ae64c641c44201840205f45304201819e05f411e82010b1e2974929911d28220cf451f83539f0a289a19ec6810732299c2fc8a6a840308f40be80cf067a080445e88c7110220ec8b98419083e29642cb80870a261284322863908b6395c0e88a57144e3564398433d82fa0cf43918a5a867b05f411e86810516173c3a6837d1d0222f445d84190096225420f841d0f3a28fc4848a59064e54c41ef429b85ce1dda12ac4a10d0218e4ac34247836e3f9a11ec17d14bd08be10990a684031d343918b93259505f611e820102fa1c943a688c3118e1e9c41d822f048e28dc14d8255159d091e31e824685374174567424782fa2afc0be82470e4a1d3445e8881076e2b1c9e18206848f08040be8a4f157e085e7c28a36840345840be8a4f042e08bc11e893b0e4a1d34463883b1176209c73688bd103a1c641918399257256645678ad30ee20e9c934933b211e3b3c1ed86930d220be40da8201119508f60be8ab4845f05f453c421782fa29e455a8abf0e4a1d3445e8a4f06463bdc0938f49042e24ec49e88bb104e0d947368881008e084c1cc8f430a8a17cc4188aa90ba22b1c3cc87f7045e2b4c934919d1d9d08be3c183850e7640ac95d906901b105f6067817d075e10fc11e829b067a059c2c785b50e4a1d3445d8e6d117a20241a992ef080608bc84f8246880728f447f941086a7152452889412822113219ec29b0b6a08f4067843f075e059c55b8a31045e)) (q (ReplayFast.packedGroup 6 0x97c53946cb8d964ea2536c391041e1f968f08a1f0fc90e461c88a050fc9287e069828914092876a4686d294331a0cac54a1780ba01543a349dd8206277250ac38b07a628161c581cd072127ee33a946293f3035c12e49f382063ed4972831e93e3461c538497192e20bfa4f7c51909aa527caaa49ed952e10ec55e49eb80a602224efc49f0b8127769ca831e818f0e5c06349d9a2de13424e7c43b136f15f471949a380222ab24c7c5a7155925a675b896893132d7c4f98af713122eba4b4d4930b91226e06b92768a4f360429346dd8b9a182c86085f4882f1c4c20b42398472532a36dc0c3018a1b2229dc2dd063d0cae36e86da818f226c850832b11de00c4197825f018e14ea29ec08303ce067a063c25f06560cbc85088ef113614f4838938f22c21c6c06980d5018e545c339898d0bd6134ca9184090c2514eea38853a926b0a144d1489ba1420cac477803122c20cbc199825f09fe12c4a8b80d30a75196617a8d728a7b0cac1998aa329f23b848374333846e443a195c25f066614f41978207271e42f411b90070cb23b341c6938f03920cbc85e80c70656124c3a348079b8641fa3a3c5130ce6135229ec53d0c8e0cca29ec3330c8a097c3c9871b15723ecc00843338a7a0ccc03f826f11351966197938f200e42da29ec74704be0cbc103938f046e14f43c486590266045485b838d0392171232cc32f271e081c11b87470a7a04cc08a90bd07223b3438d875326d61964937453d865e4e3c2558207046e08e485e90a10e8e097c38d89350266245c69981151d9a42dc1c680d50392170c4038d8108a641644fa853d12d124d6197938f040e08dc11c8229217a42843a3871b0266168408a8ecd136e416432448ff8f121d5a403c71b1ea23a9c2b7857f1cba40d23a3d1610e8e0cbc8a447f581ae564a3d2c6430b451d1e1038237065e0d3c0998119022a1fd2293d36f0a4e27822e9c0d301820c7a29dc1af216d12ae9c68fdb0719097e255825f0f0a081c1148231126a263a255c25f0f0a3d1a20ec71b1f650e6e39e86b90ee90d5638889a322d9097e12f83552b6e060a1aad5d104bd0ca62f589a284bf060c322839b0ba61e6c3c8818304be42648aa94e106aa0d3c8a38213046e0ca48b68647015a1e9431c842529f2144c26784a3081a12ac4e3853b0ae60e8420e8c411552273c44c88d7184e2ddc3b6441d9ed6107229dc79b0f220fbc1f8830503c6036212fc1830e8e081c1a4839b0ba61e44992853b0056097c1de83bb1aba425c1cd8747264a00ac2e9879b0f22081c1a4853b04be0eec1de80d90232519c0c183a10c8e08e411487a5046224d447f82130ae6162c40389d9162a3104360839b264a00ac0c183bb077a35743c885c707ca310a4eccd8d083b2a9473f841c84bf0fbc12f83708f4b258c2e947478306174c2898747212e174a3a3c5d3040e08dc11c81830c72191c2c5874712c61e924e7d343186a193a194c58b0651174e2e9938e938f09bc25049bfa28a27fa4d1c4b3203920ce2c28a148f3b2ac473f8ab48ba7081c11b8133280e2a8a2b8c483099d14bea938aa2889f15ac2438570866743fc044804f06a9060e0c1826f040d09eea428d8e83070ccc2e9833304f61d141968183089e14bc1bb839b22961c6c12c932512c651e2297c39b229620ca227c27b06661d140c18791089e0f947b0444f8666060c13d844f0b1e456a227c745065a382c1cd853b04be0dda199c39b03063afc10381830f2209ec1cd91470f3a452c1fb81e3137e14bc1a787130e1a0ccc2b8827b218608e487b844f0c9114be0c1879d228e081c02d839b22961e441fb81e3137e09ec8618239045247d432487410a5e15c2409c32d13d5060e13d81830f16447c1cd871b1f6650949c1433189663fd20c1c183282a09ec0c1832d16da5384705833127723a6c4e343318662060c13d8745065a2db4a708e0b07361c6c1d682291fee204ca3c9325115e055c12f89a3012a026c05e80cb2a51268e3a28ff713fe47d494c94e90ad63a741fb481384f61d14196839b075a1c6c5b68ff729c219cc3b2867329d2449485884ff13bd0cc60c18e0b04f60e6c4d18259005622bc99241839b46204c0c1833121321922198c331047219220c1d147030609ec1cd844f139e0d541a7833321ed273e13d8183102614be38d88e900b60d2411486150a5d23a631182729027060c1cd8813228e23a41aa834f1e320ccc4e784cf081a43da474c183228e27b48588305061640944748239046e3eb42679561115923a6858839b1d9223a44e7954e830727bc13d839b277227641a787130e1a27740c149efa28e27b44f78e6f0c9127be13d870d0e26060c5bd839b281641ba474c39b11d219224f6cc3904f527ae29d8c2e8bb3365c70f835d1bdd0cc68a3827b07363b2413987130e1a0cc432495190bb22fd41f6812f20de42942028e9d1e2e15b22ecd5190bb209724efc32d0e36168c90449dd93b20d3c389870d1ec5276678b8e9d0add273e9a0937e938f1d1461749bf9e2e479c0ae455f8c2a157a4dbc5e50a5f397429780349363273c2c189d8931736ac6d28cea9313050c6984981a33a09341628e1692f30c541d98945a7220dc230ec61d04e51a7634e8944929f3abc88090809283250467e480784b2201a49ac2890186034c06b917c91ff3c647ac45d99212) (q (ReplayFast.packedGroup 6 0x516c88481e7081e06241b788c11cad103e287853c869f0d2c0d7832f21420e5c7789415205a0a6c76681150afe08dc1d6959f0186095c05683710312271c324434b872e06bc8168ef1282a0cbc14d90a11d9a045448b857e853706bc11c8005072e505481682371de24284339829b11de13fc2f5834a853704cc803811904bf421c5564239872e40b411b9415065e1cfc1e4929517ce14220d7c3970e36031c8059161018e097c39e832f072e428438d81af11de0d3c81e92fb231e40fc53641af800a105c12f80c7072e1c6c298873d065e0e5c850871b04720a6c11490f7278206ba14dc32f072e1c6ca6d8dc1122e103c14d425f818e0e5c002871b04be1a047ea8ab884bf001455c8571065e0e5c850825f11de0d3c01994f90fc9097e063878304be00142b8832f072e42849c784ab122e008414d8a1f23c2493c0d690070b4243dc02e80550a26133c9d884a3095a074481b81ed01fe1b14144877b13120e8456583db106a2254568916715a915c6002871b072e031c298caeb1571105e1cb80c72b32105a297c6790f021a9c80b851d0fa114862688e610b8d143e2cb8648887b00145564421885a180a20bc0051571103e29685ef24f90ebe7da877a873f46c4362435b817a02221aac43b0db90d368508dc286371ce440943078b2e489a14dc0210fc906be50f8ecd035e08e6298842084630974a8c829a825f1e0493f9228800b097c38d8005282a08c41cf80c7002219d4898812f0d6618d41a691551e863f544c6916d01560174aa584af0c724d7a097c00504be5054008867522620e7c118874904720c6c1a6915506b604bc83784ff06aa0c1c1518649084a15c420b430786b60c6c11c87492abe0c1a1adc005073e455438d825f282a004433a80c71faa14ba18dc005282a26ac063430784be0014a0a8011046210f44fd4239800a097ca0a80110cea44c411c8427085a45b485e40058b6a0012096c03d29a100160028635025905f6258958e825b001448d840f025a05f489c85190cf20cb412f871b06b61914290850f122e00845b983ae82fb04b40028679081e246c0be86450f4a0c1c3a2832d0e361aa4845831b0a4208dc8c78f3729cd1aa648b80210a1e2dcc5b48fc924f114863a2832d0e360c6c8c793fc86371c6c845947921ed0c1e00e8a7882fb1c6c48d832d081e04b4457825316e62a8a096c0050e9204b49bd8645177d04b60028749025a14842d09253081e148454286a9117a220455a9175156104b60028679081e246c37a812d0c8a05f418389ef06361b2a183c0ad01ea1b2a0bed1390a321cfc358934b205e05f2096c5211236103c002812d1b1a25343ce412d8e92166c37a832d0e7e04b435488bd110224b455a8aa3156244cca7c902f042600d4845825316b60ddc1b981cf060d1aa63a58efd0e462fc2290c6450009103e103840f123624d43a4800520e21aa4103891b0b3e41c49c78397214208dc196864504c609bc4a283c7078a147448b852108ae252a49ac263126925164a2838c926b08dc114832d0e361d144df83770bd6056485090f68d53246c10382370452001433790a1072e23bc83884ff0bd6263449a86a904c6054c28e80d9014e2a8a503ca07214200c44774a79805a026c05e93a328fa5552503c6f5065a1c6c45790a104a623dc4ff465994f2523a25cc03509723fca207c00512360ede39f878106a31a9c3ba4245aaa60362002c00512360cb438d82450e8609641db85e5202a0d44574920686a30edc12c87430e36179480a832d06e60e842b987491dfe0d44850820721ee18e42078bbf17922d7c314871f0d061ad49e38b571ead0d462f282590e861acc9308639081e114c8158bbe848b001448d825f0e36281c1a88b390cb21d14103938f046e0912470cf451d1a23825b9d4f90bde3af232cc94d0cb12ce6503891b065a0e5c10382290dea4e3c3f290a11671271e28984252ad6271a5afc5770b022f12582c5130c910d46503891b072e4c6a096c32d025a2d7c1a84a07800a15cc48d832d04be1c6c8508207271e084c114823716e62dd432c89bf23ea4e7c47b46598e924f3ca139357160a281c32c8a0296eb246c8508397040e08dc5b988ef0bd619cc27f834b931a548c36d84f106952dce39f83c904c63e925b4c119273d2d7e0a7833904c206725adc3771a7e09ca002c25f16b6001448d832d072e081c9c793250452046408a838d23c20e848438a71145e2aac5578b5d8e3e4b6a5adc91b000a0e5ca999295035a4c925acc7230e422a625aad4f51e023a2a5a8c5cd0c19001648d832d0e361bd48508397040e4e3c4778229025a14245a88743251a096418183b71a6e103c73b8005074218a434187ad155d2d4612f891b0dea4e3c0968509040e08a410990a111de0e5c196871b16a2487c3f282750bd627fc6c6874b117a20245388a2f052e2aaa5a8c91b0dea428410382291673370c83e88ee8a13081c1cb90a1065a1c6c2844b31883213ec7684b1f8d1a4bb258cc58f28212c563688af789f60cf253cc70f27411a5e34b84cc9237097c53c80108253197483f891b025129e638d80c7072e29e4575c6731fa929e61cb80c70e3649ec53c4a7b8bd61cec359840f04c6498253cc32f072e29e41d0838d271e0454103838b050e08dc8508363154529e653c8ab714be1c9496d8a3094f3) (ReplayFast.packedGroup 6 0x48c48e48707142907ae1418a14835344e428c878d0ce612d44df8ed109a2016405482ad054e1bcca858ff303522eca0bec17d014e00440f58aa30d4e4004384895d181d07ae0be8abb02fa27bc518417d814e00444a585190f1a19cc25a85211da1029e00280a702fa0ee43c2905a82fb085c0be81eb0611029e10b80a715750c26524821786260c2418980bf0bd2085a189c21702fa029c3138a6a861339ec95b4217814e085a14cc6830679085e52a80bf148d07ae1a98323260a28c20bec17d03d6085c55a8a650e4a0a646be4217873a085c3c28200842f0e7434080a7155e3b84853821306161a6c15b80ab081d07ae0f58a4e84030ee43e841eb9492029c0f5417d814e05f410082171f0a28f47c289911611085e5248201814e08047c28a3d145e04a451b4201814e293c0f5ca550252291a0bec17d1492085c05384ff1f0a28f20bec20102fa299451b8725251222f49bd874a82fb44e4053817d03d62aba100d139014e293c0be8a5483d70e5460b8705227214643c783091166519c4ae81eb07e505f628c8d2502fa078c1f288f4814f00147ad80a704020e744618681264e22f4440913304260c4c18e8ab686270e74340913706263f1450493bd04fa02a4341882d0a1a1bac806870727c247941c6431d814e08041ce8f5b11861a0499388bd103a0c748358988863b0e7434083130a321e72053c005014e2ad40538a4f04023d6c45e881d14ca3b8c14cd06b1ec908061ea80a7053200147ad88c30f4e22f444a8881040228dc51c85cf22661a1c9be92f484033d6c45e88810e3e48dc5278a510b9e08048994299800a0c741ea8298863b19e428c831d0d064a1a18ec5190cf2029c7ad88bd067a085c52743098a3222cc89c8679063a342caaa84ad0611258e055842b22d5253625a895d12c90c4614190632ada0c4480640a7800a2534053896314923e147a48213138e2c224b1c0a712c625347ad88c30f4e0f544fd828b073a2dfc52490a7042627fc559828322c527fe7ad88bb1cda230c3d388910b9a4aac8fb868d249223c495681c300d2258410a49fb944e27be91b8a48814f029c4a68a5f14923d2410989c7861625da053c94d1dc212d44b186731eb6230c3d389c70bca530ca768683156e1b44ad5828709f6029c98649c792c619cc3b395890699258e002878f129a258c1ce8aa3137f3ecc382907e92c725345248f85146225364a68791073a39f483f89630616297452394951e9126265288a6729ee3b8a4a6c9630ce653f4382907f129717a452346b785064f3435b8a1483d7078c0f549458f064d2c39f81af0ee924f639f86b304b218e413c43518f1a1cfc1a84935a0c63bcc4bb491b8bca471248bcf4906464d54847933b074e3ba476786910382307ca1a48ef8b9a48ea460c6b31e1917a67c28a2e862f0c5c182914701b108462f48210905f0d7441745b58bd216d2459c7912b410c763c7831c882b13d420a48af8e2639da449c1c12081029e05e80a68d4b0b5435241a5808e069219dc0ed2961084619d821086c73b841b1482f85a2348a409c0f5239d1f962dd8cc68fa30a0c7ff479d905a1a0c9de46f599e2118c6e746dd85924d22365c7910b1e44b219cc7090672178235dd16f2b1d1ae60718e528d53006c566466f84a6547a2f7c18d0b8d17ae3a289448bcf04e40d044f9a68a13e22edc335072a0ecc8638209128916d619b953686f751241bd457f858e471a29ec53d04e515c60ab858f1d4d14f61f6818b06e114c613a90f48a13123c24985c089ff0ee441741eb83d62eca255c1e90b2e021c89794211b5d10f60aa819e883b12d4a774417a9da103e140880687233db4808436f834206740e38164869b12d480095230db613c4aaa43338b0216144fe432fa612083218dd465035d0a6e88483cf203d09e62f28e6a847306bc3344237912644ca114c75b0c0506be35d86b901b105f633786a71a15031e316893c804335742e44005800a05f48508397065e008412c88691de240b40898229046e47c41a68637155900860be8637087a031c0d780210276031c0d780210e360cbc296927d02fa1cec9c691810e7609e478641af82fa1cec197839721421c6c8b088ef0666081c9c780330bce29ec45987e4804300140638021157205f431c95d280430014609832f072e4e3c010817d0e36031c39d89171d521c542f2949b0fc905f60d7836f0e72081c11b8229065e42f49c78397214208e43f2817d053508e60d7836f04721ce43218207046e0cbc85e938f072e428438d8673063623bc27f85eb131a2304a9186db09e244aa18dc1af06de081c1cb831a86df06bc9c78207065e42f41cb90a10e36031c76d873306de3b3483081150afe406ca388390875b2acc3428ab486df06bc063877f072e10721a7cabf0bb62b0214dc1af0c7e1c6c11482371b8617bc8b6871484bf10bc9d141afa1420e5c0d7902d046e08a438d832f053627fc77883ad04be17bc48b826325ed097e0d790a1072e40b411b822905363bc48fa8005140e401c12f434ba212134214dc1af282a0e5c816823704523bc419790a105361f947668dc3022a41f42bf429b835e0e5c816823704524284403829b20e20014609429b800a2ae41a58397035e40b41148ef1282a0cbc14d87e521423b3408a857f096208dc6e18a1f075a1c6ca33834f078a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41d24c5c43b1c650c6e364831b0d891cc685c88d70f4e48149878a1d0e6112e60d684b892371e4448bc3951fa1242e8bf80a728551ade36082e71cca199a331c72f0e4e2e6232dc90b1b4117aea66885a8b67001452745a587fa4cdc97480a0896f1174506934508ae4ffc0188161131512be39092e121dd111632584a6848b3e8c1224311a006111471686091bd10a1608585b2830304d49c292451ad9054e1d9831117ea054c8b8938b28d6431c142944f095e060433244af8fba1b6c198c6732aa90c4618a83b304ce0dc492b815322e24e2ca35841d03031c3c38485a724b1054e0c0826703020cd46ff83150766054a0c0c315066a37fc00290c7050a0ecc0c041e59baa38541498d4c83030fb41888371213606040f284af23c90c461988759218e198c19a8285062a495c75e85a5096e245c0f291e482a70c441b8815324ae12dc7d1433187660e541f8831507de0cd46ff81c51f4612dc863865b244a4962188c3b3072a0cd42f592b08243177c8fe871907322534141906529de0cc48d590ed28be420c1888d350d6e048448d486987424d820f5c86903d52dfe19a8695217243341d088971f4a223ca2c4929a51224a25bdd28b07924b5248ec91d19ee11c42328cf495cb2c8c10d8ae486b700741ad4b778e9a3d6c3908bda96eb182427491a896e701a404984e11e752da6162899e9027204c9b34b5b839e009a5abcc13014e302a5a2c203000a090220ec673083a0d32194c67d241d07ae1cc8719129a177caab828323fa0ca48d590ed05d2420c69a81eb02424d8a14cc5190f1a19e414c86f296731e447e8494b8da2252c32746ff8a521bfa598d20b11112c5645b932f19d92c265e4939a95ef0384aac48b789b222da575c45f2a192ba63e988410aa6139ca4e843294f74c241024a79839249ca485cd9f121528a622c93ff2b29288e9b49254941b116422b80c5296d282e06c8fb10392472a47fc73911fd27fe6a38ce108c635124c3c4eb09d238d24bccd6919c6118c6b3474b858a1d2a462c9fd144610ec50548ada2021dd237ac6f51b991f7627886c88f5b25e40c0c135030219040c0863f0b4227d46b681810cfa1c64a7e82590c7a098c133825704a61eb48b891c1015628544568dc31c8a41fc36047ada9524de41448aa322e227fa3a5d409133d06064bc81810766099c3c893ea830304d48b88a29130e18e41388a290c8e167c2bc8d6d130e01cc53c81810c8e15e41d08647285649143d6864514290606663871307da0dc4a7281d1027a4e440e385a9004a304c38e874b141a23143ee818094f309a44c3c97904ce261a389c70b0e25261e1d98a290c8e29e42bc859f1c42384c6cc81bf026a3664687835719ce35b44c381091e2929e61f68647272244340e3815f023e16a42bc859f1ada22b6506812b168918a6456862894db00bc00f824094cb37ac2738df294af0b143e64a2993124e2ca358648943f12dc2d34a15a9ee49143469498859753dc493949883ff019c0ff82cb1b050e7e1cf91968d371c64213842d0bf643ea308d1c101561c643a28c0d0bc20cd475e9258882f177c8fe84168af71c8c2bd874b117621bc46188910876496c34685590d361842504c45b27fe4d142664a0785364ec24ffc67d0bbe0d321fac5d51f3509dea8392cd04ee0fd47854277a59a09dc1d8405780ae464249ec93d0d661d6c85549fb8d0627be2ef90008d2f3c0c34b49c7883245aa4dfc3eb1749041605481048d370e8434d43698aba0da24c8c21b2235176e92187450bb5262619a83b3072a3f2a2f6c75b0ec60fda19bc3370bd9259633980c5095e142caaa435584360d524a5c4fb09463ef2389c70f0e26481a47ac52911ea47a248bd3910b5123d647a888684731a048b584b51da202a415395610471243e02b8f4091eb21ac2a344d39d5e344426948b38db614ea434c3350792418a416d45b034d17b611385ec902704cc84547d184b221a23ced257033e43440ce46eb866e48b2353c71f17610aee04c809505751a6e121931e8c4f055c7a88efe85374d2c39f829a885702ac21595748bd31a1c58a425f803a00b412f452fa742519c06c45218132551a27fc02f066e094c70044b389664f12207c053085d0fce9a3908c8773037c7fd4353896600d219ecd4b21be343a184c4870c51085e34390b90e622bdc469417d81de039c68640a7800a029c008817d042e0c2419e87250e9a3e147a488bd1186084c44087a7035e28e44a58673096a0d4caa5841923d228d21a9ced109f62864368433d86121c94053817d0e9a230c3d38217002229045238a510ce612d44a6954b144a29347338b31106106be33983990506307405580a90652025487691ab140a57240d78313895e19a2184c21714ba029c008812914bd085e053801102fa0c2418980a700223d241098217063b0e641418977183a0ca404a80ab21da46ac44d8812842f3e14392874d118e20ec45d88271cda085c51443138e4a1d34463883b117639b45208a5514a24cec934877105ea1a0c52693cd14490c2651f80a71f0a004452b8a2714d6243c1418f5b214e0ca4463821310760c2210bca3d11fa28e43b8891682fb029c008817d042e1e041cc82830fa240641e683cb095e14ba184cc1d126a02ac8764217842e2a8c0538011129a05f210bc0a7002205f43c683990506) (ReplayFast.packedGroup 6 0x37cc5748d8706c706240134311a0064f6c1b18de8841f03f467e806301ee34f401c808d020236d40818de5018202f4652816702f654740ba80b71be2357c01381130a9215846f58a651be606e4188836b0f5e1ecc4208a2115ee400c2208de71bc637a41fc8369041e017401a431181fa33f40808db502f637c4a8e80c102ce05d46af80270ac2044c7ca915e82b337cc2868df102b2040c6f282c90d0603f467e806301ee34f401c808d020236d406d80c109d606e48bb8f390f661264188915f1eea03f408080c50182059ca8e85611ff90c4667e8db527ce059ca8e81751abe009c2a48561062237aa286c1591bd2040c6f282c901fa33f403180f71a7a00e404681011b6a036c23794b90f5e37cc27581b910f90f4604f828f070e378a15cc7fd1b8905660818de5059203f467e806301ee34f401c808d020236d406d82b91bd613a40ac8df108d252e43d7820510f9056615c8deb09d2040c6f282c901fa33f403180f71a7a00e404681011b6a036c060815907a245dc3d98f752ab6059ca8e83dd804e357a1e8c101040a36d20acc1011b6a0564102c1b91be5056615c8deb09d2040c6f282c901fa33f403180f71a7a00e404681011b6a036c06080bd194a45dc7b987b30f7a3dd4aad81672a3a02dc3fe8d5f0aba158c0ac8dc5040a43741a49366875b0d7c6af42b98206379416480fd19fa03dc69e8039011a04046da80db27d20ae42b08df32a3a13ac0dc8f7486c712f46f642b981fa33f40808db51be205ec0818de50592018c07b8d3d011a036c6f984eb03723f9a12dccfd1bde250423690291bd102de6da8cfd2a3a05d415c8d5e80df01bc12d8ab680df02dc341806f15762a8c34686871566554455a40b7816e0d8c55880a715720eb4539806f1576269c5188ec30cf22adc1ca878b000a18dc524899115650eb60378abb016e297c93483ad14620e640378abb016e297c93483ad14621cac1b18ab107a22ad41d3920504ea00145248bcf2372084c1758fbe87a302dc1b18ab1014e2ae40378abb1546297c339894d14623b0c5399269075b234c40e8363156202dc52f90ad17150d8e38c867d075a0d8c55c878b22f10d8e33e806f157602dc52f8aa306c62ad41e8800514923d247ad8213117a180c44a870f0bba4f9455943d195460f4438c867d075a480c55b8363156a0e541d08427085a46ac13a90f50edd0d8e94994eb0bbe53b4143842d06c50f4649580b714be01bc55d872b15460f4485c876d14322ad21e8c06f23f22aea1d6c06f157602dc52f8aa314e60e9c31f8ab9002227bc341882a84730bd41ee406f84b62adc05b8a5f154601bc11c8ab10e3219f4a4187650f0a1dfc5398ab90e4a004420b89ef14621a0c9404239800a292405b80a715721c5c037877f0eca1a04518821b1f662ad489e8a5e80df0eb405b8ab1014e2ae4399875d0ec600145248aa30c8e18dc12f8239152a44d40374239956602dc52f823910420e648568a3084731734542825b156e2a8c44288910bea17cc00d821b08322ad411c8a30875b1d7412d8ab7016e297c50e8a310c5e18fc5598ab90e5e1d3446187a717222e3212dc3d1016e029c8b240b797120eb485a8ab904b628c42868abb016e2ac47c28b8a8a1b2e241d690b51572096c5188005149248dc1e8c63d1561096e55183d11576253412d43d18a622ac45c483ad216a2ae449689ab0f021cfc3588a49214e084c7a183d11a3d096e2988ab1156a173c5c483ad216a2ae433c91cd0426096c31580ab24d5096e2988ab115462e241d690b515721c7c1be84191eb6230c44888bd112a173c12d8ab32a0e1a549f28243234e194212dc5cf0cf2096c2da827520ae19442518683099a169c28a850d0e0a14b48cd462b95460eb44968b89216a2ae47ad88bd112a370c9f28ab30c6a0eb2298caa3075a24b420b8ab50a6218ac559453197120eb485a8ab9016e2aec7ad88bd112a175434a882b0ca20e8486443ad956e0eb455c8b7f1566256c55d868d255a20c45588531288d20c64fd8a310d022dfc5598ab7075a2ae4390874d11861e9c4ad8abb255613ec5c48aa31062075420c8ed1156927ee1d68ab916fe2acc390874d117639b455b895b157647dc92f81c30d1a230c3d38891117a22541ab92ed14e609dc0a98ab492b70eb455c8b7f15661c843a688c30f4e22f455b80051492256c518928915622e448b88a7292b70eb455c8b7f15661c843a688c3156e2e24551868112b62ac40ea894d1569256e1d68ab916fe2acc3908ab715461c645ce8a730a62256c4fd90f296ff00145248b89156e0eb455c862f15623e14518868116fe2ad42fc941915752dfe4a68aa28a63520c1d68ab9156e2e2455182eb05ea28c420b862f046a3efc55a853115650eb631f8ab1156e00145248637075a262453943ad95661ce438b8b8916fe1dfc3b28fb30d020eb44948a3096ff2aec346892914621a0439385cd17122a8c4a68ab5264e235c5bf4b8997122e2e0028a4897132e2c5c6833517122acc5c98ab90c7e1ce43218ab1156e086c86282f511c243e455d4b93971a2e2455987210e9a3e144618ab10f4e24ac5c8caa313064bb44fdc9fb15692e361ca8a7297132e245c5c39914612e26002863714922ae47c2862f1561048e95f903723ca3ec40914b858aee160454045558aea155250ec67f0e32)) (q (ReplayFast.packedGroup 6 0x37bc26e802719fa03ec6f282c31bc6081442e88530f7a02946f683ff266d029606d80c30cc21ff46e2906105160292013c0fd1bde137404f80db10da00e403981d1013e03f46f780c1017a329479c87b327ce52e40b3951d02ea02dc6f88d5f0226009c2a487450aba52d44be8de907f201747758812801737d40058de501f633f407f8db500d2027c07e8def018203c40ac88b510be216c3d9812d10e64f9c34f85b702ce54740ba854907b905660058de501fe36d407d8cfd01fa37bc26e809f01b61a3c436812d813e030479c87b329561f649f385491b0e059c0ba83dc81e336d404680fd1bde137404f80db00bf1b847c8400b811a01a407e8def09ba027c06d82c90d9e3e3419d885d10b636d43de94cd1e6a03e46f38dad19fa00e41e84003800237ac0348df3013e03f46f780f501e637946da80031bda024c0058df505921b3c19d400b81e233f407e8def1be6027c02f800b1bd1017e26e94bc801737b41ff809301e636d40dc80f51bca03c467e806901fa37bc26e809f01b60314061800b1bc60b0caac87a306763ce430286cd08821b6c362854b1fea37c424983ea801701646f680f31b6a03d46f280f119fa03f46f7800b004a0a943008b44804b33f40968dc480170ffc04981b900d203f46f784dd013e036c06280c1018632943d787b50f722104a648a210fda21947c184411bce141c30285490aa61b3417886db0d8a361c0ee87730cbe059c012400380061ee4432809f01fa37bc26e8158800703c467e80fd000637ba000c0fd1bde37cc26e800100be37b40058d3d01e233f4102885f0f66000e2618002801737cc07e8def09ba002c3e288650409002e6f9800100be37b420680bd001633f407d80f91bca36d416482c31bea378c3308ecb0ffa0d7c6e28d5f280e080cace405f81fa37bc26e809f0182081442f885d0f66214c3de805f1bca03d407f80fb1a7a36d467e835f00724f9c6af94b902ce54746f88561004d017e04f80fd1bde329416482c31bea378c1078d3d0ffa37141018ced1bd2017c9ef8cfd01f2096c1d68db484b7031405e840508fe00d422a8eb90c4a4daa107c0f119fa37d407e8def1a56000ea6b8de8800303f46f78df309ba000469e80f101e6081467e80631b6a03f46f784dd013e036c42d80031e6a059c0bd951d1b5a37c42b09390840b027c07e8def02b3036c280400380c6217c42d87b30dc2000c03b400181fa37bc6f984dd013e036c04680011b0e01940e08e8e800303f46f78df309ba027c0008db501f225ec67e408599fa002e01c80fd1bde137404f8fe28003023407e8def1be6137404f80c302b21524102883d0dc2018c000800b19fa03ec6f280851bda1ae4253828b05260a3c3258dc520c2378a042c06319fa02147574205813e03f46f780db1f2105666f981b9011a03f46f784dd013e036c74781d1013e03f40318cfd010a25cc4ba85610b85027e07e8def018a329422e809f1be211c4235846519fa37a46f580fb01e203e42028d2b1bca34f46da84531bea1b3c1648df3040a06e446481590aca01946c3420581fa37bc04f8df108d637a42388cfd00a611946f58405017a43b20acc0fd1bde137404680db0f41027e04f845d01fa37bc06282051a56535430d8de90a92158412d90b11b0e37cc07d80f101f237b40fb80651bca34f46da81590f7620f443986e1001e16dc161864b0ece3ea46f14205813e036c06280bd194a37d46f982051bd240a4202904f2a8618142af861f0a9215846c380650382083c15c8de501fe36d4a8e82ed1abe01749b58a0129450bb678d93b4857302f415c8d3d00b243b215cc0fd1bde37d43678df30382019426f80db011a1a946f383831022378a107c0fd1bde137c06d80fb01e2379469e82c9011a3cfc0ac420581fa37bc26f80db08da33f407d80f11bca34f4367933302b1027e22e80fd1bde25046f580fb01e203e4034845f1bca34f46da8de9011a05643dd809f1bea0b243708df2813f027c6f941d7831e361a04fc0fb1bca03c469e80fd1bde03e46da81590f8a219426d80db03721414366809e82b31ff41378dc4813f03f46f784db00d2075c6f6805301e234f404680f91b6a03ec6f280db04de3714021829302b21eec04f415981b63294510887d1bce0b0c6f18797070618640ac41d780a603c469e808d01f236d407d8de501fa37bc26d806901b603140618ca507fe09bc6e280430ffa0a4c3dd80a3107a288416184a71bce378c325917b0d8a0e0c3b981598c5e3fda07ec0f701fa34f467e820f202205646fa80fd020236d407b8d3d0206379406d80c501861ebc3d887b3107a1ef40eb845d040a51046af8df305721b7c30d82df21621b141fc8ded0c96138c25342b999fa018c01c915f14ca017457b8de3057218045a2828b013d075e3d887bd041e05646fa80fd19fa03dc69e81031bca075c86f87fd05160a3c6e28d1b1bc5075e6f681d71bd6120c6f681d705da37aa0ebc1d71be21ebc420836ba7b60c462a58df285db37b40ac8df501fa33f407b8d3d1a561b7c30d8de90db6478c2f883ea83af0bb46f681d71be50bb607b8d3d020236d40ac8df52882357c18884812965075e0808db5040a036c07e8cfd041e1ed43f687af00c653240eb81031bca083c07e8cfd01ee34f41768390862337ac10780c114ca1ebc42083110a92) (ReplayFast.packedGroup 6 0x1ebc3da87b310822ba43f690031b0e200c2a4811303124a6c0af8b5b11da4d2c6f38f3b075227f2159c06f0b2e03c2157c009297e4eca155c19501e10aa63178fac8007130c0018500854b37bc67e8471128215846f8425b9bea0b246f2420fa7ce0374751420582260014a5241f799fa002403d401590821f4c2208015028d01f6261807d1bd9061e82693f482f333f40048f8e82230d246cd410f8646206c771402599fa00242638d3d097a37b401284e107fe03740fb8179088e40440da87af27ee1f4c41e88a30296129c08781110e5e175434c8f9882f333f406e8039001239620b5c1131b0e06ec08c8117080a002465288c91d62135c22b8df30a9235fc9fa412d8a9a37ca05bd57f099d025e0c38e8680a311a4012d45127cd002604b8db5004a014467e89131be205e46af80090002059c0e380b681fb4d346f640b7825a07b2004c0091bde144c04b8db500a233f40128913038e03f2012c0251a7a014467e80091bde025c6da8167000216ec0f781c71be6361c0b5845d090212346f58a651bd2154c05b416b812e36d40008167001237bc2dd81ef03e2014467e81c71b0e05ac6af812d830604d2066c0050f5a058a028c0091bde025c6da81670002014405ac49b0b7607bc3d2956080a300246f7849d00a237c40048def012e36d40b38001292602246af801f000a05b417d8d870b0e071c0af90c3285501460048def02ce01446af849d292502be1718de280a3025c6da8df102da3a846c34025801237bc04b8db502ce00040128cfd00a207bc2dd8df1122605e46af8513041d01460128cfd00c600246f784c71bd2025c6da8167036207140e481c71b5a37cc6f38d87011e05ac6af82ab1bca130407382c71bda0ff427187c9266d00960048def012e36d40b39199093600142898df1026a3a846af816d1b0d00260288deb09b6002427d80971b6a059c0008ca5040a03340f68215025a33f44a080af04b6059c00080971b6a081406681ed025a02bc05a879107aa3294004821500a237ac145885105660abc6f28f790049033600480971b6a059c0e481c706e20a948cc86470c82001448580cc854b025c6da81c71b0e00240b38cfd122605ac2de8d5f1df6509409a412d840a01446f584db001213ec04b8db502ce000465281e3042a33f44a080e9025a096e77d91911abe007c02c816b0a0237a46c3885f07f6057c79c8549088104b6652800102ce025c6da8009040a078c10a8cfd01d21e441ea80511bd6136c03482b310a2371415482af025908563368f02840b01446f580690012025c6da8167000207bc0f881b1038a07241ea8dad1be6379c04782051e06404c14582151bc908160288deb012e36d4000816703de071c6c38df30aa607146d6808f0392379c0d88ebb03e2242426d8069001213ec6528cfd128203a40b58d5f1df60fa45ce8c471bca48bc1638df51e761b2479c94d8825b37947848de2814b127c8cc40518012059c028848b2331014600484fb012e36d40b38001194a33f402880a51abe015477d8681040a083c489812d081a42c475784f30e820e644288765038a16f488a81f10bca060c9f9420f80aa26840c18ec6840b002404b8db5014a357c02a8e9b19fa121c489412d9f7a3bea052ccfd00a237a40b581791b0e37c42b084871d5e2c546f640518012025c6da8167000232940288d5f02d605e46c38df1038e1584042847b02c61c4c758934480a310140b38efb0996214406a81c7122611ec82780a50ab62322004c00102ce01446f480091b0e125c67e816b01e2357a07ec00102ce07ba004c0511bd204b467e800909f6250407e8d3c825b059c000849681fb03ec4bd4009812e36d407e910d1abe34f40b393911b5a071c0af810700a237a4004847b08fe04b46f840099d5e37cc0048dec825b05e467e40fd9a7a01446f480fd1abe13ec0b38001092e33f40bc8df10ac22504532897a81fb01446f48167000a3b12028cd3d01c6059c000805108ba117c2368deb19fa09bc04482711b8a008c6f282930ffa0b7c3e18df510320b24a5740519a7a014467e804501f63f8a028cd3d025a008c02880fd1b8904dea028d8681fb038c07e82711bca1ff43e288651f1a37d416f943d1bd504b669e81670002022407ec49f091637c44588dea81f713746f940cd826a357a04bc0971b0e059c0b48d5f01f633f4027800102e205646f8409781f633f40b3812d0236025c6f780fd0002125c6f493910a92439c24f826f04e237ac8cc8dc51bca34f41498842812f04b404b80fb19fa059c000849d04de524c8cc82711b8a357c69e8de502ee023406f94130ffa37c46f387bb21ce3f4c6f58df314ca37d403481b9019903f66f8817701fa357a096c0fb19fa059c000812d1abe05dc09b8df08407000409bc137003e056624f8088826f127c6f98d5f0002125c6f480491b5a329487f91991b8a34f406f85a51bda09c46f294130ffa379c3dd81cf02ba057c8d083691bd6299420a80691e6a0b246fa412d81f633f40b3811301fb00149ae40fb82ea357c0b380f1800a04d205ec005026d02de1fd8f9f08810296388870d125d027e6f383831bc5021608e85612809017e9cb8dac804f0174005c0050271000e26c8dec800337cc0008deb000634f40058db501f20212005c08d00d203f46f784dd013e036c02f800b01fa))) (q (q (ReplayFast.packedGroup 6 0x357c0e381cb00be36d2114cdf119fa002c6af803b0012130425e8d3d1bd211bc107419f8a8637a20c3d45100ed02861148def0016357c0208009033e37c415281870142083c67e40a184520a9402980a108fe038e15490b0814337bc6f584db0452067c6f882a5030e038c0058d5f00824bfc050418788ca061c6f542a5833e37c41148def01c6002c6af8041001237b405087c510ca0a9467e82a708ca37ac75282711a5637943678df4854f002c6af80411bde37b407180a10f8a219426c8500854b11c4107419f9bde038c0058d5f008200240cf8fed19f9067e114800b1abe00240008e9f092e36d40c7819e8453002c6af85451bd1081e004820e840b37cc0dd81f786f21f520ebc6310b3506ee0058d5f001215242b094531b0d06ce2198df2830f117485884071be606cc0dd8186836711747578549216213cc20384bd098637bc69e80e309ba06cc6c382a50377014c67241b3811a002c6af8009000204240e087cb27120b043ea91e50f7a0d7c6da418799fa117475785490016357c01d80091b5a12f42618def054a34f40718d87030e02820d1c00b1abe00240cfcd87036a1b5a0c2c00b1abe4ed4a1f87d482d7002c6af84c1023234f43df87c10f7a023406f87d70fda06146d6816b21ce3a146c385492769061600481b282d737ac034800b1abe00240008df314ca06e407e8f7327120b046c381cb1e5d051e005955b1abd04660058d5f0982045e1af8d3c822303ac7d040fd8a92154c07893911b0d03ee00080991be6002c6af8009242e13c46da83e701d606e46d681d90fc2068a078c54b0aa6075c6f840bd81d2002c6af803b001202be6f88471012f3fc403b405ba7663df445b40278126136474740258016357c6f480158a8637c2005c0151bd2002c6c380251bde34fc07d4025804e002c6c38113002a37a40128df11a7e33f4237809700b636d2013c0271bd613bc0058d87002a37a40128df100121ed44388055054e114c2a48d3f19fa11bc2c480151bd200946f8800b1b0e01bc0138deb08a634fc67e846f0aca11540898ca5119218540889253000a04d40c281570b8a08a41c440558a2601ba005c0151bd200946f88009001604546d68055015e33f401f81f70f5e1f4c09693f4815f02bc037802501e206442e140af8016046408b8031004e37ac65284ef090a232202ac119022e00c40138deb002a37a40128df1194a1174235816a801700546f480251be20154237800a80ab04f402a8dad015e02f4005c00b19f902f66da80151bd200946f8800900e6025c0cf87b50fda06cc7e48d3c815f02bc6f9404f809e064405e40af80aa36b40128df100123c1c75a87b500b633f40c880f080b700546f4806f001200049d993e71bde34f42df8f23284a529202ac065002a37a40128df11be615340e081470266064467e80551bde137415740558266064467e806f03d207140138deb0012000465284ef0b7e4794160805502720e5c7e38d3d27ce03743d7911301f90156160800900aa016c69e8dc5011a4f9c06e87af10ee3d5427590db015e37d20a3c025027a002c0cf81328017013c0054133826a04cc02d8206812f00fca5c4027804e34f404b82051b0d025e03780251be200546f484610862153c04b8a810a26128407881912085025e012813d086215ba013c0251be200546f48461086201bc0138def0a260aac0128df1002a37a423080091a7e33f49f387af1082467c6f94027804a37c400a8de908c2136c07182af0a0233f442f8d3f1e724f746c34015804a37c400480271bd600546f784c71a7a051c6f6809719fa0c4402840978376009c6f580151bde00946f88491012e0aae6c3854f0ade2a020ddc0271bd600546f784c71a7a00946f8800908ba11a467e80971d6e09bc1388d871b6a37146f281b500860a4c7fc4147802a12f46f74015804e37ac0128df10012136c23281bb10be216c3d981471bda130c69e93e719fa34fc07881911b0e36d42a781b5002906ee0138deb004a37c423284db055606ec67e42ab804e37ac0128df101e2064498b8db4854f001446841bb81d214020a3c0251be2119479c836a804f009c0128df100de00240838113022a361c6d681bb054e34f42638def00fa04b40a387db10ca0aac67e8eb70b850aae2638def004a37c40748471000501f6004845d08fe33f4074807c854f101423e81131b0e04546d681bb0232045c08380251be20024652812d028e1f5c75a87eb0f6a06cc6da8eb719fa4f9c238816b9bde13bc4644025994a00940b582b3054e37a402e8405004e3eb408b867d09a651cc2ee8e5c854f0aac67e816b1a7a00246f982a71bda138c1fe82b1055a2152158c4a51bd90ab63d99010854f01bc01282b31d5e163c07840fb81f633f20b5c00100de0aac67e8009194a3c8c34082b11b8a00f40b58def0b76130417f8db51be637b415682a701ca06e427180931bca378c1618f7482d70aac67e816b1bd203ee07d82ae82d7009423d8027022a05ac6d642b180de00047918681004a0aac67e8ca505620bfc6f98def09ba0abc7f78de8804b0aac67e8deb004a37bc4a084db01d214040bc885e804b37ac03782ab0b7636d46f982b91bd20b7c0c48d870aa6009216fc05d001204cca0389bc857301bc2dd8db51be606e41558cfd01ca29941598deb00d20024231803f00ee) (ReplayFast.packedGroup 6 0x17e6f9802d1bde03b40528ded09c606e404980091fce00b40508d3d009237a402f8d8700ee01f46958df505920b3c6f288dd1bc501f6001802d014234f46f78deb00fa25042328159233101f60528ded07fe1ecc79c802d1bde03b40058d5f001225f4058938119f901de0168df31bde03b40dc80090801017e0168df31bde03b40dc800900be379403e86cd013e37d478d800b1abe04240248de9000637cc0048076813f0b0401680a11a7a01246f48001194a0b541678de71bc60a8c26583e1063d01f60058d5f021201246f48003005a028469e8df31bde03b40528ded09c606e4004850510be218c43087d710f21fb49da814527aa10cc0ee854906ae37c46f583d50746413c9a288dd1bce13dc44d86051bea45743b386a080bf002c6af8109009237a40018df3005a37bc07680a51bda138c0dc809300121b746fa805f0a0a217c3eb8077a76a10cc2a4941f1bd5017e0058d5f021201246f48df3005a37bc07681b900120bc40ee8d2b0fd637ac3eb8432809300b40508d3d1bde02946f6800900b633f420c957e800700b46f780a51bda002c6af8009000637ac0248de900b633f424480148093000c6f5802d014234f403e8dee8007117401680a11a7a37cc6f780ed014a37b41ff805f1bd201246f8854b12fa3ce4001405f814a37b41ff8df3005a37bc07684e30012016c2808cfd10be02c479c897c8093117401680a11a7a37bc076849502f2000e42f8002805b37cc0dc80a51bda002c6af8009016a37a4024802d00be027c22e849b090233f46f580e500ee1ecc5b9409f80be02946f680b51bd20ff40058d5f1be6138c0788d3d016637aca3d809e816702946f684e30002329405981bb28f61f52078c3fd06be4ba425240b39fd6008c27784c901661d7483a80ac81670bfc3b285250f0e166a04fc02d014a37b46f984e30372024c0348f7301ca03ac153405f816a0092016c0b51bd2046402f8cfd1be602cc04f80010a9202c46f58feb0046022416084ef005a03640c780f11b5a068c0e68d3d1bce0b1c166880f1bc903c602f8cfd1be602cc04f80010a9202c46f58feb004602240c78d87014a37b405a8de907fa4b1c42b9336816337cc005854b01fa154c078811b1be1027e242849b1bd6152c6f8405f816637cc02f84831bd6152c24c8df080bf01cc0598549016a329402f915f09de116430d861f1bea540c16a82cf013d017e05a807301661524160800b1abe37a46f981d1000202c46f584ef1fd600b406c805f0332001417d40b18012002c6af8049016201dc3d782c1014a37b42718001208e2ba43028d8701f6379402f814709e21b8c3ee831b07d5051e6fa868f022e2a32059c0b10016357c05a8de9009202946f680090166361c0a38cfd02d600940c28deb22be061a0c2c2c1000213bc2b08feb08b200b48118de70c360b546fa416b8016357c05a8de9009202946f68df309c6002422e80770f5e21048018deb090200520acc18f1be1051e0598d87054a03ee00082c705860b246f38de31bea02647e940b381660b040528ded016a37a41fe800b1abe01246f984e30372024c0048109276a00643ea8853028e33f40c28d3d02b203ec6f2415983f202946f6826b1b8a07f46f182a3088a0a2207dc2c705860b246f38de301f637d20a3ceb50f6a051a08bc6ef0dbe096a05acdf30372002408b81d901be02d208bc7e90f7a131c00581171abd046600580151abd038e92b8dac816b131c69e40a5814a04646f940a5816a34f40528db50016357c05081cb1bd20124071800902d6081467e4119814a36d405a8d3d0142038c11481bb0faa1ef408c40b5898237bc0528db501da00246f98437039637a407180090fd61f9c3d98207276633f405a8deb09123aba05ac7e7040e02d400481cb1bd21fac3d993b319fa3ce46f980a51b6a038c00594b501fa03c4574811b8406361a05ac1cb1bd2117422f8eaf1bd5029605a8d3d0982038c6f780a5023637ac2438eae823700240e58de902b233f49d987b910ca1ebc42087b301d2018c05280e31fba083c6c3811b038e36b404782ab037a37ca155c4db039637a404d80011e760b0406c84f51bea1a3c575420f81c6029409b8009039637a40ac8cfd27661ebc3e981b2826f002c6af8107021204da0acc0b51a7a038c000804d032e0562052c1cb1bd2038c00482070f5e4ecc67e81970149081e2a481cb1bd2038c42087d3296a37ac0dd8df2814b02d469e80a501c502d607180b50142065c27685bb09361e9492a40b599fa03740058d5f039637a40248009016a08168af820e816b02d40058d5f039637a4024820501c502d60e580e30002028405a820708ba3abc8af42078002002c07181cb1abe028405a8cfd1bd2012410340b5832e02d2114c4a31d5e0aac11441cb89860ac469e411b82365012071c0e31a7a37c40058d5f0986067a071c0e31b6a0ab46f940e38946038c0e58df281c737c40058d5f055e067c23f805301c50abe1578de9056312f405042af9bd637c415882b31b0e002c6af82af1be50ace6f8800b1abe00040c5808900a6067a158c49d01410abe9ea8847233d0ab60058d5f0082002406f81b91ff5072e67e80dd03950aae2608d3d01ba0384153ccfd054b09c46f24229890212140e5cdf11bda002c6af8cfd007600241148def08e2137404b405f8016)) (q (ReplayFast.packedGroup 6 0x4a3a014c7830052015a042cc790655015e02b8085028a051c9398b04828f49cc32487830b82407c38580bf0b5207142cb81ec828b0214810901f0e1616a486787830ef6169c3cb845b24e6001402b814701b6079c08080f901e6192422e890b1a5e35ac6b08d6319c6353c6b78d69011a137416181c10aa61f1a042c1470392056406180c501b6079c08080f901e64a4c0ae808502520e7a042c14521b21c2c2d483871e1a436438585a708b633a405f8005010a04a40084085810a50ac0468d6b1ac2358c6a78d6f1ad235c426f82c3038223aa0acc1c900ae02fc770878302b2485c3b985c103da0c1c2cc864882b3072405f81ed232e015c58287830a1e17020a3c0bf1dc21e0c07f814700d6072481d82db02b24364385852e82b30e643c184f51cfa169a035c0ff0f06407c3bd870b05ba169c27a806a828f14ec1d740578f06015c2d585a70e161de41bf8fd080af02fc770878300ae465c78690d90ef6116c38581c90b520e1c9718011028e079c0ac83cb01b23cb41bf91f3244a165c2ff8443151d05663c181970b820f2c7964147817e1e0c02b877b0392051c2dd8f9c828f015c8cb87830b82190403840578c7a13d402b814582521b1209fd235148101ae77091e5220e04fa02bc783143a0024384870d05ce18f43cb8ee1096219f4949805700d612f4abb860280af015c730860280d73b84035842d0d7608ac961413782523494362412d969e30f2091c0051365046e2ca806e82331a3447792eb0da1045e2ef841c81fb054c05340fb87325602078d00d28b60042071c2fb293210ec4dd40cd8a460f0a05ac727237102ce393872d181102be05780298c7a02cc05a8028817b062476240b78eca1c1c1c540b58cf212d432c950b1dca19a425c81ab0d562ecc28e8966805319e401480b109a2133402c8f970c8a10bc74980330d7500a633c80bd005102ce05984b50cf202dc05a40bd8e3646ca05bc3810eca1c6c01440b58b5200a438291b2816719e446f8765070216aa058c51900dd02be3c6806e814b0e6415f8c3f015609fc01a40a18cee1c64901409f8d0e1cc204bc05301f20222042d42b235d01f61d9807d29f20e3a03ec67d047e02ac6bc407786fa293a02fc153149d016e34386e880a32a7c21d8a8e80931c841ef860c805b00cc01182408057299c3468a62802b1e1c890400b88fa4d12004d0d905d2407a001c7210cc50006000802b000611f46f440038016357c00a8001090e00aa000c02519fa00ac0018db5014a37b4049800b1abe0024000802d1bd201242a48df309c60144237846d1be237bc2b084ef0b76361c29281090382045c37787cb01ce3792024c04900a3016c6f9404980a237bc015804908b200b46f4802519fa000c6da800108de37c42dd81d70a49016e0058d5f004a33f401d800900f602946f684e3005a37a41fe87af107a1292028c0a51bda00b46f4802519fa002402d4049805a37a40128cfd005602946f6800909de016c6f7402d804a33f40158405005a15249f484531bde135c05e802b080a00b42a4845325524d140018db5194a04dc0248085031a4b243898eb0809300ac6f9854927d237bc26b8d87009207040128cfd01d237d403180a51bda024c6f1915d059e3dcc42984a8809337cc6c381c1004a33f40748df500c602946f6809300921ebc3d987df2976379c1c391571b5901260128cfd01d2002c6af803b001201d2016c049004a33f40168def01d202946f6802b1a5637d4272800b1abe00ec00480af004a33f46f780e90016357c01d802b001237cc7bf81ba809301240168def0056009467e9345150211c46f886370b3501260168051005a37bc0528ded005634ac6fa84e500b23eb40128cfd000636d48c8805f073211c48eb85bd1be100b601593e9014a37b46958df509ca002c6af802d1b0e15946f985a7050a038a016c4c71a7a37cc0128cfd01ba002c6af803b001207040fb9388804b00b46f8802b009211fc0018db50002014c044818b1b0e04b40058d5f021202946f680251bde136404980091a5609c46fa8de5059203bc3e581c11be501260528025016d00b6012802b000636d40528489032e3a7c8cc84ce804b00ac0018db5090a00942dd81970f4a3a0a012c02b090a00947448053055100ae01580031b6a00b40e38001194a01240c5821500a3028469e4049805637bc0528ded1bd6138467e894100bd00ae015802d1bd6000c6da80a51bda002c6af800900ee16ec6f8804900fa062c0288cfc80fb000c6da81c7014a00240b1903f13790126016807d0092000c6da8077000200b40e3807d03da45c400594e10b7623fc6af925d22d21d14473924528560e841dd8511105639c450a407d800636d403b85bb1be200ac0168deb0316055c67e846924a101de01580031b6a00b40e380a51bda37ac0058d5f0012000475081ef19fa06346f8805180a234f4263819e805737ac01583111be1017e0058d5f001200ec07480968093000c6da81c7000207b40b19391062900ae2a480031b6a00b40e3800b000250140c6802b023e04740668122805b02946f68deb005a1f5442991ec805b37ac6c3800b1abe042400481b2800700b40508d3d009237a40018def03a2017c032806300d2361c67e8deb2332063c2e182711a5637946fa86cf1336190c31a863d133a4d1431380a7132d) (q (ReplayFast.packedGroup 6 0x4d64120c21100dd08fe43a847684530f546b88e151baa3adc85f8f031d663532110c06f0c8608840a08ac8844318fc3668221067e1e2c3ab871d0e12050474b91211dde08fc1148e7b14c62a645638f25068908fe0a08abc845310745534221800a0504526402b805643c4037402b80561e2c3ab870d024a42240a09498841f13ec84b402b841e0884114802b06461e2c3ab871d1d2e191c31f8a91158a173429542298f163a5c8908aa08443083c3c587570e1a04948448e9714a9083e110820f0f161d5c38681252112190c323863f14a2290c5258227883e2552110c20f0a5201bc015878b0eae1c3409290890e3a050474b9121064604ac32186470c7e08444e08a1501c617347cd42118f1644b2107c06f024a1e2c890820f025626ec0f495b30f16448432186470c7e09c454e8a81152e0fb41d080f2841f1e2c3ab870d024a42248908a44805701bc10886431dde083c3c5912114b604ac4da8141005608843ab81e9044e18fc53042278e3a448c73d8a5906aa289a110c1411dde298a107c125041d085631f8b2684233a5c7778a6a841f1e2c3ab870d21123bbc51f4207a0761de2102c00514a1080610085771525080e5418641154908063a48201087e080403782030b9e08147ad91cd117a230c3d3937b16be17a411e868115f5081603780091791080e100806f001201bc2b9874913ea080c878801084070d5c2c08016840315dc03780090c822a5c5509353153507e691584d08267045409941df83be10f20fbc2c303fa43aa0f7c30f053107ae004806e83af075c0eec78903b31c5ca4440f381e647da0ebc78903ae45344e841d79372190c4eb841f13a600244ed89550c6e2752094c121025207aa0e5c63f150d06f6937806e8377190c5464071842601c2094c785025104460db81108367102421741a382a6176a0cfc153248502ce39080b2830f1cfc5bd4185844e08420bcc6b529b905164c2814482d70fb429341598e0a22ba0a3c1fb130104de2cb8254816b3b8435d404d88ba26c2012c15320cd005e52c8a870c7e056400b80250c5e08d41cc867d0a7e3d0c216842700de2a0c31e838f0d820f141e3945b221212b481f84f8804b247c547842d084e19f419a87190c7a2a340378a8329fa01342f0862f006a397c2f18a8104ea051c012404d95060cd40d685350276434c54081471521009609b8be0802f2a1c31e8a8714b205640b585dd0c7e113436085fd016a005c1348d131c5a3754073804b00f21ec441f842307f60ff471b90b11c75005e54385dd002e05e40128dd516d250246a680952332013419c417999f6348467f8b6900961fdc41f842307f60ff469390b11a51005e07380171bf2371c02580790f6220fc21183fb07fa37ec8588dfc802f0b140bc8dd9007e005c9e84179807a25fc5b440b5950e17743848e1504ce539495883a1016a2ddc41588c724722e9205acbe5174602d4565416b950e19f431e86030c5e09b4131826f089a1b040008d131c2a38b401f93d1058a005e3d787b11e3e20fc12580170845056631f81590c7a519409086710bbe18bc1a68bcc82b351942ef83350e3205645408745186248f4abb866f299610b48db415982a6519431e8121151a1524391862f0e9a230c46387a71076051c4c28ba516062c2473382f51ab24bb42dc84df05aa05120a3c7230e9a22ec73688c30f4e28ac54492490d1a47dca8992ab0b5e4bb416382f70a0225bc4b685ea828b03b41104137a1ea2f6a094c39d040103ce2e6868d11a6235446b8881111e1e9c8f488f108be1b42068c72f0d1a0e9c99840cd852e0d0497640bf86160e7403ed14b00dd01c6185852112ee0e741ea828b13120c54863938b28d60ecca0e827504fa1b045fa83ef07da35e43c880f3038a07bc0b395110a7a01c46c680ab0e9a01f445e864101a2021c44a80cd017e55741c740bf810e1e7405f849325e503366ea8e151c4615fc68940bf8a2e415c554407daa224e2c18a859b0c9201f4134879c80e3059c4bb86c1051631046ea8e151c460b1c8e382691a2501b62dd8a2280d7160c50d402996961b4a004c029017e1e0c004806d251e0042014c029000a002493286bf0f064dc48158ee100e216a40e6910927624f1ca15800924ca0e140358c790c2501c6296806b0052001400492650d7e1e0c9b895b520563b8483480d922124ec49e38e7301f250ac2d08d6f19c635ac22e8805287501ae0028135001256d40c993b11dc21e0c93286bf20d24422027c103276100a631b8009805234940048029276204a41cf8ee1236249cc88481cd189500260a28029276204a400480d3026d00260a2802927623b840668ee100524ec48a780710b2e2c64035804f00121c2c39f85a70b52433c324819904de12f425f860280133b8401493b100124422027c029276204a4384865d009d01c60148ee1140e00a49d8914f093201c20a2c0290f061dec86c870b0b5207349d88ee107964422094c4ed09e235ea035c12900524ec48a787831a4a142c027870b0e0216a44b8806b06fe1dea035c0292762142c002914f1842501c822813705ce0562027c0090d8a4362014c029000a501c027878320d2051c38585a70b5205142e093f91e5a0f2c3bd806b0c6605666cd8272828b00a40028144828f00a400288f3028b064c09a40298f064a3c01440578f06) (ReplayFast.packedGroup 6 0x16044c2409382b2024c49b8221042a0282110c241127d024e0498091045905661148221126e056445e8895038a024412490f51275092631e8093012226bc116c5d50ca908a6110893702b222f444a81c500e20f5400880930122269487a85d5079226a4a7886568443056445e81c500e20f54008862f134a0f2444a8f290d060184037415980de022e0e28751040215cc045941080e30714038874d038a1c8449b871f0e4a24540ac930112d505660e28721126e4e2c48a40a18c5e26b2038c915117a225403880a102b202bc0e2899328d6029a0acc1c5135203f4ae040a1814224fa038c91500e2071405388bd112a024c04881590ca64b3479489370d060884a6389ac8443225404892cd0451056649d81c5014e08840e280a712621b342ef862f02b1088611f899282b301bc047c009083901c60e288bd112a2454110905f00e23e14002805e80e3245445e88810442225482f8249011e07140a98a4f00e2429a047c08b011e024c38d8b6d065a382ca70822d042643142fa89370b961d0c38a824b02b236c2125c7430e364dac20980348493071407e8952844322f4110823f872a2ce403742298c5e24da110c89502a6269410a8f291bb626b210ac1c5012602448df8f5a838b0014482821511fa251c114823f121a02340e28915042a23f404889470c8624fc8368249101a20e41ec83a1060624dc4058883218a0882124c1c5122a085447e894705ea190c49f423f800a24140e28915042a23f40468091047e09247e6907884930bd449f821b048318f4498423f842a23f400289050646251c0468091052a08a610d82218c7e24c20d4c1a900dd08561cc89470d0206f20e2c06f128e07144d388fc838b004c2ca8183120a004c2cc88e5011a0244095829d123624c2042c6450c86059c042863d28d60712042c6430a32059ca35839506321e3c33c863d0de604d44858084842304d44858130838b04d40e2420f8b4627dc66341c58b4627dc4858d6c828719e47ae40998132026c06480cb290d050604d8352826331e43b24119a592171208aceaf1fd6133a079c42f00b2238a03ec9b5025628fa035c0c1018a3ee40ae402b823a3972009c643000a004c777802b042a01ac0098e971dde00ac59682210f164484592806f0c8e2c8c10781188057004c0158241136500ae00982210056050474b878b22423bbc323807d1686045459e407d9dde1e2c890814100560884035864700fa059c07981150026290a079c22100261e2c3ab870d2242255c54080f307420e54590838d07de0fc416b81c5108a442484b407d8c8e059c009822100561e2c0a091211dde18fc59f807d150d04560b3807d82860452035c005048201f40098221005605043c591211dde2cac4d9814300d6045621d857d096e369c94d8d7680fb004c3c59121000a2d02009c241002501ae3238a8c8027004c32186470c7e01f419f802b022a04d46b38a8d083e01aa08ac33f00564f2a03ec64300fa004c19f822100561e2c0a091210c8e18fc9a28a8717ee10ec7498115294635da08ac78b224215d45fb407d8832004c0158eef00fa190c4d3921915d901f619182210b9a106401591d30685004e110802b0452106403e8013166247a2009c2290f164484323863f150e004c5f4878b2242050432393450c7e1d5c38585a7097a101c207869c80271e2c89082290026191c31f8a8702824d1411087570e1610ec4db8a11141e4fbc84b407d8c8e04541148419044201f4098820f124d04c63c59121028208a49a2801304423bbc52c863f13ca273c5b8407d8c7e0454114841904421e2c0a091211dde2e0c2e691e910fe222c5b188f0802704c4138807d0f16448411486470c7e3a4c098827104223bbc009833f07c6528c0cd4211a6ea01ba098c78b22423bbc114863f0c8e3a4c1b7833f29450456323806f04921e2c890814104524d1411f833f00561d5c3858e971dde08446b6805d253604c408a8e33118a36640a185a917d90926108878b22423a5c9ac423f8c7e3a5c7778b8704423a5c7778b8f0b9a08a420c878b0be621fc44587570e3a44845bc864716d610ec3078243189a1a0c00d8b95110e213c124823f09f611cc2be90f113d10926110878b22423a5c7778b79087601cc10884750afa27a211fce971dde2e3c1248395047d0926109821b04e60c2c577423f8f363bbc74b8b6b0f1644840a093450eae1c24386891d04da41941fb83ef12ca07241da905084533a5c777822914d618fc110822900561e2c8908eef0c8e298411f8a8101e60e8482d8ae7083e486211fceef0452191c5308a59044e0882114c64702821e2c8908229047e092442493ff22024414689846f1c59092631f832300de1e2c8908a8104421d5c543833f0a5233cc4818e7b145508fe1148eef0f1605043ab8709044218fc191833f00561c7474b9121047e0004303824915023f7c771424980561e2c0a091211092115c9ff88d1220508fe34686831cca00cc4248a871b16393ca268b028067115c22c803313f108a63c58221005609c4134826f00020924125823f0451092e015878b22423bbca6a824b1d6e359c6b68d6908c22a042a78d4f03164b22125c39507ed08fe31f832300560d0c110878b22422084412884d047e2a1c37f8a80847f08843c5826900021824346868304e201cc74b9121047e))))) (q (q (q (ReplayFast.packedGroup 6 0x454c517408b8f0628740048783062a07ac045832d2282251428d80a901da0c44463883b0cea13549a580c30696101ca198749020a07440f389f107b64d5a082c51b0b9229c41ec82eb020a1254207432d811619d418a934b0f060e6c8108399079e4504acc9437128a442405485c709aa0d2c81d840701e50ca6a3a825e8117022c18a878301da0f2419a877723be5002045d139062a1ac4076902f06a24d2c004808b01b10c5605380090a722a92076c06f01da002410a40ed86660cbc196867300de0ce439d873d0e1203b42b98b8508520ca418a874681db1cfc0378009067207ac197863d06661cec38e8a5d06463eec8a1874f106e22a445d8641104e0d945558aa7145e2a0c0768a70867301bc004873315590cb6399873d0e761cfc037800906763b5c19c834115960cb438e834507d6306c20f8f1106462e021a2c06f00121d9c22e802686830cec004800516910cee0f58010867301bc31e80090e66309403780090e6600145a4806f00121ccc39f8b8100de0024399873d17d601bc399873b1596002419c868518450ce619187330e762b2c03780090e7a3b5c38e8767004e308c21d83f4866701bc29c832f80de00243998aad00de002439f8296865b17342ea8c3a86570cbc118431b8c1200020accd4102b234ec6a14315921e1a5a17ed5ad0bcd07ae0f58785122d03ce95780f285734dd43d641eba2e207ac14bc0a715490a460fd8246849f072499f417f82ce4d9c0bf424983820a4205ad293016908669348ee909d60e9c191883b104a1eac1ec83db20f23b3c07581b9054d082607784dd0491067e92f81c32a264aac16382f709ba0cb41d841118d1a1d9c2e683570636012492f9513254e20ac4618b6911221e9c7a988f12556136c0778296817706dc16381110fda02ea03bc63900ee25748ef4077841202bc18183c9074218bc1008259062222f430288c71076067c0008219049e4af435382b92512107c03b42b9977a48345dc424f94a23e14560421980ce0c44463883b117639b446187a7117a22041ab821907b2461c07582c5049e3d4c40a82fd05722c5c8ba8b1c857320ac3be86910571086657a8af904322bca104c74302a60c541d990c704120dea188c75106220c6c100893d0e9a0c445ac431b8ea23d6c1888bc90e9a1c8c390863917fd0c4618d874d0e423d6c195831118590cae7ad83330ea215cc7ad874917aa0cac4194333955e1d447ad840324460cca188c74d0e421d447ad83112b510cb63fc82488657055c73c8faa863701bc3a680090d590c462018aae85f70a1435140718e061c64a2a401980e20062176c07116e90866038821885cf01c45b742df80e2307a16ec0711a390b5e0388892859f01c493642cd80e2288215cc0710fc5069603881a4856701c4a6642b180e23dd2157c07110ed0ab6038879e855701c478e42a980e23e02153c07123dd0a960388f2a853f01c4793429d80e2446214bc07122210a4603887ca851301c47b8428580e21e6212dc0710f2902ee03880ba84ab01c443e424b80e23cea124c0710f9d091e03888ca848301c47a7422980e222e2110c0a1198d067e0cf8357002d067e0028743033e18145468259060600041d08221167a2cbc5ae8adc844301c45468f85214e2c0c578871f105648549738f6883f3163403741d9955608840fc8aaf0efe07620fcc00503f22b7c17a8aaf000a009c20f90f923d218dc5a341f9804e107c1148241110e2224435882503f2274c2c1812b2316151a120c027083e47a431b8b0c8453009c20f9073155d08865389423155d07e65578733265a01ba030d32b155d009e557802700c20fac0c3c6451555018631e86411519009e557802700c2190429c8bca80c32abc030806f154a1e0c94780a680c32abc0fc8aac804f2abc0fc822104522f3432081f916222edc17a8995042a306c10d818717020c8c8568fe9289a208440e83a1074a0e8c565880d11321e9c41a829f1ab2037c03086830d661b5461185cf004e193a030c0611825061e588821b0482061c13a82971016220c8629419159509065888683125108a610a822915061904116cf85154908a657e82290c822c2a114caaf014e2bf4114874d1186224439f83c900de1e0c8ca86831f4a090c12c8b51161908a6390863916190886557821503f22a0c3208aaf0442306c8b88aaf0452283c2558c0a8453450c5be4221a2e2029c5c083231622086c8e88639159508560028a4683f3191c34440ed80e20bd47338d592a7a16e407684fd048d07162ae930282b3350481382911b9502862a08c788127186c3244091a882556a046cad515a21a1c56c408b8a4619ec05481f880e3071403888bd011a1d3439089370116024449e8091038a01c445e874d0e4224dc04588c100dd02460e28071117a1d3439089370ea23d6c2c08639130902360468071117a07149338071117a022c0e2896b0e9a1c8c390895f126e23044b0408d80e222f47ad81c480e301c4491894d011501c60508093101201c4046809111fa3f5c836800512b202bc52840a191fa02340388809012241b431e893e81272024038808d012225448368993015e26a2045c093038a01c41ea80111276417c44b88bf1eb61d343a8820100de022c2c283bf080623ea049c93b02b207140498897117e3d6c3a68751135a1c8449b81c50c5a) (ReplayFast.packedGroup 6 0x32bc62d8cc1007e118c00b93d109321ebc6638841233e3322027c7190e2e120c0494021809e01ec07480210ebe134ca178eaf015a073c26684ef25f21c1c1518d34815b03a403d80210ebe3abc269942f015a1332074ccc100f6005c2338cc500f6005c231807301d2073c37794611e7a056c1c8816f997e131c636415b82ce056c0b740e984da0a2c07480ad837a008403d8feb0046040c3af80ad09a506f608181cf00f61d843ac86ef28c23cf4a6984f11f6e078c80683f081d3331413881ef02ce01ec00b87190e2e099c07481bd0c9107be03d80210e2e27d49d741cf80f61c643af825e80f750a403d40b797de30a203dc1cf00f602dc03741ed9992154c64040b78eb23e9a03dc0b7039e059c22e80210e021c1c3b08645010e18e4133826d18b6000464c81fb007a01ec3d78f1f03da07bc65e8373298a3204867838c83df03fc381903b049e3ed41ab956d133e1b041698cca83db073c380830700dd02de0e781e90e020f940b3845d00421c1c3828cbd03da316c133826d06e6000464c81fb007a01ec3d78f1f298a320486785a9016d07b624f81910441073e010871b039e07b43d6821083db03fc0ad81ec839f013c133871b026a1d843ac87170ebe073c4e489b303de04c402b82eb0e321c0c38087590e2e1c6c485917f248a0c4491b88c329521e9c18794f7255a1b643418a1509f60c242e441ef8e2e00842cf8579198d073e38d813500421c5c0e7859f0af232540ba8c7a839f1d642e38759093217120b7cc5b19221d843ac875f0e3605d411d415b8e021c1c0e481c706ea08420abc705143d02de38c871716ad00863808707016e05bc0108372809f09c462d4021816e073c0ab80210e360aca010c04f07ca02dc1dd81cf02b605bc010856105b207bc84e41cf82de02dc380870706ed05be05b82590041033e0b78c80816f099c138804f060a008431c8017016e032c06a8451019e051205bc04f062e008431c801704e202dc027821102ce1b2cab081cf1989084638c87610eb21c5c3af871b0421083e2a08c72816f0c64027c0210c6a1c1c3b080b713e6013c662420991a234ca027c04f02ce008431c801704e2099c0e7c26d01d3181462d8001193203a42338f7719821ebc30d8f1f233a332a027c0210c72005c1388267016e082430285490e2e33141078c5b000203a42338471009e33046638cbd0c3615846658c8109be0032027c5d305b64e747da804f07a502de05b875900420824a14824d039e072413682711902326462d8edd1921093618092f90d7a0f4a05bc021197a0a2c3b087590ebe02dc15082a318da09c41338c5b1932181400082d103f609343fb87bd11410b6631c8020841308240ad80210e0e1f42104c7010e0e082416d82d906e508260108707041203fc12c8eff03d9082601082590c7207bc03787590b8d07be38c875f04be033e38187011e7a18a2010c0cf004201ba0efc6c11882332a067c7070ec20b6c97240218e2e1c640f7826d03be033c324858b065e0824010432f8eb250b42e241df8e2e1c640f7827104da19242a4871b03be326462d803d048a0ace09a8220848b126424984870565077e38b871903de0c14138826704da192438087050b22077c8a382450896159a159ccc1198a112465f423b826a04c20b7cc5b02de3242104c301230900863ac8e91004107be13881bc839734fc2b08220837b1d7c62d86ef0c8a331400b847108da119c6638cbf19825594a1784d08377163c037414598b6034666284671981033e3b0875f0a7e155a00bc2b3002e2a2204fc0050f59023e7878208802f023c00b86891521005e00b8a2b013e023c1cc81bc802f1d9c06880cf151a1a340a281bb013e023c7618145019e2a340688b53066a023c39c8767002e086c47041bb9252005a0a2c0051485034606881cb150e001404f808f16523b0c59740d1811e03440dd409f800a290c197808f03761a042f883eb03de2c0c04f89bf05ea4a244948835114e35641ec8e6705aa137c0a241ef8d02027c3b181ef15e2086c339867917422a34343930522660c8437b8883047507be047876303de42d454641ef8d0228ac49486870ce62a2a04fc681013e023c0c1876303de2f1c52741ef8ec607bc0478637013e19f45438bc716ce2c045948bd6865f19f454342b38c6e023a04fc09f0565033e321808e813f027c0f7818303960fac54380cf16d60c8c98286811605072e31f808e813f023c0e581ef065e060c1ea808f0c6e2d9459d872b06464c1404f886915fd0cbe2e7868703de060c1ea87630eb6023c393832f07424d8488d904907de2b9444a82eb04ce459c3698001115222941ac888f113a39b4478876b0aa23e4a197c727013d0ace0dd808e83df2624047c00514862a3c047806f05662a1c99480a71f0a0c4446187a7117a28ac54586810bd207bc54642b3951e023c1978a8b0c7a3d6c46187a7151a4bd4343882b26ca0b1c96e84dd01de24641598f90865f2a3c02b8a90865b1a1c11d408f811e2a1c5478005150625347e78a2a862b3abc33585e529c5023e31e806f0bbe18bc0478a82848318bca90423b912e2354865422d8382154c12041e78476108202bc05700dd0416002808b945e08b4523405780ae022a076ca47251228ba045c0a700122a9431e80091556022c3c1800903d603b41df874d14e2)) (q (ReplayFast.packedGroup 6 0x10e01c80070eb2277a01cc513000e003c0108caf0e321c5c00b826f009e192464c8cc104d218140008693288a31b40b787ff233213041fd84611096330c66384e1031e07b4223400f8a32001c3ac800f093e00e466095390046435c2e34039800e003c24f8017198a117c65f8e9f2451003e6628cc70072003c6604039800e34ac2458cbf08d6005a007c465001d001e00380b1007100fe38b851f198d00e662d8049007e00e400380210eb21d7c379804d198a003c23680431a560342021ccd30ac2010a026c7010e0a321c22786e7002e34ac2368c828093001c322803f0072001c01087590ebe1bcc38b94d50092314463285a10bde166a024c0170eb21c5c8f585a10b36171c0c68c8708ce321201fc00700421d643af86f30c8a005c01f94d50289010e6678cd108ce317a01fc75f0042001c3228635027a1b9c85887590de634ac26640398ae6010a007c645002d001e010800718b632dc01f80170072003c0248cc500020b1402a87af199213740264055800e00fc62d8021009232dc3b087590ebe1c6c03c803b0475013603187610eb21d7c79a8255191607040998c8102624e4401d8549048a0882024c01700de165cabe4043aafa01ba01fcc5b000e3314233846d007e32fc7f78cc0807f003c010827280730084657400f800e33141318021000e316c65b803f0e321c5c324845d001e39946578c99195640e43d78f5503ed003e38c87170c921174121802104ae32bc64c90390f722194007805700720a346558f8d1996548426b8500807340e43dc88650f621fc43d78841007a0084657804d00ae00f40108caf0e061d7c3678ccb29be54849ec84f7198633047c18049095e175c111400f8e321c5c324845d193240e43dc88650f5e20f401e8021195e095c38187590ebe0154021864b0cce00e402686cf199654849ec81571986003c65f8509182500e638c87170e360a2c0a9803905ea04b201cc7190e2e1c6c01c405599320084657825308ba017402a403980722eea02ec45d193200f402e809100f6332426e82a881231c043ac877880f70db464081c1199101760108caf0d9e332c38b8705058632ac3cb898e80ab40e43dc8865007a1c6438b871b14a230f410d804da1aa02e428140438e2e077a01fcc5b000e188c31c80d1002d00362cb806e800f01bc289803f000e008438c87590e2e005c02186490c0a003462c8c6518a6013462f846118c213bc30d862318d23154a22806f0d261fdc627885301ee130463190e918ae42342e2404d98a631940108c59002e1c643b087170ebe131c12f82bf189e01bc14987fd0a16146c02687bf28723d4c06c944505ca3152006c0070086005c03d8055194611bc64e800d00ba083a02ac7190e2e001c02180210c92181403d86230c3600fc0488055001a50bc02e8541012631da02ac017007e010c38c8717000e1924302807b0c36188c048846f015a329ca228f1f0f5e0152048c4ef00c6008465c8cdf1952039c16481470d261fdc7a98c7110a603dc260942f19b2334c87484e5195a092c0d8907680f7005c074815b198d010e38c87170c9201ec0488cc9007e316c0218007004255e41398c99192232bc4748ccb28ae0b9401e80e503720b244c386c3019e0ac2048c7010eb21dd403dc00700421c6438b861d0c91010e38b85bb03a606342d1403f98b6010c24c807b008600fc00380210122073c0e9819911d206f20e9c717020216ec292859b09de1b9a0e7c717039e16ec74e41cf804223a40108017037a059c30e81cf03c6074c66741e38042078c6588c8f197631fc27482d50451078e03194170f5e074c6668c9319aa13a416641d38e321c6c10441bd8e2e1b9c2d0409180861c5c0de85a10ac2005c04881cf88c63302048c03f000e0084139861d197e515c04841bd802e01ec01e8043007e001c010870702ce477c0c688e90c3a02446608463199a32cc66a8c93036e0b9a048c7610eb200841f787170e061d7c38284bd0cca169c4d1407b808600fc00380210e36325c64d8499058e005c03d8c9f08c6327425e84c7194231ac27081bd18fa02f4639809102ce06348ff81b71919024638b85a30b76024464641bd8042325c16387190e3606fcab191ff2a5a31ca03dc02111d1010e01f863900f6001c00b80e9198e005c003802102b6316462e8c61058e01a42308c5f097a131c6318c4f09c2010c07082930146070c633415b802e00843b087170ebe11bc2348ccf196a131c15f8c6f05260e440b3804c81d3314c64f8469194502b60108c5908de32ca03dc07b007d024e63a86931a5d01ee010800711d101562c19416807f1c6438b80550c9100e610d8b34800f098c003400d8e3211e47d64007801a32fc62d8063004232bc07387190e360004162848f1fde001c00b92af198212f40b78469005a330c01c8cc7051613841288391014632440e988cc801b316c01f807b1996008465780930e321c5c1318001000e13bc24180170c9211bc663800d1d5e166c2d08cc30b76059c2728cc9192206e4167400d8c0a316c0108caf01ce332c38087070eb215242b0877519921f4464084eb038200341678f31197a033c1f98caa812701ec01087610eb20fdc0808c5b04c6000400384ef0906005c292846f0fc9001e0108caf01ce332c38c87030e021c5cac28cc108ba001a03dc021009e) (q (ReplayFast.packedGroup 6 0x1aa02ec0b10072084c03080050142015c058803904260014048805d148249047af812b13c1024602b80b10ea2230c3d388bd103a202400880390426001402680cd0122276c571931115dd024602b80b10ea222f440488c30f4e004401c8213009a033445d8e6d000a005c05c8adb012204ac4e640b99e921dc43178ae08163160400b40ad84de00e2050ca5123063d7c920812b13cd024e11a803881230d1c77a88250b0e231c7ad89e880f7031c4a74039802e0134030803900f61604a3285df0cfa108402b94cb084e43b404981210ea202445174093800e107499a9001050e370c3094091800e177c02b867d0842519403794fd012229c420e933520fe0a1c6e14091918e20ec46187a700ae4bb495e868313de29741d38aae80f7018402680390bbe015c55580798c5e107201cc007009a00e40084071a9fa01ba030c63d0099017638f872516c10136053804d00b7003c530404d802e060c026805b014e16040f5805d117a20748bf8ee314c101767768d8480b7029c02d806f0d961fca02dc05b014e07ac56288cf074201bc1ca88f880b701340308725052e029c02e81eb00e23d7c3a78ac5118622ec3d38827158201bc3c881e90d96171c54b84fb0b6216bc955805b102e1b4416486830ed2562c96b8b1303f60bdc1234071815e0a5a030c0a714c1017603780558f220122026c183014e292a013c443002d00969db806e8037006c556802700de4edc52e804d1556009402a83a700de009c2cc878900ba0f6441c87a72a76170202ec21500aa009439583a7064601bc01385990f120be402e877124d23ba434885c503a20d841ed881f106e0a9c41481c1211d01760128055074e01bc0138599042a234c46a88d9103a20a441d8ee3211e0f6c092813d03a2066a02ac06f00c2009a026c643007f006c5564027804e26f2010c41f002d006e01f8057155e0134010801b154a085491b8a2f124a429c109804f1556044455381790085013e00392b900dd00fe02b8aaf009a006c5528311117a085491b8a2f0d02230c3d38881155245d42f48187002d006e0268025062222ec73688c30f4e224402b8aaf0d5a18f44908aab007e2aa496e92b325ea42e407781c309ba0bc41d08641055e005c181801b154d00fe01f8a2f0c7a2494094403f8c7a2aac012831111861e9c02b8aaf163e00fa026c02114e20a5c31e8057155e297455583a72a5e00fe3178aa6804f009c01f8202804f00145238007009a029c01f8027246e28bc18888c71076230c3d388bd103a0094037812b068e0d0c340821306424ae449a8aab0bd22aa2026caad007e191c00b404392ee0e640d78283063a4a0c97c403f807e00145238aad0d5a161c3a788bd10ce010c0958ef90dfa151c20f862f1549010e553803f155a1ab400285870e9e230c3d38a470256490477b82130dfa1ea420c841f154a18f433e94cb15562d54554403f80de430c01f8a930afa0084037845d02ce18dc514898b154d00fe037858d1526190c31f863715562a94553822703b10096538802180de001c0268791042a010c010803f155a0c4445d8e6d117a22540f58aaf066a0e548638025182e3f4413a804f29f6433460a404f961e48dc60c404d8042054c5544049800e5222021c02100de1e441d9905a807f01bc0108013276e00142c689250f59008601f8021155900fe0038039052d0086009806f0b32008400b8573042a00fc11f8a5d137a04ac294931110462a94435821e807f004c037858d152500e6037867d29f9008608d8012801f0d5c0538a75001e0d5c05380571589003e1ab80a70e4a003c002874d1176231c73682191495003e03783a72a5e1c9435781d11a4a0d5c0538ac0800f001c01c8d3f000e0084043803f0ae6003c38087170e0a122c31c8269199633042b6831b140500e6050803e8043005c01f800f000e00846658caf059200e4662804919821184021826f0d9a3264799816e8093001c01c8cc5004232bc0078ccb009200fc38087170ebe13bc13782691932000402693ff1d5e09e45df8605198610fc349864d18da32ac02781e11ce609f4781404f807e15cc3ac85c4809b001c01f85730e021c140e5856a8073005c01f846508d6330401c8cbe809300fc2b980070eb21c5c4fb8969044100fe007800700421d643af8049009e1bcc24e826f198e063c01f8269199600042b0804d0c123302027c049000e1c6438b804f0c9209a41378605009a063c663404f800e127c6634043801e001c3808717008501260248007093a1c6438b804f0c92003c3ac8021028601ba027c605000e0124137849d001e0084134804d0102331c64c8ccb1902332465780011d5a13ac0e082df19210126007800700421c643ac87170ebe1bcc024849f0c9209a41378605001e008464c8ccb190233246628caf00020b2427581c101de0a42026c0070042466464c8caf00021a4c63640498092003c01087590ebe1bcc380870519be32e4644856b0b82337466d8cd7059213ac03281c10d9e03bc60885a71d5e117414440498862003c01087590ebe1bcc00387010e2e331c24f804384d201c2007c00f00dd00e600387192861003e0218017004232bc01c8cc501de003c00387190e2e1924134826f0c0a186c0008c9919820b1434981fb09b6119422f8c6d048e331c65f91991d3e063c64881b51901) (ReplayFast.packedGroup 6 0x291a014c005005618f45288641046a033446187a7143a1d74317867f00ae293c01482eb056e09d487a8a4c8057001401c8a4f00560c4445d8e6d11861e9c44888bd112a0d5c045871f148e2894037863d14a21a1c97a932121724b7497682eb05de0bdc0e183a109ba3b8413b80430a9224041574043800a18bc15c8b328073015c00285df148e01bc4f794ed0c7a2594120402b805619c42ef81e7000a291ca758641007208ac05a402b81160014527801100de010c3c88a5100c207a4015408b80ae03b2042c641012501ae07580ba80c33d6c46187a724c64b7202fc00d157d010e31d8060803f0c4446187a706ae067ca97400d814e0034021801f214e084c04280a100de022c34080ad066a0e64a4085f10e92006c7a1830100d6281415e805f0a5e130c38580ee80d70cd4a40868104fe0a8c05483c700d502a67c584ad0695028604583990d0217c407982bf1f7e006c2588533015209f42d6852e810b022c03780d9010a007c05390a704260cd41cc94810086003400b831111861e9c34080fd04fe09f405082bf015602a400d8dc328ce14bc078806a8143022c13e805707321a0417582a309aa13ec050850b0a361b1c36c80f11892160420f8dc881fb1a0403780d1015a0cd41cc94810622231c41d874926ee0adc15e805f07420bac18680ab099a0f640918a70810b029c006801726260c4202fc3352516431c76c8a05221214743c94043803e08bc045868100be015c04c80fd001a17c43a4804302f2192202fd4770115003602b808b0d02191400d800d0132258c25a805f2b1d003600d80a7001a044404385f1003e0cfc045810302ce1174145820100de10ac2cb8137027246b419e84c326d90036088812f014e04440068095011602a409680ab0d020cdc0988035010a01ba098c087029e06640ce85972346551474a8a0b1f5d04beadb806e825b0034088845d003e029c18888bd010e4e9c100812d0832109426184c7215201bc10e85971a1e38f47018fe2825b044405393a7011604dc037400d825a044405385f10206021c088816708ba022c1458201001a0cf2096c111014e022c3408337010e01bc21585130b2e13449918140822304440378513011610ac0538311117a207400f83430df6022c34085f100de0ca444085f3083213547de80a9025a034453884b5024504b6045806f0d02029c18888bd1102207400f83430df617cc20c84d501523ef41909201042617c419488c7107624d400d81238d024e1c1c784ad01e1044604586810be21914037832900ae007c19f80a70622230c3d388bd29ee491408885e929323d9c0bc8055214e084c02140858a2612ca02fc2811dc9007e02b8005014e0c4445e801f149e022c46187a70d02017c52885e914a9017e002801f149e029c18888bd01160c3c14c806e803f022c00f81a9014e007c045830f00be02141db868105060e6476c92831f12403c054882d17660c4a042d4810115007e0028907000a2944053808b066e021400f8807148d0216188808511861e9c34080350156291c25a907f09a21c3c27d93ab20010216a7c8a4680bf0014053805f014e022c002831111860214528839d03d61a042fc8a54810b0e74340830b057600143c79213010a0ef41dd81230a3a543c943868317664ef452741058b4e006a05cc3b3072a23e40d1408b80de015c04585f10209022e04580a7062222f444a8881066a40fc05c84a30b9602bc85185f5025a28f451b933d147104b60538311117a4a2410285b3047a03b60028a54811703b40458005014e0cd400d80770259022e0768005014e0c4445e9289066a17c4528808b00ee29540888a4c81db029c18888bd20e202bc076412d814e28f451a81111471040eaa6805b80b601bc19a9085074207a42018311118e20ec0e883db14e1016e03781e9014e016a07bc575002d033e4e3801a819b0c4401c407f8c2e188403d401da33201fc25d84d4800f18fc00e87890b8e002474b87890e66033c2c68637000e190c8cb859529aa166480f801d002e0774002939d01ee110c8cc80f906b6033488340f79d3e09cc07b90ba819f1e2494740cda59e133a00ece970b32001409a8e9723621ccc80f85950b3200741ad83cd2211007674b8733232e00140ee858d0c6e18fc80f80cd00121e2400e802d04e64a3c00340cd89e2040c1e094d2803b3a5c39985bb025e465c278800503ba16642ca858d29aa007431b839f0c7e407c00b80090f1217444bc88e72952033400f8537019e09cc14d8006819f243c4ff828f1a020e0c06740cd9e8227fc14782931a022d1437a401d8e663a5c2dd812f203e12f406684bd098e1ccc74b91b1203e165431f842f098a00741e6834a819b465c27887330812102c31b839f098a0332094c5990b2a075c8bf402b8c8200aa003c00706550486003952481ef001c53d40ef800e4ff2074c0072129039e003931481b3001c95c40d1800e53f2067c007298103360039496818f001c7fb40b9800e3af2058c00726d502b600390748143001c17f4091800e083203dc0070e2901c65608ac52b962afa035c1ab234900ae026867d0056001c038402b8072013411a802a80bb04ac8da924080570134008874900ae00e403080ad016201742d180070ce2177c00b8601220a2124ab089dd144613bc03d8525268e098c0b5815d0056)))) (q (q (ReplayFast.packedGroup 6 0x22044478f570c7e45fc2e691e900ae23c203cc791000618dc0038077072a001492294990e4e41ec1fb83f1142a53dc17583a11155010e00281250c8e010c02f40778b32004a038c01f020901866a48e110526374202ecd9702d236f200bc435002d016e21c801680af117c00b405588c6005a028c467002d013e2348016809b11b400b403f88de005a01cc583002d00ae2308016805310ec00b401b8b56006a00fc52d00350066273822c801b13bc819400980ca0062001c03f0012000c4a6801e8007000c0048051030a1a04056804d0072015c343806f007e01540278329001a018446992ef00ba00a439483350056016c09d40618d02220444a9175248e005c13a85132aba10ac8768035035a3b0202ec0510012013401c80570d0e01bc02a804f0eda4bbc1d083030051016e949918901ce01e2028c00900060e6400685cf009a00e402b868700de0154027868100c21c9c0ea821711ae0e841d383ab0752492402d8029066a03ec9bb832d112a09d444788a7046e1834a7a86d3011e267a01cc0af007d002601c8003001a01c4037803f001202bc02b80510172013c02e80771251017601c8003001a0144038803f015e015c03780b9009e0bd410d8009009a428c33984b512ca00ac02e80170a263b4419884d10832030c04e94870bee09d437d829480bb35d4113868320960182028c03f015e015c01c8003001a01c410d804d00de0144339802901a208e40274051803e000c0068039227a00a201cc0050071000e31e80570c5e000a026c06f007e0024026400380de00fc004867d0be21b34030808702ce190402e8117003e1b042ea805100062824059860b111a223c44a88a9259a459ca7a86d304ea128c27d82eb09a213343008ddf0116349c7818c3f1439022e01e9417051a07f43db40038baa002481f84030946000c89f916680a301842ea8017007e01bc2188051027640fc2968e090b1e15a4251924b09f6119423385c31f8634b2028c05100c1017634189ef00b9021e366806f007e0024002813500be022c2fd841d010d022ea75808780ba1b046b840859caa39246eb8df71cb6393203dc091046101e60d5868104664be4052400d801a2b0a03bc00d011901c60068a3a80a300340284061801a2b2a02fc00d285501760068c4080b700344a14057801a2b52027c00d14f901360068ad880730034529402b801a2a7a014c00d14d1007e0068ad0802316a400d400f866a01ea006c00f003e190400b80110b0e08d406688c3112222f4433881d143a522c317828b0052015c006812b00ba006c20b8343064a1bf419385470096106c11187ef04b60a744a489392a0e24ca008c00f003e190411a80cd117639b445e8895143a522c042862f0022015c4de84171396270c07d89c4803f004400689c1007201bc00f800f0052015c006871f025616145da8eed042622f446188c710ce22543d3883b256a1bec37e832114ea151c49a80d908322afc0388ac125ba1b3c4a5401f80de01540074011801e015c3a48011046a2874042863d2916007c37586110f2615c434d94f2803f003c0088641046a033445d8e6d11861e9c44888bd112a005c0428a1d291618f431780570036105c00f8aa1153203ec54d401f8036160402b8529003e2b4c3548ad6803f015c360806f001e0a2c02d857b158e483434392f525ba391417581db005500460078011001a2534552401180ae0034562801f0022013402f871f062222ec73688bd112a003c0068ac121720e8418180fb15790136027800e8073015c0068ac4805716f46db401f817e003e037801b00ae007c015800e803f003c02680b9001e190400b862f00723d6c4618891117a225431e801b00b6007c51a8a370d164f942968a2c80b73d6c4618891117a22545648acf0d164f942968a9c803f016c53b8911003d016e7ad88c30f4e2c7c17a92f5158d00e6007863d00ae00e402683110172230c3d3862f15a628f45668ad7130629fa026c91b002100e602b800f003600ae2ef863d00f1003e0378039001e00ac014800d13322982015c00f005600a40068057000a0c4445e88c314662b1440e87a70686006c1908403015e01dc05c8ac1157a2c7c53a400f80560034092800f009a29d40f487911425013600680290072015c0028ac51dda28cc0158125118e20ec0268017001e22ec4378127066a016c2c78a9700c2021c09e8d9513da01dc00d4087801a2a5c294833506ae3bb445d886f0e3e059c0cc87d103a22af44f68f6f0d5e15542ac82f3058e0eac2d7829e80c3003454b8eed1186224438f80731e06063c3e88abd13da1a2c11280cf157d016e0068a3300b609bc1388f032725016e006819d281a068409e8a9703a236546ac89ed0c6a2b02026c00d010e165c84995b303a2191453a8d591581003e0068a61009a003c021c0870b2e56ca01cc06f0056160400b8039001a56dc007804314c2021c2b980052a9a0bf450b8200808700ac2bb800d00b62a5a01cc581002e00ac01c80870ae600343a480b700b6068201cc581002e00acadb800f0b02005c2bb800d152e4e9c530402b801a00ac2c289c0805700a4006800522fe015c4cc8aa5158a270438f8eed146629845da92b511861bec37e87a7015e1ea45608419047a2afc0a98ed11aae29d2014c005001a292c02b80050c5e18f401485df083a) (ReplayFast.packedGroup 6 0x38c40138e9329221ff46a4809500b2130c2658035036638e41fc840b09c2129c007807b0d6e399437c40238006006400a859322023abc01980e91c8238e412b820b06ce0b248298d97037e387a00ac0030c6e38f401190b1002a343401f8e2700e24d1200ac0030026008c74b8269000209bc6e8804b06ae005422c845701aa226c01881650bb10056001802321623a5c00c9135002a1d6c04180810c7e01147ec805b1c4e390401b8665013223dc0a88ea68097000c0118e970032190c0418081008a016c720804b268a389c31f8057006d012e001804500b63904169899f0ff63ad402e80d5019607ec03390b11c72006431f91351f5a1d6c71383fd009600dc17d866b020e23da02ec01900221164a67854902aa06c40a58d9680b713dc3644057803242c402b898d08ad015e0018e1d2269011600190b10032032406980d708b211547f0863f226a1044713875b0cd61b04720803780420d3a011c0031c7a0064718804f0056343471382711c22008c31f826904de130c0008dd11c72011402b8b69006e387c17482e11c82381437c8609113d015e0018e311c7a013c68680190c7e09a41378dd10056389c2618e39008a034c1ff800103f63a4c1388e1100a60d5c02b8dbd00b6059439b95a3018d016e07580011b2e17640da82e905da390202bc00103f601a40c581911b2e17646b5810905d2011c1428e410fee1bb2022c003002638f40278d0d1d2e0064022835700ae062c04985d880af000c009804506ae138471e804f1a1a09c47088001058a3a5c0088dbd01d6015c6cb85d90a9e445c1e981cd1b65015e00984e100d20044361806b1c3d011600980031c7a013c686802b1c4e09c4708800100a63a5c00c8b690ff63ad401b8e1f008a36f4a538d970d861ce419a80c6808b00440c581911b2e35ac2a78148806f0ffc162803701d636f40c581911b2e06946b540379e1e3d4c2708b7305ba06dc6cb818b1b79008e0018e3d009e343474b864304e255ec6a48e1100d200641378dd100c209a400082c503f61a4ca04899f0dda016c72086c10c96008c17182e91c0a387c0ff83a51001008e009835700020b14364889b1c7e387c2ec81c303161f341eb8dbc8033001400889b3003204d48ec8d6a8033000c01180192775008e0098003003238f40f892bf0f12430c3ab873508b238c4027802b1a1a025c71340198026000c0088005003235ac01181f1257e430c046845901c638c2011c06f003235ac00880050046004c00194f7136648d4003863f0c6e45fc50a89290251008e692806e8037039437840198006001402e8753003218fc31b90b1099e13343398121260d00660028e3100d20174713802723323adc01193ad04de09c46a482691b7a365c06d8dd100c238440228001036a0b14349805b0145004600281670032027c00893a500be00dc00d8eaf00ae01769b38d8900061d4c2fd80b08037004400c93a502ce04cc00d40378006430c01b401180060044861806e802301746de81c702ce4e440af811f0021017604f8005003234340b3817b02ea506c71e8d6b017a009c2b0836301aa49c422940378026001400c8d0d02ce07c409a8dbd02ea35aa00cc005003200dc02e8d6b02ce04d201bc003006e07e40018647000600140b38037004635ac9c88db3021646642ce931d1a92001c1ab864300824914a7b863704d209bc5069499000237447188017055a54aa01bc005003236f40b38e3d02e205dc6cb8d6b0047044c9ae4019800600641ab81670c8e51748cc826904e237446a480010e96384200cc00301f2059c00c90c30c8e4b24a2e93ad233202244f58d971ba235ac01180371c4e01940848e3f03820294718863708ad02961fd84e704d209c40008e112af607ec16282aa8033000c0b393d70006059c07c8019006e191c0444019803209a400040198026000c0fa8d97003238f40b68d6b0c8e017a00cc01303ea365c0b3934f0392387c1ae82d126d203e490d91e51b66043471f81b11d3e389c0528dd104d643fcabd8489003238c2052c35d055a354c1fc83fb0ff638c475a848908a615240a640559b7633bc02a8db8809b0774001400da186000a005c00b001a359c0268d6a81431c9c3948a98813f191c00140778c7e000a009c06f000601dc009409d99c601446b44091a68a4ffc0488e18812707241e94091809a387a047c08f0122345c01f8e4c812300ac02a8d18811f392468a804f1c8d023631b80028117190c00140879a1e38a402a8e3280f300746b3405f9b2e38f40b981711a1a3adc6de40579c4e343402a8e30803f007c00840439a2638b402a8e36802718fc009401d99c601546b44013802616343238637000a010c3c883d5026a00746b380571ad616ec9ff8d6f217e35546b484e7037201a402a8ce31e0609c413782691a5e358c6ad8a570001015e02b804d1ad22834671401d800a04d402186370c8e004c2c693451ad2017c6b5805119c609c44f58e9f0bda007202fc6471d26010c0028135002616341ea85bb1d0e131c2628d6f1aaa338c697832901be06e4402809f02fe3542021c00500f207a402f8643000a01e40f4805f000e18dca4c80430f222854a7b808707420e541f782eb0da6229c440808b0c7e45fa045c02123d1021e002807903d2017c31b9499008653dc0039245142a1c9c3b688d311aa)) (q (ReplayFast.packedGroup 6 0xdc010917f003a4664138826f04d2005400040178016027400d8078802b000c1ab8d631a5e1d2c6ad400780e621ec07284c700a9000e04580090006001c0dd938d003d001e0048007006a01ba003c003001207140b1816101a600bc08e800700fe0972003c00302c603540b092970182001c00a81a700c100560018161252e058c06a80c1034e001403b8a6d04e5001e0128009000600540c7931c800701bc0468007001a002401a80370006005c506845900be02446824017801200d400280170006001c0068037006600e401e80e31a12386c01d804900d61b946dd403d800a002401a81350006216413d804900d500e60198017000e00240068035006e000c0028d931b1e038c024806b10b100ce0048035000a005c03e949900064914003800d006e00f40008039006618246c78d9d00be022c7f24039801200d401b80030072364a01ed199000a3994130826502b20ad4a544039a332386c6a38049008201ac6dd8169036a0ee2019d49901c600a430481691ef6009a00bc007000a002401a8135001a00dc0018d651a9e017c024845900d635a46aa81b5002e4664137827104d234bc0458d5b1ac600040708fe503f60bb46b84017800a002401a8135000e3594001804900d63554006803700be11646b48d4f013a01e467191c3001e03944d988c5098e35bc4028553004e2a644f1810f002e0b5a003c005001200d409a800d006e000c0038d4f0066338c00580050006002401a8007026a00dc0068d4f0066338c6b48079013a003c2dd84c71ade470c6aa887b0aa6139c4d988c5004e278c152810e80674664697826f04e209a46ad8d632a820002003d24500fa0e9c0034009801201bc01985c48057014c02b89d8801301bc01980090a16170200dc4c7001d002600d809f00ee02340458005007249540068459008a00f401f8009033a08240254009807e01dc04f8045007a0194385800d02ce0234137819104d2000400484bd020900260158d671b9a3644715810903f6011c2a681c10012005c54c403f80ee027c022803d02ce364c71a854d038200fc1378081032209a46e78d69000207ec023810900120fe421785431c4900fe03b8005033a342401f82091c4900f60f0800d007a016c749804b1a1200fc712404b8056013c683404583c2003404f80771c8638cc0258045007a016c7498086808b01a404f808d1b3207042a98a99002e0112025c09f00ee001475b8209010d01166cc8167033a35b4137826902124e246e980010faa07ec0238284807300e4037401b80360096006806e8037009400d80398066170200dc10100d6023404f808b24aa018c0258075000a006c0c0804526b20e9c01c80f713c5006e04f808b0202495403180330232023422c865b009601d4038801b0e1a01dc002805900ba47941c98e6500da3a1ca4890bb04e501b6046809f0116012c047826f00d901d602c87dc80e3027c045804d24a901b6042806d1ca200ac725406d800a04d450a8d648027000c0374007802604fa001c007000501ae0098f2080cf004c0364065a65a000a031c8ff0005018600985d280bf004c44d405d80263a4202dd53500050166009903680af4f5c001404b9d2e000a024c013268d0116009935a807b004c75540378b2a000a01ac599000500ce3c4800280631ce40014027802629ba012c01303e1008e0098b3680371d5c001401980262ef200ac11b0005004600987f4801f000c3238003001e009400c400f801e09bc00180230022003c00c80150b2600143aa86370c7e116400d402384da003a008c0130006135c0078019002a164c0028e110022387c44d87330efe18fc31b826f115a006e013949100924fb2008c023003600041628067002a0064008803104aa092c3d7882f1b2e063c0c4818d1a1a35acaad8dbc8063005400c81bf036e365c0c68dbc8047005400c817d01d6065c6de401b84c6003e00186430006004c00c80150b26003c1218031006609cc31b863f0036535422c93451c82032c06b80c50069006e0018013001e090c01980151ba2343401e8273003638e400c85991c620ffc0118dbd031a064c07f8d971ad655cc0d28e1e806709c4019403581aa389c18f80370cea0c52019c003002a00640c78d97032a35ac0848dd1008e065c6de81b5003638e400781fb00ce164c70882c501d618dc8a88e312202115c7208e6307f20aaa018c003003638e46e8800f03f6006400a85930e661dfc31b88ad1c6200c40c78195032e09c46cb8d6b1b7a38440da8047021203ac16291508063000c00987330efe006400a85930c6e22b400d8dd1001e090c2cc8d0d04e600f40118dbd01fe29e40f940239a1a38e4718801101ca01d43d7883d23d9006e001800f0486006400a85930022026c75780230e661dfc96780311a1a09cc0138207098636f400d8d488063000c00c80150b263abc7188011031e06540cb82711b2e35ac6de8e11021203ac1628e3f09ce154c12440238006006400a85931d5e38c46e8800f03f6090c04680231c2209cc0c781971b2e36f40da80eb05da3904360945f0f2e192c70f95671c09008e0018013003200542c98eaf1c6200441388d0d004e130c6a4839120220a2c3d788b31e3e1bb4720400f800209a40018dd1002a004468680630eaa1d4c13386370c7e38440be94170f5e1ec441e87bd0046) (q (ReplayFast.packedGroup 4 0x413182671ae2338c6b18d5b0022002c1648d2f003601e404e82931e66003c00c84c5000d005e92294a9142a45fca4c94f70142008400f4011801a002401b801719c5000600a8005001201bc01a8003026a0074006803109fe01dc0468037000240c4139801101ea116446d80228003000400a8005001201bc01a8135003a01dc046800d006e0094139801100c2116400d80271a2638dc6b88051248a0b2c8bf4027800a00240378035000604d403b808d001a00dc1ab8a1505a601e46978ce31ab6027474980dd1e26003c02d806710b1009600a8005001201bc01a8003026a0074006803109fe01dc0468037217600b408a802380f228540214015800a00240378035026a00740468037233209c4137826900020054a548a1503c9007e8f485cd10fe220444588a70c164bb40148026803301bc046802300ee0034004857300322c6c58388f5162d00660378077011a0034004803724322fe461b801f0031008e037800d001200dc0028023169a2b8c5a1801f85ea00a4707401d809a01ba003c06f000602340048037001a282400d80770652001401a8135006213fc6b38d691d2601a400e8ce3013a003c03384c7000e142c28d8d6f1aaa201469784e703720e4405191c30582408c3ee91fa803b3a1c015401b800a002401a813500ee) (ReplayFast.packedGroup 1 0x9808b003a01bc001808d0062000436089651fca1b2412b8fa480030014004806f006e00d4006808d00ee007400b8135002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34179 : (runProg 6 (evenMask 217) (s34179,get4 s34179 0) p34179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h106 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),Z4870,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1674 1),Z5811,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2602 116),(R (R Z7644 u28 28) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u84 Z181 84),Z3776,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1056,(R (R Z4993 u14 14) u78 78),Z1056,Z1056⟩,⟨Z1849,(R (R Z6194 u28 28) u92 92),Z1849,Z1849⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z4057 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),Z5254,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z6819 u28 28) u92 92),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z571 u28 28),Z4509,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u93 Z1481 93),(R Z5486 u45 45),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u42 Z2256 42),(R (R Z7192 u28 28) u92 92),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z886 u20 20),Z4896,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u42 Z1732 42),(R Z5831 u45 45),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u116 Z2648 116),(R (R Z7737 u28 28) u92 92),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3824,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1103,(R (R Z5028 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1866,Z6378,Z1866,Z1866⟩,Z2846⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4089 u14 14) u45 45) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨Z2074,Z6862,Z2074,Z2074⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z598 u92 92),(R Z4670 u48 48),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1553,Z5594,Z1553,Z1553⟩,⟨(R Z2292 u106 106),Z7261,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,(R (R Z4939 u14 14) u78 78),Z915,Z915⟩,⟨Z1787,Z5864,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z7762 u28 28) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R (R Z5044 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u102 Z1954 102),(R (R Z6542 u28 28) u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2872⟩,⟨⟨Z500,(R (R Z4112 u14 14) u78 78),Z500,Z500⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5387,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6972 u28 28) u92 92),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z723 7),(R (R Z4745 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1588,Z5674,Z1588,Z1588⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R (R Z7450 u28 28) u92 92) u111 111),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3376⟩⟩,⟨⟨⟨Z88,Z3692,Z88,Z88⟩,⟨(R u84 Z999 84),(R (R Z4960 u14 14) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1820,Z6002,Z1820,Z1820⟩,⟨Z2761,Z7823,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),(R Z3947 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5203,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),(R (R Z6721 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z2911 116)⟩,⟨⟨Z543,(R Z4343 u48 48),Z543,Z543⟩,⟨(R Z1363 u28 28),Z5442,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2224,(R (R Z7108 u28 28) u92 92),Z2224,Z2224⟩,(R u126 Z3206 126)⟩,⟨⟨Z791,Z4800,Z791,Z791⟩,⟨Z1634,Z5704,Z1634,Z1634⟩,⟨(R u121 Z2541 121),Z7557,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4874,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5816,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R (R Z7651 u28 28) u92 92),Z2632,Z2632⟩⟩,⟨⟨Z189,Z3783,Z189,Z189⟩,⟨Z1072,(R (R Z4997 u14 14) u78 78),Z1072,Z1072⟩,⟨Z1853,Z6218,Z1853,Z1853⟩,Z2828⟩,⟨⟨(R u1 Z389 1),(R (R Z4061 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,(R (R Z5285 u45 45) u48 48),Z1217,Z1217⟩,⟨(R u102 Z2057 102),(R (R Z6841 u28 28) u92 92),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u121 Z2955 121)⟩,⟨⟨Z576,Z4602,Z576,Z576⟩,⟨(R u93 Z1490 93),Z5494,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2267 u48 48),Z7227,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),(R (R Z4924 u14 14) u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1750 102),(R Z5841 u48 48),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2665,(R (R Z7744 u28 28) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u102 Z289 102),Z3828,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1112,(R (R (R Z5032 u14 14) u45 45) u78 78),Z1112,Z1112⟩,⟨(R (R Z1895 u38 38) u45 45),Z6434,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,Z2854⟩,⟨⟨(R u42 Z455 42),(R (R (R Z4094 u14 14) u48 48) u78 78),(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u57 Z1250 57),Z5322,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6873,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 Z3030 57)⟩,⟨⟨Z638,Z4683,Z638,Z638⟩,⟨Z1562,Z5619,Z1562,Z1562⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z7275 u111 111),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R (R (R Z4945 u14 14) u48 48) u78 78),Z935,Z935⟩,⟨Z1793,Z5870,Z1793,Z1793⟩,⟨(R u116 Z2713 116),Z7772,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3866,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R (R Z5048 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1966 102),(R (R (R Z6558 u28 28) u92 92) u111 111),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2876⟩,⟨⟨Z517,(R (R Z4117 u14 14) u78 78),Z517,Z517⟩,⟨Z1322,(R Z5395 u45 45),Z1322,Z1322⟩,⟨Z2189,(R (R Z6996 u28 28) u92 92),Z2189,Z2189⟩,Z3071⟩,⟨⟨(R u71 Z739 71),(R (R Z4749 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1592 93),Z5679,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2506 u110 110),(R (R Z7502 u28 28) u92 92),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4964 u14 14) u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1827,Z6026,Z1827,Z1827⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z341 7),Z3986,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5216,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6757,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2920⟩,⟨⟨Z547,Z4359,Z547,Z547⟩,⟨Z1379,Z5451,Z1379,Z1379⟩,⟨(R Z2237 u111 111),(R (R Z7130 u28 28) u92 92),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3231⟩,⟨⟨Z803,Z4812,Z803,Z803⟩,⟨Z1646,(R Z5790 u45 45),Z1646,Z1646⟩,⟨(R u121 Z2548 121),(R (R Z7589 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R Z4883 u48 48),Z859,Z859⟩,⟨(R u65 Z1701 65),(R (R Z5820 u45 45) u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2638 u52 52),(R (R Z7692 u28 28) u92 92),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R Z5001 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1857,(R (R Z6310 u28 28) u92 92),Z1857,Z1857⟩,Z2833⟩,⟨⟨(R u1 Z402 1),(R (R Z4069 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1222,(R Z5290 u45 45),Z1222,Z1222⟩,⟨Z2064,(R (R (R Z6845 u28 28) u92 92) u111 111),Z2064,Z2064⟩,(R u121 Z2962 121)⟩,⟨⟨Z583,(R (R Z4624 u45 45) u48 48),Z583,Z583⟩,⟨(R (R u93 Z1498 93) u125 125),Z5500,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2277,(R (R Z7249 u28 28) u92 92),Z2277,Z2277⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R (R (R Z4930 u14 14) u48 48) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,(R Z5852 u48 48),Z1765,Z1765⟩,⟨(R u116 Z2697 116),(R (R Z7749 u28 28) u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3833,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,(R (R (R Z5036 u14 14) u48 48) u78 78),Z1119,Z1119⟩,⟨(R u102 Z1902 102),Z6498,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2860⟩,⟨⟨(R Z487 u78 78),(R (R Z4099 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1270 121),Z5343,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6903,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z705,(R (R Z4734 u14 14) u78 78),Z705,Z705⟩,⟨(R Z1574 u29 29),Z5624,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2420,(R (R Z7356 u28 28) u92 92),Z2420,Z2420⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,(R (R Z4949 u14 14) u78 78),Z943,Z943⟩,⟨Z1808,Z5962,Z1808,Z1808⟩,⟨(R (R Z2741 u54 54) u61 61),Z7781,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z3881,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R (R Z5052 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6610,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z523,Z4231,Z523,Z523⟩,⟨(R Z1338 u92 92),Z5416,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2200,Z7045,Z2200,Z2200⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z758,Z4775,Z758,Z758⟩,⟨Z1598,(R Z5689 u48 48),Z1598,Z1598⟩,⟨(R u57 Z2515 57),(R (R Z7526 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3729,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z4983 u14 14) u45 45) u78 78),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1836,Z6086,Z1836,Z1836⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z361 71),(R Z4018 u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,Z5235,Z1191,Z1191⟩,⟨(R u71 Z2013 71),(R (R Z6796 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2924⟩,⟨⟨Z553,Z4434,Z553,Z553⟩,⟨(R Z1388 u92 92),Z5475,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2241 u111 111),(R (R Z7136 u28 28) u92 92),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3246⟩,⟨⟨(R Z807 u78 78),Z4833,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1655 u92 92),(R Z5797 u48 48),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2560,(R (R Z7593 u28 28) u92 92),Z2560,Z2560⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,Z4890,Z881,Z881⟩,⟨Z1712,(R Z5825 u45 45),Z1712,Z1712⟩,⟨(R u116 Z2644 116),(R (R Z7733 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3806,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1099 u54 54),(R (R Z5024 u14 14) u78 78),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u116 Z1861 116),(R (R Z6362 u28 28) u92 92),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2838⟩,⟨⟨(R u65 Z422 65),(R (R Z4073 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),Z5305,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z2070 102),Z6852,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z593 u92 92),(R Z4654 u48 48),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5508,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2287,(R (R Z7253 u28 28) u92 92),Z2287,Z2287⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R (R Z4934 u14 14) u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1771,Z5857,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7754 u28 28) u92 92),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3854,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1125,(R (R (R Z5040 u14 14) u48 48) u78 78),Z1125,Z1125⟩,⟨Z1914,Z6518,Z1914,Z1914⟩,Z2865⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4105 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1277 121),Z5354,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2138 42),(R (R Z6936 u28 28) u92 92),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z714 7),(R (R Z4739 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1583 93),Z5639,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2497,(R (R Z7445 u28 28) u92 92),Z2497,Z2497⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R (R Z4954 u14 14) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1816,Z5986,Z1816,Z1816⟩,⟨Z2752,Z7799,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z333 71),Z3886,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R (R Z5056 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z6658,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z535,(R Z4283 u45 45),Z535,Z535⟩,⟨Z1352,Z5437,Z1352,Z1352⟩,⟨Z2213,(R Z7079 u111 111),Z2213,Z2213⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4782,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5699,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z7545,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3427⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3756,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1044 u29 29),(R (R Z4987 u14 14) u78 78),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1845,(R (R Z6130 u28 28) u92 92),Z1845,Z1845⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u71 Z365 71),Z4046,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1202,Z5246,Z1202,Z1202⟩,⟨(R Z2024 u111 111),Z6802,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z2945 57)⟩,⟨⟨Z561,Z4490,Z561,Z561⟩,⟨(R Z1392 u92 92),Z5480,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u42 Z2246 42),(R Z7155 u111 111),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z811,Z4845,Z811,Z811⟩,⟨Z1659,Z5806,Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7611,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4871,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),Z5812,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2611,(R (R Z7645 u28 28) u92 92),Z2611,Z2611⟩⟩,⟨⟨(R u84 Z184 84),Z3778,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1058 93),(R (R (R Z4994 u14 14) u45 45) u78 78),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u116 Z1850 116),Z6202,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2825⟩,⟨⟨(R u71 Z370 71),(R (R Z4058 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,Z5257,Z1212,Z1212⟩,⟨(R Z2053 u38 38),(R (R Z6829 u28 28) u92 92),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z572 u28 28),Z4510,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u93 Z1484 93),(R Z5488 u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u42 Z2257 42),Z7203,(R u42 Z2257 42),(R u42 Z2257 42)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),Z4897,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1735 u38 38),(R Z5833 u45 45),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2649 116),(R (R Z7740 u28 28) u92 92),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3825,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1105,(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),Z1105,Z1105⟩,⟨Z1871,Z6386,Z1871,Z1871⟩,Z2848⟩,⟨⟨Z436,(R (R (R Z4091 u14 14) u45 45) u78 78),Z436,Z436⟩,⟨(R u57 Z1239 57),Z5315,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,Z6864,Z2076,Z2076⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4674,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1558,Z5596,Z1558,Z1558⟩,⟨(R Z2294 u106 106),(R Z7262 u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R Z4940 u14 14) u78 78),Z917,Z917⟩,⟨Z1788,Z5866,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R (R Z7763 u28 28) u92 92) u111 111),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3862,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R (R Z5045 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1957 102),(R (R Z6546 u28 28) u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2873⟩,⟨⟨Z503,(R (R Z4113 u14 14) u78 78),Z503,Z503⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5389,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2151 42),(R (R Z6982 u28 28) u92 92),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z725 7),(R (R Z4746 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1589,Z5676,Z1589,Z1589⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z7452 u28 28) u92 92),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3694,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4961 u14 14) u78 78),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨Z2764,(R Z7834 u111 111),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3974 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5207,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),(R (R Z6738 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2914⟩,⟨⟨Z544,Z4346,Z544,Z544⟩,⟨(R Z1364 u28 28),(R Z5447 u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2225,(R (R Z7118 u28 28) u92 92),Z2225,Z2225⟩,(R u126 Z3208 126)⟩,⟨⟨Z794,Z4804,Z794,Z794⟩,⟨Z1635,Z5706,Z1635,Z1635⟩,⟨(R u121 Z2542 121),(R (R Z7568 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3530,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),Z4875,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R (R Z5817 u45 45) u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),(R (R Z7688 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z194,Z3784,Z194,Z194⟩,⟨Z1076,(R (R Z4998 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u116 Z1854 116),(R (R Z6254 u28 28) u92 92),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2829⟩,⟨⟨(R u1 Z392 1),(R (R Z4062 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R Z5286 u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2058 102),(R (R Z6842 u28 28) u92 92),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u121 Z2956 121)⟩,⟨⟨Z577,Z4610,Z577,Z577⟩,⟨(R (R u93 Z1495 93) u125 125),Z5495,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2273,(R (R Z7228 u28 28) u92 92),Z2273,Z2273⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z894 84),(R (R Z4925 u14 14) u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1751 102),(R Z5844 u48 48),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2693 116),(R (R (R Z7745 u28 28) u92 92) u111 111),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u102 Z292 102),Z3829,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1114,(R (R (R Z5033 u14 14) u45 45) u78 78),Z1114,Z1114⟩,⟨(R u102 Z1898 102),(R (R Z6454 u28 28) u92 92),(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z2855⟩,⟨⟨(R u42 Z456 42),(R (R (R Z4095 u14 14) u48 48) u78 78),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u57 Z1251 57),Z5324,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6874,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u93 Z641 93),Z4690,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1563,Z5620,Z1563,Z1563⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7283,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R (R Z4946 u14 14) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1796,Z5871,Z1796,Z1796⟩,⟨Z2719,Z7775,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z326 71),Z3868,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z5049 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1969 102),(R (R Z6566 u28 28) u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2877⟩,⟨⟨Z518,(R (R Z4120 u14 14) u78 78),Z518,Z518⟩,⟨Z1331,Z5409,Z1331,Z1331⟩,⟨Z2194,(R (R Z6997 u28 28) u92 92),Z2194,Z2194⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z742 71),(R (R Z4750 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1594 93),(R (R Z5680 u45 45) u48 48),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2507,(R (R Z7512 u28 28) u92 92),Z2507,Z2507⟩,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4965 u14 14) u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1829,Z6046,Z1829,Z1829⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z342 7),Z3990,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5217,Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6760,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u116 Z2921 116)⟩,⟨⟨Z548,Z4367,Z548,Z548⟩,⟨Z1381,Z5453,Z1381,Z1381⟩,⟨(R Z2238 u111 111),(R (R Z7132 u28 28) u92 92),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z804,Z4826,Z804,Z804⟩,⟨Z1652,(R Z5794 u45 45),Z1652,Z1652⟩,⟨(R u121 Z2550 121),(R (R Z7590 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z4887 u48 48),Z864,Z864⟩,⟨(R u65 Z1703 65),(R (R Z5821 u45 45) u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2640 116),(R (R Z7693 u28 28) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3801,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R (R Z5021 u14 14) u45 45) u78 78),Z1088,Z1088⟩,⟨(R u116 Z1858 116),Z6318,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2834⟩,⟨⟨(R u65 Z415 65),(R (R Z4070 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,Z5299,Z1223,Z1223⟩,⟨(R u102 Z2067 102),(R (R Z6847 u28 28) u92 92),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u121 Z2963 121)⟩,⟨⟨Z585,(R Z4627 u45 45),Z585,Z585⟩,⟨(R (R u93 Z1499 93) u125 125),Z5502,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2278,(R (R Z7250 u28 28) u92 92),Z2278,Z2278⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R (R Z4931 u14 14) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1767,Z5854,Z1767,Z1767⟩,⟨(R u116 Z2698 116),(R (R Z7750 u28 28) u92 92),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3835,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1121,(R (R (R Z5037 u14 14) u48 48) u78 78),Z1121,Z1121⟩,⟨(R u102 Z1903 102),Z6502,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2862⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4101 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1271 121),Z5347,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6905,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z707 7),(R (R Z4735 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1580 93),(R (R Z5625 u45 45) u48 48),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z7357 u28 28) u92 92),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R (R Z4950 u14 14) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1813,Z5974,Z1813,Z1813⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7791 u111 111),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R (R Z5053 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6614,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z525,Z4239,Z525,Z525⟩,⟨Z1339,Z5431,Z1339,Z1339⟩,⟨Z2207,(R Z7050 u111 111),Z2207,Z2207⟩,(R u116 Z3105 116)⟩,⟨⟨Z764,(R Z4776 u45 45),Z764,Z764⟩,⟨Z1604,(R Z5691 u48 48),Z1604,Z1604⟩,⟨(R u57 Z2516 57),(R (R Z7527 u28 28) u92 92),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3422⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z4984 u14 14) u48 48) u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1839 u52 52),Z6114,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u71 Z362 71),Z4030,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,Z5243,Z1196,Z1196⟩,⟨(R u71 Z2016 71),Z6798,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2928⟩,⟨⟨Z555,Z4477,Z555,Z555⟩,⟨(R Z1389 u92 92),Z5476,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2242,Z7147,Z2242,Z2242⟩,Z3255⟩,⟨⟨(R Z808 u78 78),Z4836,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1656,(R Z5798 u48 48),Z1656,Z1656⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z7594 u28 28) u92 92) u111 111),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z4891,Z882,Z882⟩,⟨(R u42 Z1714 42),(R Z5826 u45 45),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u116 Z2645 116),(R (R Z7734 u28 28) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3809,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5025 u14 14) u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1862,Z6366,Z1862,Z1862⟩,Z2839⟩,⟨⟨(R u65 Z424 65),(R (R Z4074 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),Z5306,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u102 Z2071 102),Z6856,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z595 u92 92),(R Z4661 u48 48),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u126 Z1539 126),Z5589,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2289 u106 106),(R (R (R Z7254 u28 28) u92 92) u111 111),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R (R Z4935 u14 14) u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,Z5858,Z1773,Z1773⟩,⟨(R u116 Z2704 116),(R (R Z7758 u28 28) u92 92),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3858,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1126,(R (R (R Z5041 u14 14) u48 48) u78 78),Z1126,Z1126⟩,⟨Z1923,Z6530,Z1923,Z1923⟩,Z2866⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4107 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5358,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z6949 u28 28) u92 92),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z716 7),(R (R Z4742 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,Z5641,Z1584,Z1584⟩,⟨Z2498,(R (R Z7446 u28 28) u92 92),Z2498,Z2498⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R (R Z4957 u14 14) u78 78),Z958,Z958⟩,⟨Z1817,(R (R Z5990 u28 28) u92 92),Z1817,Z1817⟩,⟨Z2755,Z7808,Z2755,Z2755⟩⟩,⟨⟨Z334,Z3895,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5193,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),Z6674,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u116 Z2905 116)⟩,⟨⟨Z538,Z4322,Z538,Z538⟩,⟨Z1355,Z5438,Z1355,Z1355⟩,⟨Z2217,(R (R Z7085 u28 28) u92 92),Z2217,Z2217⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4783,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5701,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2525 57),Z7547,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3430⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3757,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1046,(R (R Z4988 u14 14) u78 78),Z1046,Z1046⟩,⟨Z1846,Z6154,Z1846,Z1846⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z366 71),Z4047,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),Z5249,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2030,Z6805,Z2030,Z2030⟩,(R u57 Z2946 57)⟩,⟨⟨Z564,Z4494,Z564,Z564⟩,⟨Z1393,(R (R Z5481 u45 45) u48 48),Z1393,Z1393⟩,⟨Z2250,(R Z7160 u111 111),Z2250,Z2250⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u1 Z814 1),Z4847,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5807,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2589 116),Z7617,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4872,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5813,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R (R Z7647 u28 28) u92 92),Z2613,Z2613⟩⟩,⟨⟨(R u84 Z186 84),Z3780,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1064 93),(R (R (R Z4995 u14 14) u48 48) u78 78),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1851,Z6206,Z1851,Z1851⟩,Z2826⟩,⟨⟨Z386,(R (R Z4059 u14 14) u78 78),Z386,Z386⟩,⟨(R u84 Z1213 84),Z5283,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z6839 u28 28) u92 92),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u121 Z2952 121)⟩,⟨⟨Z573,Z4511,Z573,Z573⟩,⟨(R u93 Z1485 93),(R Z5489 u48 48),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u42 Z2258 42),Z7204,(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),(R (R Z4921 u14 14) u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1739 102),(R Z5835 u45 45),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2651,(R (R Z7741 u28 28) u92 92),Z2651,Z2651⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3826,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1108,(R (R (R Z5030 u14 14) u45 45) u78 78),Z1108,Z1108⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z6410 u28 28) u92 92),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,Z2850⟩,⟨⟨Z440,(R (R (R Z4092 u14 14) u45 45) u78 78),Z440,Z440⟩,⟨(R u57 Z1244 57),Z5318,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2081,Z6865,Z2081,Z2081⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4679,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1559,Z5597,Z1559,Z1559⟩,⟨Z2339,Z7268,Z2339,Z2339⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,(R (R Z4943 u14 14) u78 78),Z928,Z928⟩,⟨Z1790,Z5868,Z1790,Z1790⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z7765 u28 28) u92 92),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3863,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z5046 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1962 102),(R (R Z6550 u28 28) u92 92),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2874⟩,⟨⟨Z514,(R (R Z4114 u14 14) u78 78),Z514,Z514⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5390 u45 45) u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z6993 u28 28) u92 92),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z733 71),(R (R Z4747 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1590 93),Z5677,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z7491 u28 28) u92 92),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z4962 u14 14) u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1823,Z6014,Z1823,Z1823⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z339 7),(R (R Z3975 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5210,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),(R Z6745 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z2916 116)⟩,⟨⟨Z545,Z4350,Z545,Z545⟩,⟨(R Z1365 u28 28),Z5449,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2230,(R (R Z7128 u28 28) u92 92),Z2230,Z2230⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z801,Z4807,Z801,Z801⟩,⟨Z1640,Z5707,Z1640,Z1640⟩,⟨(R u121 Z2544 121),(R (R Z7578 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z4876 u45 45) u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R (R Z5818 u45 45) u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),(R (R Z7689 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R Z4999 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1855,Z6294,Z1855,Z1855⟩,Z2830⟩,⟨⟨(R u1 Z398 1),(R (R Z4063 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R Z5287 u45 45),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2059 102),(R (R Z6843 u28 28) u92 92),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u121 Z2957 121)⟩,⟨⟨Z579,Z4614,Z579,Z579⟩,⟨(R (R u93 Z1496 93) u125 125),Z5496,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2274,(R (R Z7238 u28 28) u92 92),Z2274,Z2274⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z895,(R (R Z4928 u14 14) u78 78),Z895,Z895⟩,⟨(R u102 Z1757 102),(R Z5846 u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2695 116),(R (R Z7747 u28 28) u92 92),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z294 u78 78),Z3830,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1116,(R (R (R Z5034 u14 14) u45 45) u78 78),Z1116,Z1116⟩,⟨(R u102 Z1899 102),Z6478,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2856⟩,⟨⟨Z469,(R (R (R Z4096 u14 14) u48 48) u78 78),Z469,Z469⟩,⟨(R u121 Z1265 121),Z5326,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z6880,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u93 Z644 93),Z4691,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1571,Z5622,Z1571,Z1571⟩,⟨(R (R Z2347 u111 111) u125 125),(R (R Z7322 u28 28) u92 92),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R (R Z4947 u14 14) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1799,Z5872,Z1799,Z1799⟩,⟨Z2735,Z7778,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),Z3875,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R (R Z5050 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6570,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z2878⟩,⟨⟨Z519,Z4206,Z519,Z519⟩,⟨(R Z1336 u92 92),Z5411,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2196,(R (R Z7000 u28 28) u92 92),Z2196,Z2196⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z745 71),Z4769,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1595 93),(R Z5685 u45 45),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2509 57),(R (R Z7523 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4979 u14 14) u78 78),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1831,(R (R Z6062 u28 28) u92 92),Z1831,Z1831⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z343 7),Z4003,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1184,Z5219,Z1184,Z1184⟩,⟨(R u71 Z2007 71),(R (R Z6769 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u116 Z2922 116)⟩,⟨⟨Z550,Z4421,Z550,Z550⟩,⟨Z1384,(R Z5473 u45 45),Z1384,Z1384⟩,⟨Z2239,(R (R Z7133 u28 28) u92 92),Z2239,Z2239⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z805 u78 78),Z4829,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1653 u92 92),(R Z5795 u45 45),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u121 Z2551 121),(R (R Z7591 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,(R Z4888 u48 48),Z869,Z869⟩,⟨(R u65 Z1704 65),(R Z5823 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2642 116),(R (R Z7696 u28 28) u92 92),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3803,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z5022 u14 14) u48 48) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1859,Z6334,Z1859,Z1859⟩,Z2836⟩,⟨⟨(R u65 Z418 65),(R (R Z4071 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,Z5301,Z1224,Z1224⟩,⟨(R u102 Z2068 102),Z6848,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z587,(R Z4641 u45 45),Z587,Z587⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5505,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2285,(R (R Z7251 u28 28) u92 92),Z2285,Z2285⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R (R Z4932 u14 14) u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1768,Z5855,Z1768,Z1768⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R (R Z7751 u28 28) u92 92) u111 111),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3837,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1123,(R (R (R Z5038 u14 14) u48 48) u78 78),Z1123,Z1123⟩,⟨(R u102 Z1905 102),Z6506,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2863⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z4102 u14 14) u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5350,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2128 121),Z6906,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z710 7),(R (R Z4736 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1581 93),(R Z5626 u45 45),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z7413 u28 28) u92 92),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R (R Z4951 u14 14) u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1814,Z5978,Z1814,Z1814⟩,⟨(R (R Z2744 u54 54) u61 61),Z7793,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R (R Z5054 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6626,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z526,Z4266,Z526,Z526⟩,⟨(R Z1340 u92 92),Z5434,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2210,(R (R Z7072 u28 28) u92 92),Z2210,Z2210⟩,(R u116 Z3114 116)⟩,⟨⟨Z775,Z4779,Z775,Z775⟩,⟨Z1606,(R Z5692 u48 48),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R (R Z7530 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3424⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3752,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,(R (R Z4985 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1842 u52 52),Z6118,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z363 71),Z4038,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z5244,Z1197,Z1197⟩,⟨(R u71 Z2019 71),Z6799,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z557,(R Z4485 u48 48),Z557,Z557⟩,⟨(R Z1390 u92 92),Z5478,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u42 Z2244 42),(R Z7149 u111 111),(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z809,Z4840,Z809,Z809⟩,⟨(R Z1657 u92 92),(R Z5800 u48 48),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7596 u28 28) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,Z4894,Z884,Z884⟩,⟨(R u42 Z1720 42),(R Z5827 u45 45),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u116 Z2646 116),(R (R Z7735 u28 28) u92 92),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z247,Z3818,Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5026 u14 14) u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u116 Z1863 116),Z6370,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2840⟩,⟨⟨(R u65 Z427 65),(R (R Z4075 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,Z5309,Z1228,Z1228⟩,⟨(R u102 Z2072 102),Z6858,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3018⟩,⟨⟨(R Z596 u92 92),(R Z4665 u48 48),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u126 Z1541 126),(R Z5590 u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2290 u106 106),(R (R Z7256 u28 28) u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,(R (R Z4936 u14 14) u78 78),Z908,Z908⟩,⟨Z1779,Z5860,Z1779,Z1779⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z7759 u28 28) u92 92),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3859,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1127,(R (R Z5042 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u102 Z1951 102),(R (R Z6534 u28 28) u92 92),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2868⟩,⟨⟨Z493,(R (R Z4108 u14 14) u78 78),Z493,Z493⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5362,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z6961 u28 28) u92 92),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4743 u14 14) u45 45) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1585,Z5642,Z1585,Z1585⟩,⟨Z2499,(R (R Z7448 u28 28) u92 92),Z2499,Z2499⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R (R (R Z4958 u14 14) u45 45) u78 78),Z969,Z969⟩,⟨Z1818,Z5994,Z1818,Z1818⟩,⟨Z2757,(R Z7812 u111 111),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z335 7),Z3915,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5196,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),(R Z6690 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u116 Z2909 116)⟩,⟨⟨Z540,Z4334,Z540,Z540⟩,⟨Z1358,Z5440,Z1358,Z1358⟩,⟨Z2219,(R Z7092 u111 111),Z2219,Z2219⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z783 u48 48),Z4794,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5702,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z7548,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3437⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3763,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1051 93),(R (R Z4989 u14 14) u78 78),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u116 Z1847 116),Z6178,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u71 Z367 71),(R (R Z4055 u14 14) u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),(R Z5250 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2036,(R (R Z6808 u28 28) u92 92),Z2036,Z2036⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z569 u28 28),Z4498,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u93 Z1474 93),(R Z5482 u45 45),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2251,(R Z7164 u111 111),Z2251,Z2251⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u1 Z817 1),Z4848,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5809,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2590 116),Z7622,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4873,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5815,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2626,(R (R Z7648 u28 28) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u84 Z187 84),Z3782,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1067 93),(R (R Z4996 u14 14) u78 78),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u116 Z1852 116),Z6214,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2827⟩,⟨⟨Z387,(R (R Z4060 u14 14) u78 78),Z387,Z387⟩,⟨(R u84 Z1215 84),Z5284,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2055 u48 48),(R (R Z6840 u28 28) u92 92),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2953 121)⟩,⟨⟨Z574,(R Z4594 u48 48),Z574,Z574⟩,⟨(R u93 Z1487 93),(R Z5493 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2262,(R (R Z7217 u28 28) u92 92),Z2262,Z2262⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R (R Z4922 u14 14) u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1744 102),(R Z5837 u45 45),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2656,(R (R Z7743 u28 28) u92 92),Z2656,Z2656⟩⟩,⟨⟨(R u102 Z286 102),Z3827,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1110,(R (R (R Z5031 u14 14) u45 45) u78 78),Z1110,Z1110⟩,⟨(R Z1894 u38 38),Z6418,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2853⟩,⟨⟨(R u42 Z450 42),(R (R (R Z4093 u14 14) u48 48) u78 78),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u57 Z1245 57),Z5321,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,Z6868,Z2083,Z2083⟩,(R u57 Z3029 57)⟩,⟨⟨(R u93 Z637 93),Z4682,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1560,(R Z5617 u45 45),Z1560,Z1560⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7274,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,(R (R (R Z4944 u14 14) u45 45) u78 78),Z932,Z932⟩,⟨Z1791,Z5869,Z1791,Z1791⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7769,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3864,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R (R Z5047 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1963 102),(R (R Z6554 u28 28) u92 92),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2875⟩,⟨⟨Z515,(R (R Z4115 u14 14) u78 78),Z515,Z515⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5392 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z6994 u28 28) u92 92),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3069⟩,⟨⟨(R u71 Z736 71),(R (R Z4748 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1591 93),Z5678,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2504 u110 110) u111 111),Z7500,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4963 u14 14) u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1825,(R Z6018 u111 111),Z1825,Z1825⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z340 7),(R (R Z3976 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5213,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R (R Z6754 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z2917 116)⟩,⟨⟨Z546,Z4358,Z546,Z546⟩,⟨Z1378,Z5450,Z1378,Z1378⟩,⟨(R Z2236 u111 111),(R (R Z7129 u28 28) u92 92),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3211⟩,⟨⟨Z802,Z4810,Z802,Z802⟩,⟨Z1641,(R (R Z5789 u45 45) u48 48),Z1641,Z1641⟩,⟨(R u121 Z2547 121),(R (R Z7588 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4877 u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R (R Z5819 u45 45) u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),(R (R Z7690 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3787,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z5000 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u116 Z1856 116),Z6306,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2832⟩,⟨⟨(R u1 Z401 1),(R (R Z4064 u14 14) u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1221 84),(R Z5289 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2061,(R (R Z6844 u28 28) u92 92),Z2061,Z2061⟩,(R u121 Z2961 121)⟩,⟨⟨Z581,Z4618,Z581,Z581⟩,⟨(R (R u93 Z1497 93) u125 125),Z5498,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2275,(R (R Z7248 u28 28) u92 92),Z2275,Z2275⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R (R (R Z4929 u14 14) u45 45) u78 78),Z897,Z897⟩,⟨(R Z1762 u106 106),(R Z5851 u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7748 u28 28) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3832,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R (R (R Z5035 u14 14) u45 45) u78 78),Z1118,Z1118⟩,⟨(R u102 Z1900 102),(R (R Z6494 u28 28) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2859⟩,⟨⟨Z480,(R (R Z4098 u14 14) u78 78),Z480,Z480⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5340,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2123 121),(R (R Z6891 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z647 u78 78),Z4711,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1572,Z5623,Z1572,Z1572⟩,⟨Z2418,(R (R Z7355 u28 28) u92 92),Z2418,Z2418⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),(R (R Z4948 u14 14) u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1805,Z5954,Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7779 u111 111),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z3880,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R (R Z5051 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6602,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z2888⟩,⟨⟨Z522,(R Z4224 u45 45),Z522,Z522⟩,⟨(R Z1337 u92 92),Z5415,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2198,(R (R Z7043 u28 28) u92 92),Z2198,Z2198⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4772,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1597,(R Z5686 u45 45),Z1597,Z1597⟩,⟨(R u57 Z2512 57),(R (R Z7524 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4982 u14 14) u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1833,Z6074,Z1833,Z1833⟩,(R u126 Z2800 126)⟩,⟨⟨(R u7 Z344 7),Z4014,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1186,Z5221,Z1186,Z1186⟩,⟨(R u71 Z2010 71),(R (R Z6783 u28 28) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u116 Z2923 116)⟩,⟨⟨Z551,Z4423,Z551,Z551⟩,⟨Z1386,(R Z5474 u48 48),Z1386,Z1386⟩,⟨(R Z2240 u111 111),(R (R (R Z7134 u28 28) u92 92) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z806 u78 78),Z4832,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1654 u92 92),(R Z5796 u48 48),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2556,(R (R Z7592 u28 28) u92 92),Z2556,Z2556⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z4889,Z873,Z873⟩,⟨Z1706,(R Z5824 u45 45),Z1706,Z1706⟩,⟨(R u116 Z2643 116),Z7729,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3805,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5023 u14 14) u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 Z1860 116),Z6358,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2837⟩,⟨⟨(R u65 Z421 65),(R (R Z4072 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),Z5302,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u102 Z2069 102),Z6849,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z590,(R Z4649 u48 48),Z590,Z590⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5507,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2286,(R (R Z7252 u28 28) u92 92),Z2286,Z2286⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R u84 Z904 84),(R (R Z4933 u14 14) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1770,Z5856,Z1770,Z1770⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7753 u28 28) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3841,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1124,(R (R (R Z5039 u14 14) u48 48) u78 78),Z1124,Z1124⟩,⟨Z1911,Z6514,Z1911,Z1911⟩,Z2864⟩,⟨⟨(R Z490 u106 106),(R (R Z4103 u14 14) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1276 121),Z5351,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u106 106),(R (R Z6907 u28 28) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z713 7),(R (R Z4738 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1582 93),(R Z5630 u45 45),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2426 u48 48),(R (R Z7434 u28 28) u92 92),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R (R Z4953 u14 14) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1815,Z5982,Z1815,Z1815⟩,⟨(R Z2745 u61 61),Z7798,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R Z5055 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z6638,Z1977,Z1977⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨Z529,Z4280,Z529,Z529⟩,⟨Z1341,(R Z5435 u45 45),Z1341,Z1341⟩,⟨Z2212,Z7074,Z2212,Z2212⟩,(R Z3120 u92 92)⟩,⟨⟨(R Z779 u14 14),Z4781,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1614,Z5698,Z1614,Z1614⟩,⟨(R u57 Z2522 57),Z7535,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3425⟩⟩,⟨⟨⟨Z163,Z3754,Z163,Z163⟩,⟨Z1027,(R (R Z4986 u14 14) u78 78),Z1027,Z1027⟩,⟨(R Z1843 u52 52),Z6126,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z364 71),Z4042,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1198,Z5245,Z1198,Z1198⟩,⟨(R u71 Z2022 71),Z6801,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z559,(R Z4486 u48 48),Z559,Z559⟩,⟨(R Z1391 u92 92),Z5479,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u42 Z2245 42),Z7154,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z810 u78 78),(R Z4842 u48 48),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1658 u92 92),Z5804,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7601,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z4895,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u42 Z1726 42),(R Z5830 u45 45),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u116 Z2647 116),(R (R Z7736 u28 28) u92 92),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3823,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5027 u14 14) u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u116 Z1864 116),Z6374,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2843⟩,⟨⟨(R u65 Z428 65),(R (R Z4076 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1232,Z5310,Z1232,Z1232⟩,⟨Z2073,Z6859,Z2073,Z2073⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z597 u92 92),(R Z4666 u48 48),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u126 Z1544 126),Z5593,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2291 u106 106),Z7258,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,(R (R Z4937 u14 14) u78 78),Z909,Z909⟩,⟨Z1782,Z5861,Z1782,Z1782⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R (R Z7760 u28 28) u92 92) u111 111),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3860,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1128,(R (R Z5043 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u102 Z1953 102),(R (R Z6538 u28 28) u92 92),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2869⟩,⟨⟨Z497,(R (R Z4111 u14 14) u78 78),Z497,Z497⟩,⟨Z1288,Z5384,Z1288,Z1288⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6965,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4744 u14 14) u48 48) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1586,(R Z5673 u48 48),Z1586,Z1586⟩,⟨Z2500,(R (R Z7449 u28 28) u92 92),Z2500,Z2500⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R (R (R Z4959 u14 14) u48 48) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1819,Z5998,Z1819,Z1819⟩,⟨Z2758,Z7814,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),Z3939,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5200 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z6698,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u116 Z2910 116)⟩,⟨⟨Z541,Z4335,Z541,Z541⟩,⟨Z1361,Z5441,Z1361,Z1361⟩,⟨Z2223,(R (R Z7097 u28 28) u92 92),Z2223,Z2223⟩,(R u126 Z3204 126)⟩,⟨⟨Z790,Z4796,Z790,Z790⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5703,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),Z7551,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3775,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1054 93),(R (R Z4990 u14 14) u78 78),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1848,Z6190,Z1848,Z1848⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z4056 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),Z5253,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2049,Z6817,Z2049,Z2049⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z570 u28 28),Z4502,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u93 Z1476 93),(R Z5485 u45 45),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2252,(R Z7167 u111 111),Z2252,Z2252⟩,(R u126 Z3291 126)⟩,⟨⟨(R u1 Z823 1),(R Z4869 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5810,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2598 116),(R (R Z7633 u28 28) u92 92),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34179 ok34179)
