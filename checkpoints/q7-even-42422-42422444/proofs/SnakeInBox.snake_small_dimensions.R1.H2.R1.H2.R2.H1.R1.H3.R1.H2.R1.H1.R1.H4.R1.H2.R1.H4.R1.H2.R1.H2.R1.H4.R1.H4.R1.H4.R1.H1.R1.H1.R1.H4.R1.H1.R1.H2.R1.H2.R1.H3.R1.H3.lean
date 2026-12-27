import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s31928 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 90117) (lf 90117)) (node (lf 12953329809) (lf 1008892084881113116) (lf 12953329809) (lf 12953329809)) (node (lf 106115221553312) (lf 1008911876358930496) (lf 106115221553312) (lf 106115221553312)) (node (lf 1908841) (lf 7305577262904345001996) (lf 1908841) (lf 1908841))) (node (node (lf 1155211) (lf 864785690750451723) (lf 1155211) (lf 1155211)) (node (lf 1044936280432230536) (lf 1008900880974053420) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 981897982089117834) (lf 9150666041026793046100) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773452463) (lf 7453250302382673575962) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 1144019866924613643) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 8486367063997741006900) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704818709) (lf 9372026979807314968678) (lf 5704818709) (lf 5704818709)) (node (lf 17114783975) (lf 1071971072872398928) (lf 17114783975) (lf 17114783975))) (node (node (lf 10537361555) (lf 1144042956669141003) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 8633941017687197483062) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708908190) (lf 1103509464806129726) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326235))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 9150593952646429409308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 9371999937318829768768) (lf 55530505150531) (lf 55530505150531)) (node (lf 1925227) (lf 828753600296828940) (lf 1925227) (lf 1925227))) (node (node (lf 253969) (lf 954862082686615563) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 1035922479141011500) (lf 3288703019) (lf 3288703019)) (node (lf 5436465227) (lf 136347495727190) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107185) (lf 828753601907441700) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182836931262867980292) (lf 1008922871206674443) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 8043735278220454035508) (lf 1466419) (lf 1466419)) (node (lf 8120885333) (lf 1103509461182251016) (lf 8120885333) (lf 8120885333)) (node (lf 1720444884563640382) (lf 8781650092559614853200) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521223397517) (lf 8855211860285916020764) (lf 88521223397517) (lf 88521223397517)) (node (lf 12752076954) (lf 1116992771199778870) (lf 12752076954) (lf 12752076954)) (node (lf 123709958095008) (lf 5903624711100845686792) (lf 123709958095008) (lf 123709958095008)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 810742496027377708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113263053914246) (lf 1117012562409111628) (lf 113263053914246) (lf 113263053914246)) (node (lf 1071986469458493610) (lf 828753600833699860) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302667) (lf 1080962874132037643) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 9371954890327439704108) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 1117012562409193562) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 999900283486847014) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 136347495612427) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296319140) (lf 8265123228703135580212) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610379350219) (lf 1103509462121775126) (lf 122610379350219) (lf 122610379350219)) (lf 3482023)) (node (node (lf 4228128799) (lf 7084369465202851627036) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719620923834398) (lf 105558888251456) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1603338648727339044) (lf 7674593206973476683784) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3547567))) (node (node (node (lf 188423) (lf 810733704162213916) (lf 188423) (lf 188423)) (node (lf 15637880999) (lf 8633895976193365557292) (lf 15637880999) (lf 15637880999)) (node (lf 7047094341) (lf 1144030862041071700) (lf 7047094341) (lf 7047094341)) (node (lf 110621361578709332299202606) (lf 828759098526138390) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435957257) (lf 105558217064459) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 7084369478396991160372) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670224) (lf 9150666047623862812768) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007253) (lf 999903583229689918) (lf 2007253) (lf 2007253))) (node (node (lf 10805747849) (lf 1117015860944044043) (lf 10805747849) (lf 10805747849)) (node (lf 105015642742935) (lf 1116991671688265780) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 1103512761730449446) (lf 1826911) (lf 1826911)) (lf 3293455)) (node (node (lf 14966841503) (lf 9371810766343270563868) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 9371900858127027437632) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 7674737322161552801800) (lf 131407277777063) (lf 131407277777063)) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 8265006124671624773776) (lf 1080949679992782876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 9150593972437638709312) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 8559955859918876213260) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 981879282806915083) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1144008871808434220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 1053962166686400598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762365821102) (lf 882806692369694746) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403094675) (lf 6711509003) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 9371810779537410097204) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364884) (lf 9372063014101892137072) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 206716307161192) (lf 8781587032269226901566) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698111123) (lf 1144050654123114616) (lf 14698111123) (lf 14698111123)) (node (lf 1515701) (lf 1116992771199696950) (lf 1515701) (lf 1515701)) (node (lf 1144036915530023070) (lf 1103512763743715396) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3277089))) (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 1080949679992897564) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 1035944469373550668) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545428901930) (lf 7453277316283856453644) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385035) (lf 981883680853491723) (lf 385035) (lf 385035)) (node (lf 3020251149) (lf 1144008871808516140) (lf 3020251149) (lf 3020251149)) (node (lf 5302214727) (lf 1117019159478976598) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856721) (lf 1044936279626416164) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12147925139) (lf 1053958868151468043) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 8634031088580233429044) (lf 12148170915) (lf 12148170915)) (node (lf 794709) (lf 1103478675124649996) (lf 794709) (lf 794709)) (lf 140204310257855)) (node (node (lf 121506572230797) (lf 7084360458003596869660) (lf 121506572230797) (lf 121506572230797)) (node (lf 532525) (lf 8855446061760190873654) (lf 532525) (lf 532525)) (node (lf 1859683) (lf 7674512142180183867400) (lf 1859683) (lf 1859683)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 8264952087519248678956) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 126450683117644) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726061) (lf 936849887495585812) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695879) (lf 864791188308672523) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 1116987273641754668) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 9372026973210245202010) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 8781587019075087368230) (lf 2023669) (lf 2023669))) (node (node (lf 10256777031044682629126) (lf 119853479051275) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098979476296204436) (lf 8855419039062914973748) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245001371) (lf 1103475378200330276) (lf 122610245001371) (lf 122610245001371)) (lf 3260681)) (node (node (lf 4228112407) (lf 819740900799725596) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 1053947873035124800) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 882806691161735176) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 1237127) (lf 1008892084880637959) (lf 1237127) (lf 1237127)) (node (lf 15637815461) (lf 864785691555921964) (lf 15637815461) (lf 15637815461)) (node (lf 7046995977) (lf 8634085149367948017748) (lf 7046995977) (lf 7046995977)) (node (lf 132507192090799) (lf 936849887629803542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731940489) (lf 105558888153099) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 8264961099116549947444) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1080990361923141732) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 936856486981271620) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302433935496) (lf 128649974808587) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925142) (lf 9150620987438333214772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909938767) (lf 1103490771766001706) (lf 52232909938767) (lf 52232909938767)) (lf 3227925)) (node (node (lf 10625756967207516225552) (lf 1035913683047907356) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1581121) (lf 1035933474257289280) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 8560226073697495678984) (lf 131407143526567) (lf 131407143526567)) (lf 3342681)))) (node (node (node (node (lf 548899) (lf 3424615) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 981870487385358364) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1080969471202197568) (lf 15235326147) (lf 15235326147)) (node (lf 7584161893) (lf 7231817308207136849932) (lf 7584161893) (lf 7584161893))) (node (node (lf 81000834017446539126980612) (lf 1035922479140667403) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234467) (lf 954857685714108460) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 123152013983830) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 7674701303260138422298) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 136347495530503) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 1008905279020564532) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376054867) (lf 1103472077786349576) (lf 6376054867) (lf 6376054867)) (node (lf 136905574121656) (lf 7674755369545411149892) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 18143888236557) (lf 774704902915325980) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 8634031089679745056822) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 1103512763877933126) (lf 53332689952801) (lf 53332689952801)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 8855473069064303984668) (lf 12148056227) (lf 12148056227)) (node (lf 13222035588) (lf 1144030862041055308) (lf 13222035588) (lf 13222035588)) (node (lf 131407546245323) (lf 1044936278015803404) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 647199) (lf 1008905281906409524) (lf 647199) (lf 647199)) (node (lf 11068262641749675245580) (lf 8634058105779951190060) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 1117024657037197398) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919587536) (lf 8191291207615796346916) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136283283) (lf 1144030862041055239) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 981883680853770292) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248956272724) (lf 1103496267310956556) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 140204243140798)) (node (node (lf 720662262378037388) (lf 8043591149838238384156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 368669) (lf 8855473083357955145782) (lf 368669) (lf 368669)) (node (lf 7181492323) (lf 7231817306008113594376) (lf 7181492323) (lf 7181492323)) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 8855247897879028072492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4765294601) (lf 1117024657037197388) (lf 4765294601) (lf 4765294601)) (node (lf 62129856929895) (lf 7453367392674450538516) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574581133446) (lf 1008906378532012043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 9150620983040286703660) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 1117015860944076896) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 855785096081817648) (lf 2023651) (lf 2023651))) (node (node (lf 12282159251) (lf 1117012562409111563) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 8486511179185817124916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 1103490771363348516) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244301)) (node (node (lf 10805829783) (lf 864776896133988380) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 954868679890862144) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 1044936277747367944) (lf 61029808136231) (lf 61029808136231)) (lf 3195211))) (node (node (node (lf 1188959098322862084) (lf 1035913683047514123) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589961) (lf 8265006130714777223212) (lf 12416589961) (lf 12416589961)) (node (lf 860169) (lf 1035944469373681748) (lf 860169) (lf 860169)) (node (lf 140203907735759) (lf 8191210135125922136086) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805715081) (lf 1008911876090232843) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 8855256909476329340980) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1117021358502264932) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 909835988728627270) (lf 8523800663) (lf 8523800663))) (node (node (lf 101165808402568) (lf 139646433263627) (lf 101165808402568) (lf 101165808402568)) (node (lf 12416639157) (lf 9371999930721760002100) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195727) (lf 1103496269726875696) (lf 123710025195727) (lf 123710025195727)) (lf 3227927)) (node (node (lf 15100813471) (lf 8265096193911231774748) (lf 15100813471) (lf 15100813471)) (node (lf 4362477601) (lf 1144019866924793920) (lf 4362477601) (lf 4362477601)) (node (lf 131407143297191) (lf 5903624713299868942348) (lf 131407143297191) (lf 131407143297191)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 1008892085149630492) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 9150620994035402981440) (lf 14161633475) (lf 14161633475)) (node (lf 16175145191) (lf 828750301761896460) (lf 16175145191) (lf 16175145191))) (node (node (lf 702640716170477700) (lf 1144008871808172043) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15771984035) (lf 9371900847131911159852) (lf 15771984035) (lf 15771984035)) (node (lf 1495239061920104460) (lf 1117015860944044118) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657386792662138928) (lf 882806692772347936) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7748434236364146507923) (lf 116557292945492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 1080962874132234292) (lf 16174817457) (lf 16174817457)) (node (lf 52232641470487) (lf 1103489669972656136) (lf 52232641470487) (lf 52232641470487)) (node (lf 16376496348) (lf 8191291226307494019142) (lf 16376496348) (lf 16376496348))) (node (node (lf 18143888187405) (lf 8264916049926136627228) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819259547) (lf 1008906378532274230) (lf 12819259547) (lf 12819259547)) (node (lf 123710025212065) (lf 1103512766159634536) (lf 123710025212065) (lf 123710025212065)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 9150666010240467468316) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 131948912230476) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 8191264172823892541452) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187975) (lf 1035926879670681652) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 1008900881242652716) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 8634085152666482901082) (lf 14966989007) (lf 14966989007)) (node (lf 1085497268139327664) (lf 882806693175001126) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12147925125) (lf 126450683002891) (lf 12147925125) (lf 12147925125)) (node (lf 3557187621) (lf 1053941275965440052) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224275482) (lf 1103478675661520916) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227907)) (node (node (lf 990879889489035404) (lf 8633886960198017777692) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 69823350956087) (lf 9150666024534118629430) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442819) (lf 7305649318299359805448) (lf 15772442819) (lf 15772442819)) (lf 3162431))) (node (node (node (lf 13221666949) (lf 126452897726475) (lf 13221666949) (lf 13221666949)) (node (lf 12416589991) (lf 7822239236948668891180) (lf 12416589991) (lf 12416589991)) (node (lf 860231) (lf 1035944469373567060) (lf 860231) (lf 860231)) (node (lf 69826572574767) (lf 8560181044298291658772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288473613) (lf 1053942375476805643) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 9371999926323713490988) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 9150621011627589025888) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 8560181059691454447664) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 1035951068926492768) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091751) (lf 9371954894725486215220) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 1103489671985922086) (lf 14832853149) (lf 14832853149)) (lf 3162383)) (node (node (lf 12819095707) (lf 8486367050803601473564) (lf 12819095707) (lf 12819095707)) (node (lf 12819292335) (lf 8486457142587358347328) (lf 12819292335) (lf 12819292335)) (node (lf 131407277777123) (lf 7674728314962298044424) (lf 131407277777123) (lf 131407277777123)) (lf 3440973))) (node (node (node (lf 106507) (lf 810742494416699399) (lf 106507) (lf 106507)) (node (lf 828759099600830600) (lf 8855301941074556616748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416439491) (lf 8855473099850629562452) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411994799) (lf 6272613645666841002010) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027071633) (lf 1053947873035026443) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 864790090273521716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1144050653250650212) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 1071965575314260038) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590831888008332066826) (lf 1117019160754192486) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 864791189785149494) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862815) (lf 134703731900490) (lf 140202833862815) (lf 140202833862815)) (lf 3162395)) (node (node (lf 15100813469) (lf 8855392004271011168284) (lf 15100813469) (lf 15100813469)) (node (lf 869299194036617376) (lf 8634058116775067467840) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8781695141208057757862) (lf 6493920523659648335884) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 15100813457) (lf 85768618557468) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 8486511185782886891584) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 7453151215494289850380) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1269899) (lf 94563100622859) (lf 1269899) (lf 1269899)) (node (lf 1044936280432214152) (lf 1035922479140929580) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1053955576127045770) (lf 9372026969911710318676) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9372026984762366017742) (lf 7674611231267590848538) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812111379) (lf 5771984907) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 8633941016587685855284) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531270608053633044) (lf 9372063008604333998182) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783927) (lf 1071978769453793374) (lf 17114783927) (lf 17114783927))) (node (node (lf 120407060603027) (lf 1117024657037197323) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 9150449851752004452406) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479582) (lf 1103490773510832196) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 9371954881531346681884) (lf 1351717) (lf 1351717)) (node (lf 5704884293) (lf 9150666030031676768320) (lf 5704884293) (lf 5704884293)) (node (lf 61030076604459) (lf 828755799320117260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 98965106901044) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 1053936877918928940) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 139646433263702) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074449) (lf 882806693040783396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981046450943836164) (lf 1008922874092453972) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 8265096207105371308084) (lf 3691421747) (lf 3691421747)) (node (lf 794711) (lf 1103463281961631756) (lf 794711) (lf 794711)) (lf 1720444884563509310)) (node (node (lf 121506840682651) (lf 9150359765465805717532) (lf 121506840682651) (lf 121506840682651)) (node (lf 11946770586) (lf 8634058111277509328950) (lf 11946770586) (lf 11946770586)) (node (lf 1013431976714698912) (lf 828743704423596040) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 7822230229749414133804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 123152013983820) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1062978719843958954) (lf 7231916391796985692180) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433739) (lf 1116991671687872523) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907620) (lf 1035922479141126188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 9150621008329054142554) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 1044936279760633894) (lf 811059) (lf 811059))) (node (node (lf 117110136348821) (lf 136348770959446) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319124) (lf 981883681524891700) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610379350171) (lf 1103472079396962336) (lf 122610379350171) (lf 122610379350171)) (lf 3178761)) (node (node (lf 6375612447) (lf 819740899189112860) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608588390430) (lf 981890277923455040) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13134550210374361710628) (lf 7305676339897124077576) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3178821))) (node (node (node (lf 319495) (lf 864776894657298443) (lf 319495) (lf 319495)) (node (lf 15637733513) (lf 8855256905078282829868) (lf 15637733513) (lf 15637733513)) (node (lf 5436383241) (lf 9150566961834990714964) (lf 5436383241) (lf 5436383241)) (node (lf 132507192090855) (lf 855785094336987158) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288604689) (lf 954868679756480523) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 7822239241346715402292) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670224) (lf 9372026976508780085344) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007221) (lf 1044939579503476798) (lf 2007221) (lf 2007221))) (node (node (lf 12416458901) (lf 1117015862219309152) (lf 12416458901) (lf 12416458901)) (node (lf 135801968320663) (lf 1144013269855141940) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034775) (lf 1103478677137915946) (lf 53332690034775) (lf 53332690034775)) (lf 3326223)) (node (node (lf 1318945) (lf 954848888547278876) (lf 1318945) (lf 1318945)) (node (lf 140200551833775) (lf 981890277923536960) (lf 140200551833775) (lf 140200551833775)) (node (lf 135805324288199) (lf 8191246156226359771144) (lf 135805324288199) (lf 135805324288199)) (lf 3391829)))) (node (node (node (node (lf 286731) (lf 3539301) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 1116978477548617756) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 9371954901322555981888) (lf 13356277955) (lf 13356277955)) (node (lf 7584161895) (lf 8781316788803793485836) (lf 7584161895) (lf 7584161895))) (node (node (lf 42334217805837) (lf 1008900880973791243) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736874783047434250) (lf 954857684774584364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535388921925) (lf 1080983764853276758) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762097385646) (lf 891813891624452122) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013707411) (lf 126450682920971) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 954862082686812212) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 1103458883646619656) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905708437736) (lf 7674737355146901635140) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8043492070650799079562) (lf 6641602571436743295004) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 8043735279319965663286) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1103496271203270726) (lf 1843297) (lf 1843297)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 1116978477548732444) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115943859833552900) (lf 1053958868151468108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1630361895557480490) (lf 909828289194442764) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647179) (lf 981883684142137396) (lf 647179) (lf 647179)) (node (lf 3288703013) (lf 8265123224305089069100) (lf 3288703013) (lf 3288703013)) (node (lf 6375989323) (lf 1144040757645852758) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856689) (lf 8191237164420267802660) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408787) (lf 1117009264881107028) (lf 14295408787) (lf 14295408787)) (node (lf 12148170899) (lf 8855392017465150701620) (lf 12148170899) (lf 12148170899)) (node (lf 8120967253) (lf 134702523580428) (lf 8120967253) (lf 8120967253)) (lf 140203773386943)) (node (node (lf 88521223348365) (lf 810733699934355484) (lf 88521223348365) (lf 88521223348365)) (node (lf 532509) (lf 1053942375477182518) (lf 532509) (lf 532509)) (node (lf 6913040483) (lf 8191020976244990836744) (lf 6913040483) (lf 6913040483)) (lf 3260721))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 810742497637990444) (lf 12282355879) (lf 12282355879)) (node (lf 5436399685) (lf 131948912345164) (lf 5436399685) (lf 5436399685)) (node (lf 16175177901) (lf 999900282278887444) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433759) (lf 100060658843659) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 1144008871808630828) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 9372063002007264231514) (lf 6510223439) (lf 6510223439)) (node (lf 2007267) (lf 891813892698193962) (lf 2007267) (lf 2007267))) (node (node (lf 10256777044238822162438) (lf 1035947767908483083) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 9150566944242804670516) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1103478676735262756) (lf 120410684874907) (lf 120410684874907)) (lf 3293449)) (node (node (lf 6375596055) (lf 8633895967397272535068) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 1080969471202000960) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616135) (lf 891813890416492552) (lf 61029942616135) (lf 61029942616135)) (lf 3260743))) (node (node (node (lf 1368199) (lf 1008892087498440732) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 7822284272944942678060) (lf 12416491657) (lf 12416491657)) (node (lf 860241) (lf 8855446078252865290324) (lf 860241) (lf 860241)) (node (lf 140203907735783) (lf 999900282413105174) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805715085) (lf 105562445103168) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 819754094939258932) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1117019159478976612) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 999906881764573252) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970997764232) (lf 131948912345099) (lf 87970997764232) (lf 87970997764232)) (node (lf 9076626847213796245654) (lf 9371981916323250487348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 1103509463463952426) (lf 69825364451415) (lf 69825364451415)) (lf 3293461)) (node (node (lf 10805829789) (lf 1053928081825824796) (lf 10805829789) (lf 10805829789)) (node (lf 4362592305) (lf 1053947873035206720) (lf 4362592305) (lf 4362592305)) (node (lf 127008828350631) (lf 8560289124092278980616) (lf 127008828350631) (lf 127008828350631)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 8486484144393913319452) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1116998268758032448) (lf 13624729795) (lf 13624729795)) (node (lf 8121032805) (lf 7305604284502109274124) (lf 8121032805) (lf 8121032805))) (node (node (lf 95118293082253) (lf 1053936877918584843) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 8486457131592242069548) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920104516) (lf 1035951066443415638) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913457) (lf 7674755346455666966554) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 136347495530507) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 98962758008884) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376054855) (lf 1103473177297993736) (lf 6376054855) (lf 6376054855)) (node (lf 2007277) (lf 8191291225207982391364) (lf 2007277) (lf 2007277))) (node (node (lf 15944730714125) (lf 7822194192156302082076) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 8855392018564662329398) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 1103509465611436106) (lf 6510223393) (lf 6510223393)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 9150620974244193681436) (lf 99517413499043) (lf 99517413499043)) (node (lf 116561454579844) (lf 123151745466444) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407546245291) (lf 7453340366678639755276) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 647215) (lf 98962757812235) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 8855419034664868462636) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1144046255204073558) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919587504) (lf 828755801064947750) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10537312389) (lf 1144030862041055243) (lf 10537312389) (lf 10537312389)) (node (lf 1466531) (lf 1008905279020646452) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 1103509461450686476) (lf 1794139) (lf 1794139)) (lf 140203706269886)) (node (node (lf 990879889489084564) (lf 8264952078723155656732) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564735) (lf 9150620988537844842550) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 7305604282303086018568) (lf 15772475619) (lf 15772475619)) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 9150395803058917769260) (lf 11879637157) (lf 11879637157)) (node (lf 663623) (lf 1144050653250650188) (lf 663623) (lf 663623)) (node (lf 69826572574827) (lf 7674728321559367811092) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 100062269456395) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 9371981911925203976236) (lf 7449485359) (lf 7449485359)) (node (lf 7584096337) (lf 1144037459110953056) (lf 7584096337) (lf 7584096337)) (node (lf 2023635) (lf 882806693846089776) (lf 2023635) (lf 2023635))) (node (node (lf 12282224791) (lf 1144034160575987723) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 8634085131775761973300) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 1103496268921569316) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260685)) (node (node (lf 12819112095) (lf 8043645193033766928412) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117047) (lf 8043735284817523802176) (lf 140200686117047) (lf 140200686117047)) (node (lf 108203214782563847118798918) (lf 1071957875511640072) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342667))) (node (node (node (lf 1122437) (lf 1053928081825431563) (lf 1122437) (lf 1122437)) (node (lf 15637881009) (lf 864785693166534700) (lf 15637881009) (lf 15637881009)) (node (lf 1663051) (lf 1080980466318475348) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 7674737329858134196246) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456905) (lf 105559827677195) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 9150404814656219037748) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1144042956669141092) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 936857586492899398) (lf 8523800631) (lf 8523800631))) (node (node (lf 101165808386184) (lf 1053968763756265483) (lf 101165808386184) (lf 101165808386184)) (node (lf 12416639157) (lf 9150666023434607001652) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862875) (lf 1103509463866605616) (lf 140202833862875) (lf 140202833862875)) (lf 3277079)) (node (node (lf 123708011454623) (lf 954848889621086236) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389105) (lf 8265123235300205346880) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 6051198665889813790732) (lf 135805189808295) (lf 135805189808295)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 8486511165991677591580) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 9371981922920320254016) (lf 15235375299) (lf 15235375299)) (node (lf 16712016103) (lf 7453205258689818394636) (lf 16712016103) (lf 16712016103))) (node (node (lf 774698310208405636) (lf 819754091852234763) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633859947400709554314) (lf 981879282807259180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495237412451287052) (lf 1144037459110920278) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792661942320) (lf 891813892027105312) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1220629) (lf 981901273039798283) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 1116991671688069172) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1103490769484300296) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 8560226107782356140102) (lf 2089087) (lf 2089087))) (node (node (lf 2214830093) (lf 774704904525938716) (lf 2214830093) (lf 2214830093)) (node (lf 12819194011) (lf 100062269718582) (lf 12819194011) (lf 12819194011)) (node (lf 123710025113761) (lf 5460866824533992112136) (lf 123710025113761) (lf 123710025113761)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 9372026939125384740892) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912860231) (lf 136347495612492) (lf 6912860231) (lf 6912860231)) (node (lf 131407411765419) (lf 8781559983183671934988) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302673) (lf 1053941277911760948) (lf 1302673) (lf 1302673)) (node (lf 130303739125901) (lf 8486511174787770613804) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 8855446081551400173658) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 891813892429758502) (lf 974947) (lf 974947))) (node (node (lf 14295408773) (lf 128649974693899) (lf 14295408773) (lf 14295408773)) (node (lf 3557072917) (lf 1080962874132316212) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224209946) (lf 1103490770289606676) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260675)) (node (node (lf 1302559) (lf 8855247889082935050268) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 9372026953419035902006) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772442787) (lf 828753600028393480) (lf 15772442787) (lf 15772442787)) (lf 3244351))) (node (node (node (lf 13221798021) (lf 774704900767711243) (lf 13221798021) (lf 13221798021)) (node (lf 11879637129) (lf 8264961094718503436332) (lf 11879637129) (lf 11879637129)) (node (lf 581641) (lf 1053958868151484500) (lf 581641) (lf 581641)) (node (lf 69826438324327) (lf 7674755343157132083220) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957261) (lf 1053942377691824182) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 9150666019036560490540) (lf 4228243495) (lf 4228243495)) (node (lf 131956429430990) (lf 9371981940512506298464) (lf 131956429430990) (lf 131956429430990)) (node (lf 1728691) (lf 882809992917844030) (lf 1728691) (lf 1728691))) (node (node (lf 10805764233) (lf 1053965465221333003) (lf 10805764233) (lf 10805764233)) (node (lf 105015777091735) (lf 1035926877187637300) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 1103490771497566246) (lf 15101305045) (lf 15101305045)) (lf 3211535)) (node (node (lf 14966579355) (lf 8633941003393546321948) (lf 14966579355) (lf 14966579355)) (node (lf 12819292319) (lf 8634031095177303195712) (lf 12819292319) (lf 12819292319)) (node (lf 128108608643271) (lf 8191237149027105013768) (lf 128108608643271) (lf 128108608643271)) (lf 3457357))) (node (node (node (lf 221195) (lf 810742494416699403) (lf 221195) (lf 221195)) (node (lf 1044936280432230564) (lf 9150449846254446313516) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 129206509461699) (lf 9371981933915436531796) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773485263) (lf 828750302701420570) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027202705) (lf 1080969471201902603) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 8043645206227906461748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 981901281160872082) (lf 9150639029324633423974) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114800375) (lf 936859785516154954) (lf 17114800375) (lf 17114800375))) (node (node (lf 10404368998033136959498) (lf 1144040757645852683) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136902151184567) (lf 8265006136212335362102) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202699612367) (lf 134704134553680) (lf 140202699612367) (lf 140202699612367)) (lf 3195163)) (node (node (lf 106113677893777) (lf 9150539909450900865052) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115624272048) (lf 8855419045659984740416) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076843046387410583718) (lf 828743704692031500) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473761))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (node (lf 15101075617) (lf 1035913683047989276) (lf 15101075617) (lf 15101075617)) (node (lf 4765294659) (lf 8634085138372831739968) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 7674512144379207122956) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 954857684640038923) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 1053936877918847020) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212746) (lf 9372062998708729348180) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9372026984762366017710) (lf 8191120065332397817882) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1812127763) (lf 119852807847947) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 8855301945472603127860) (lf 12953460911) (lf 12953460911)) (node (lf 121510330671253) (lf 9150666053121420951658) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 8191237178713918963774) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 1144046255204073483) (lf 14698127515) (lf 14698127515)) (node (lf 12953526453) (lf 954863182198439990) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161129118) (lf 1103496271069052996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211553))) (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 55528894275619) (lf 1035913683048103964) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778626117) (lf 9372062987713613070400) (lf 6778626117) (lf 6778626117)) (node (lf 1630363545429098570) (lf 7453250294686092181516) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647185) (lf 98961818288139) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 1080958476085805100) (lf 3020251173) (lf 3020251173)) (node (lf 6376005711) (lf 1053968763756265558) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074417) (lf 891813892295540772) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182981059645083369476) (lf 116554944118795) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282405043) (lf 954862083760619572) (lf 12282405043) (lf 12282405043)) (node (lf 8120967255) (lf 1103472078054785036) (lf 8120967255) (lf 8120967255)) (lf 1720444884026638398)) (node (node (lf 86322065875085) (lf 9371720694350722990108) (lf 86322065875085) (lf 86322065875085)) (node (lf 104465551409306) (lf 1008906378800791606) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709957996704) (lf 7231790284410349322248) (lf 123709957996704) (lf 123709957996704)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 810742496698466348) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126457193447558) (lf 1080987063388209228) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071985919098699946) (lf 882806691967041556) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695883) (lf 1116991672963498036) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907596) (lf 1053936877919043628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 9150639022727563657306) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 1071957877524906022) (lf 679987) (lf 679987))) (node (node (lf 7822230220957683957892) (lf 139646433148939) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 8486484157588052852788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733373595) (lf 1103489671583268896) (lf 121510733373595) (lf 121510733373595)) (lf 3211529)) (node (node (lf 2080595991) (lf 7822239228152575868956) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719070564040734) (lf 1008911876090331200) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1603336999258325028) (lf 7231916385199915925512) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293509))) (node (node (node (lf 581639) (lf 85767007469579) (lf 581639) (lf 581639)) (node (lf 12416589989) (lf 9150404810258172526636) (lf 12416589989) (lf 12416589989)) (node (lf 860229) (lf 1008922871475208276) (lf 860229) (lf 860229)) (node (lf 140203907735787) (lf 882806692101259286) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436088337) (lf 954868683447631936) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 819754093999734836) (lf 12819243183) (lf 12819243183)) (node (lf 131956429430928) (lf 9372063005305799114848) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023543) (lf 891820490707484740) (lf 2023543) (lf 2023543))) (node (node (lf 12416360585) (lf 1144037459110920203) (lf 12416360585) (lf 12416360585)) (node (lf 7010591510958326464662) (lf 8634112153373526245428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 134702523826218) (lf 69825498701915) (lf 69825498701915)) (lf 3178773)) (node (node (lf 10625612834976808796176) (lf 85767678951452) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200551833759) (lf 1008911876090413120) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108608413863) (lf 8560181037701221892104) (lf 128108608413863) (lf 128108608413863)) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3359079) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 1144000075715493916) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1035933474257403968) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 6272586616372495335436) (lf 8121032807) (lf 8121032807))) (node (node (lf 80999653353768227677749252) (lf 94564711235595) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 8043735273822407524396) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 1117012562409111638) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372022478413690945710) (lf 909828290133966874) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161191059) (lf 128649974611979) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 98961818484788) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 1103463281693196296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437688) (lf 8191246189211708604484) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 6715389547731715719196) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 8265096208204882935862) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 1103503967784779846) (lf 6510338129) (lf 6510338129)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 1144000075715608604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14228693186) (lf 1080980466318344268) (lf 14228693186) (lf 14228693186)) (node (lf 13355938164155175485482) (lf 936849886958714892) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385031) (lf 1008905281637974068) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 981879283478380588) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1080992560946430038) (lf 7449731147) (lf 7449731147)) (node (lf 132507057660081) (lf 8560181053094384680996) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516339626131) (lf 1117009263874179083) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499315) (lf 9150539922645040398388) (lf 1499315) (lf 1499315)) (node (lf 991317) (lf 1103489670241091596) (lf 991317) (lf 991317)) (lf 140204243271902)) (node (node (lf 121506840682637) (lf 7822230220953321111580) (lf 121506840682637) (lf 121506840682637)) (node (lf 434221) (lf 1116992771199893558) (lf 434221) (lf 434221)) (node (lf 7181475939) (lf 7231799291609604079624) (lf 7181475939) (lf 7181475939)) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 8486313016404165951532) (lf 15503581351) (lf 15503581351)) (node (lf 581701) (lf 136347495727180) (lf 581701) (lf 581701)) (node (lf 131957302050988) (lf 1071957876316946452) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1695903) (lf 954863182198259723) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 8634112148975479734316) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 1035951066443448416) (lf 6510223437) (lf 6510223437)) (node (lf 2007251) (lf 936849888971980842) (lf 2007251) (lf 2007251))) (node (node (lf 10256777044239291965446) (lf 1053962166686400523) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 9371927873127721943092) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867210) (lf 134702523777060) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178765)) (node (node (lf 6375858207) (lf 864776895462899740) (lf 6375858207) (lf 6375858207)) (node (lf 17114341567) (lf 1116998268757835840) (lf 17114341567) (lf 17114341567)) (node (lf 61029942616103) (lf 936849886690279432) (lf 61029942616103) (lf 61029942616103)) (lf 3293511))) (node (node (node (lf 1630343) (lf 1008892084880637963) (lf 1630343) (lf 1630343)) (node (lf 15637880997) (lf 864785692227010604) (lf 15637880997) (lf 15637880997)) (node (lf 663561) (lf 9150593983432754987092) (lf 663561) (lf 663561)) (node (lf 132507192058063) (lf 1044936278686892054) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456909) (lf 981890277923356683) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 8486322028001467220020) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 1144040757645852772) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 1044942878038360132) (lf 8121147447) (lf 8121147447))) (node (node (lf 101165808402580) (lf 131950724382820) (lf 101165808402580) (lf 101165808402580)) (node (lf 9076653869361651826838) (lf 8855491096656953032756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105784551419033653416149022) (lf 134702523875376) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162391)) (node (node (lf 123705863954589) (lf 1116978477548535836) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592289) (lf 1080969471202082880) (lf 4362592289) (lf 4362592289)) (node (lf 135805726941383) (lf 5534689831825006821388) (lf 135805726941383) (lf 135805726941383)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 8855419025868775440412) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1144019866924908608) (lf 14161600707) (lf 14161600707)) (node (lf 8121098345) (lf 7453178237092054122508) (lf 8121098345) (lf 8121098345))) (node (node (lf 95118293049477) (lf 1080958476085461003) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772000427) (lf 8634031084182186917932) (lf 15772000427) (lf 15772000427)) (node (lf 12248998395249496195084) (lf 1053965465221333078) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129856716849) (lf 828753601639006240) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 136348770959436) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1035926877187440692) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376054807) (lf 1103478674856214536) (lf 6376054807) (lf 6376054807)) (node (lf 2007261) (lf 8560226106682844512324) (lf 2007261) (lf 2007261))) (node (node (lf 1946378261) (lf 774704903586414620) (lf 1946378261) (lf 1946378261)) (node (lf 2039993) (lf 9371900852629469298742) (lf 2039993) (lf 2039993)) (node (lf 1585320401457250336) (lf 1103503968455868496) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 9371981903129110954012) (lf 12148121765) (lf 12148121765)) (node (lf 116561454579844) (lf 6711590988) (lf 116561454579844) (lf 116561454579844)) (node (lf 130307900137643) (lf 8560181039900245147660) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81605370723245044590002182) (lf 98965375451188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 9150566939844758159404) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1144050653250650198) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919390896) (lf 828759099599880230) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12147990677) (lf 123154362794070) (lf 12147990677) (lf 12147990677)) (node (lf 1466515) (lf 98962758090804) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (lf 1148553160883421374)) (node (node (lf 990879889489084556) (lf 810733701544968220) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356211759) (lf 8855491097756464660534) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 7305631303900850290696) (lf 15504007363) (lf 15504007363)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 9371756731943835041836) (lf 12416508069) (lf 12416508069)) (node (lf 7047094343) (lf 1008922871206690900) (lf 7047094343) (lf 7047094343)) (node (lf 69826572574823) (lf 7674737328758622568468) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957193) (lf 1035927976698888203) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 8855491092258906521644) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 8634112177562782056544) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 891813893100847152) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 123152013983755) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503480342) (lf 8855446060660679245876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305051) (lf 1103509463061299236) (lf 15101305051) (lf 15101305051)) (lf 3293453)) (node (node (lf 14966595743) (lf 8265006121918684200988) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117039) (lf 8265096213702441074752) (lf 140200686117039) (lf 140200686117039)) (node (lf 108203214782563847118798886) (lf 7305766411889671651336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375437))) (node (node (node (lf 1187977) (lf 1116978477548142603) (lf 1187977) (lf 1187977)) (node (lf 15637815433) (lf 8486367059599694495788) (lf 15637815433) (lf 15637815433)) (node (lf 58829979623499) (lf 1117009263874310228) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773485287) (lf 8560181045397803286550) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14026940553) (lf 105562445217856) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 864790089602433076) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1117024657037197412) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 999907981276201030) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 1080990361923141643) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 9372062981116543303732) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025195679) (lf 134703329247300) (lf 123710025195679) (lf 123710025195679)) (lf 3293463)) (node (node (lf 10805813393) (lf 8486457122796149047324) (lf 10805813393) (lf 10805813393)) (node (lf 106115691389089) (lf 981890278594658368) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266394310) (lf 6124985642184786214924) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 8634085118581622439964) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 8855491103254022799424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712081641) (lf 7231862344203410636812) (lf 16712081641) (lf 16712081641))) (node (node (lf 774704907479523466) (lf 864790088797028363) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1417261) (lf 1008900880974135340) (lf 1417261) (lf 1417261)) (node (lf 1495239061920055308) (lf 126450683117654) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13577312605488242360368) (lf 936849888300892192) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 29139004465171) (lf 1008922871206674439) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607889) (lf 1144013269854945332) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510272597) (lf 1103496267042521096) (lf 6510272597) (lf 6510272597)) (node (lf 69826438225983) (lf 8560289158177139441734) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1946329101) (lf 8486276978811053899804) (lf 1946329101) (lf 1946329101)) (node (lf 12752142506) (lf 1053942375477067830) (lf 12752142506) (lf 12752142506)) (node (lf 123709890896033) (lf 7305541231908302716936) (lf 123709890896033) (lf 123709890896033)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 810742502000967812) (lf 6715425585324827770924) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6912925767) (lf 139646433149004) (lf 6912925767) (lf 6912925767)) (node (lf 1071986469458690250) (lf 828747003763834900) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433745) (lf 1053941275965161483) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 8634085127377715462188) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 9150593986731289870426) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 909828290939273254) (lf 974931) (lf 974931))) (node (node (lf 14295670933) (lf 131948912230411) (lf 14295670933) (lf 14295670933)) (node (lf 1387137825643986964) (lf 1116991671688151092) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558295504352788506) (lf 1103509461987557396) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293443)) (node (node (lf 2214846491) (lf 9150395794262824747036) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 9372062982216054931510) (lf 69823216672799) (lf 69823216672799)) (node (lf 55531981545509) (lf 7231871349203642138632) (lf 55531981545509) (lf 55531981545509)) (lf 3309887))) (node (node (node (lf 7231862348606289805445) (lf 774704907143184412) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637815463) (lf 819749696892747820) (lf 15637815463) (lf 15637815463)) (node (lf 7047012361) (lf 1080980466318360660) (lf 7047012361) (lf 7047012361)) (node (lf 110621361578709332567834670) (lf 8191075027137100775446) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2214731785) (lf 1080963973643681803) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 9372026947921477763116) (lf 7449468967) (lf 7449468967)) (node (lf 123159329751184) (lf 9150639026026098540640) (lf 123159329751184) (lf 123159329751184)) (node (lf 1108019663920054450) (lf 891817192172601406) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416458903) (lf 1080987063388209163) (lf 12416458903) (lf 12416458903)) (node (lf 101717107859607) (lf 1053941275965554740) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1103496269055787046) (lf 15101304989) (lf 15101304989)) (lf 3244303)) (node (node (lf 12819095703) (lf 8855301932278463594524) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 8855392024062220468288) (lf 17114325175) (lf 17114325175)) (node (lf 135805726957799) (lf 8560172030501967134728) (lf 135805726957799) (lf 135805726957799)) (lf 3490125))) (node (node (node (lf 352267) (lf 810742500255236140) (lf 352267) (lf 352267)) (node (lf 1044931881714614408) (lf 9371810775139363586092) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 129207314800843) (lf 8855491114249139077204) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485231) (lf 7453205266386399789082) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674638256168252833928) (lf 1116998268757737483) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124835161333678096) (lf 8265006135112823734324) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 9371999958209550696550) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 999913478834339920) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671595675) (lf 1080992560946429963) (lf 10671595675) (lf 10671595675)) (node (lf 1515703) (lf 864791190724673590) (lf 1515703) (lf 1515703)) (node (lf 140202699612319) (lf 134705745166440) (lf 140202699612319) (lf 140202699612319)) (lf 3244315)) (node (node (lf 123705863938193) (lf 9371900838335818137628) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115624272032) (lf 9150566950839874437184) (lf 106115624272032) (lf 106115624272032)) (node (lf 9076870068535266164902) (lf 7010429357724455305228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3457381) (lf 155655) (lf 155655)) (node (lf 123708011454609) (lf 1053928081825906716) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 8855446067257749012544) (lf 5033730115) (lf 5033730115)) (node (lf 7047274597) (lf 8191020978444014092300) (lf 7047274597) (lf 7047274597))) (node (node (lf 1663115) (lf 94563771711499) (lf 1663115) (lf 1663115)) (node (lf 10994466657705893576714) (lf 1116987273641558060) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1053962173196812426) (lf 119853479051350) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 7453277323980437848090) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 123151745384459) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 9150449850652492824628) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269653364932) (lf 9372063010803357253738) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 8191246185913173721150) (lf 2039929) (lf 2039929))) (node (node (lf 14698143899) (lf 1144050653250650123) (lf 14698143899) (lf 14698143899)) (node (lf 136902151184565) (lf 1053942375476985910) (lf 136902151184565) (lf 136902151184565)) (node (lf 1144037465621381278) (lf 1103509465208782916) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244321))) (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 1053928081826021404) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778691653) (lf 116554004594764) (lf 6778691653) (lf 6778691653)) (node (lf 1630363545429098538) (lf 828759097855049740) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253963) (lf 98965375336500) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 1116987273641639980) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1080990361923141718) (lf 7449747535) (lf 7449747535)) (node (lf 132507191877809) (lf 936849888569327652) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537312403) (lf 1035944469373550603) (lf 10537312403) (lf 10537312403)) (node (lf 1482931) (lf 8486457135990288580660) (lf 1482931) (lf 1482931)) (node (lf 991319) (lf 1103475376589717516) (lf 991319) (lf 991319)) (lf 140204310388927)) (node (node (lf 121506572230805) (lf 6715425576528734748700) (lf 121506572230805) (lf 121506572230805)) (node (lf 532533) (lf 8486511180285328752694) (lf 532533) (lf 532533)) (node (lf 123709823778976) (lf 7305577260705321746440) (lf 123709823778976) (lf 123709823778976)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8043591158634331406380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457663250566) (lf 1117015860944044108) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175177963) (lf 891813891221798932) (lf 16175177963) (lf 16175177963))) (node (node (lf 1302663) (lf 1144013269854748683) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 1080958476085919788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 9150666044325327929434) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 7674728331454972461094) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256632915856606773254) (lf 1008926169741606923) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098977826827436180) (lf 8634058110177997701172) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245066955) (lf 1103509462792863776) (lf 122610245066955) (lf 122610245066955)) (lf 3227913)) (node (node (lf 6375596059) (lf 8264961085922410414108) (lf 6375596059) (lf 6375596059)) (node (lf 12953575607) (lf 105559827775552) (lf 12953575607) (lf 12953575607)) (node (lf 1603338648727093284) (lf 7305703361494888349704) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211591))) (node (node (node (lf 1122439) (lf 85770967367708) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 9371765739143089799212) (lf 11879620745) (lf 11879620745)) (node (lf 565257) (lf 8486511196778003169364) (lf 565257) (lf 565257)) (node (lf 132507192090831) (lf 891813891356016662) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219409) (lf 105562176667712) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 8043600170231632674868) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1053968763756265572) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 909834889216999492) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416458889) (lf 126450683117579) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 8855473082258443518004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701911) (lf 1103489672254357546) (lf 69825498701911) (lf 69825498701911)) (lf 3195157)) (node (node (lf 10625756950164884652048) (lf 1008892084881031196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9371810785588483047582) (lf 105559827857472) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407143526599) (lf 8191291192222633558024) (lf 131407143526599) (lf 131407143526599)) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 8265123215508996046876) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1053947873035321408) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642341) (lf 828747003226963980) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000833945388945089052676) (lf 94567328940076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 8265096202707324796972) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 1144034160575987798) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 936849887898239002) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 131948912148491) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 981883680853688372) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269653250196) (lf 1103464381204840456) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1121531563521933496) (lf 8560181070686570725444) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143888236565) (lf 7084324429206577840156) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581241) (lf 954863183272247350) (lf 1581241) (lf 1581241)) (node (lf 6510338081) (lf 1103509465343000646) (lf 6510338081) (lf 6510338081)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3506545) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 8634112140179386712092) (lf 11611185315) (lf 11611185315)) (node (lf 116561454579844) (lf 1117009263874179148) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407546245347) (lf 999900281742016524) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 385055) (lf 1008905279020367883) (lf 385055) (lf 385055)) (node (lf 3020201997) (lf 8486484153190006341676) (lf 3020201997) (lf 3020201997)) (node (lf 6375989319) (lf 1117021358502264918) (lf 6375989319) (lf 6375989319)) (node (lf 132506789224625) (lf 7674755351953225105444) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117108525670547) (lf 1117009265149542484) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 9371900851529957670964) (lf 12282388643) (lf 12282388643)) (node (lf 991329) (lf 1103490769752735756) (lf 991329) (lf 991329)) (lf 140204243271870)) (node (node (lf 121506572181645) (lf 810733700605444124) (lf 121506572181645) (lf 121506572181645)) (node (lf 434205) (lf 8634112154473037873206) (lf 434205) (lf 434205)) (node (lf 6778806307) (lf 7305586267904576503816) (lf 6778806307) (lf 6778806307)) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 8633886968994110799916) (lf 15503646887) (lf 15503646887)) (node (lf 7047012421) (lf 1117019159478976588) (lf 7047012421) (lf 7047012421)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 100061329932299) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 8855473077860397006892) (lf 3288719399) (lf 3288719399)) (node (lf 7583965261) (lf 1080987063388242016) (lf 7583965261) (lf 7583965261)) (node (lf 2007219) (lf 1044936280029069354) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 1080983764853276683) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 1008905279289163828) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253867162) (lf 1103489671851704356) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195149)) (node (node (lf 10805829787) (lf 7822284264148849655836) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 1144019866924712000) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731273252903) (lf 999900281473581064) (lf 57731273252903) (lf 57731273252903)) (lf 3342663))) (node (node (node (lf 1122313) (lf 1008892087766876188) (lf 1122313) (lf 1122313)) (node (lf 15637717129) (lf 8043645201829859950636) (lf 15637717129) (lf 15637717129)) (node (lf 7047094281) (lf 9371954912317672259668) (lf 7047094281) (lf 7047094281)) (node (lf 132507192058031) (lf 7305766419586253045782) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940557) (lf 981890281211904064) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 8633895980591412068404) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1080992560946430052) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 1071964475802632260) (lf 8523800679) (lf 8523800679))) (node (node (lf 101165137297544) (lf 136347495727115) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115288719541) (lf 9150639001836842729524) (lf 106115288719541) (lf 106115288719541)) (node (lf 105785658223678075989245982) (lf 1103489672657010736) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211543)) (node (node (lf 12953329823) (lf 1144000075715411996) (lf 12953329823) (lf 12953329823)) (node (lf 35738356162593) (lf 1116998268757917760) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 5682263784414951669772) (lf 135805726941351) (lf 135805726941351)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 9150566931048665137180) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 8634112159970596012096) (lf 15235342531) (lf 15235342531)) (node (lf 136905372803303) (lf 7674539165976971395084) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 6346382602072256233604) (lf 1116987273641295883) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 9150539918246993887276) (lf 15772016811) (lf 15772016811)) (node (lf 12248998395249496195084) (lf 1080987063388209238) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1657386792662138960) (lf 855785095008075808) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161240211) (lf 139646433067019) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 1053941275965358132) (lf 12953460881) (lf 12953460881)) (node (lf 5839052823) (lf 134702523547656) (lf 5839052823) (lf 5839052823)) (node (lf 1941725) (lf 8781587035567761784900) (lf 1941725) (lf 1941725))) (node (node (lf 1946378253) (lf 8043555121041219354652) (lf 1946378253) (lf 1946378253)) (node (lf 12819259563) (lf 981884780365398070) (lf 12819259563) (lf 12819259563)) (node (lf 123710025212113) (lf 1103509466014089296) (lf 123710025212113) (lf 123710025212113)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 9150638988642703196188) (lf 11611185285) (lf 11611185285)) (node (lf 14228693124) (lf 128649974693964) (lf 14228693124) (lf 14228693124)) (node (lf 131407411962059) (lf 7674755338759085572108) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187979) (lf 1035926877187244043) (lf 1187979) (lf 1187979)) (node (lf 130304007577771) (lf 9371927868729675431980) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 1008926170010091610) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367650955440) (lf 855785095410728998) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14295474325) (lf 123151745466379) (lf 14295474325) (lf 14295474325)) (node (lf 1482805) (lf 1035926877187522612) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275530) (lf 1103475377126588436) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195139)) (node (node (lf 990878240020267148) (lf 8486313007608072929308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356211743) (lf 9150639002936354357302) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 7674566185375712411656) (lf 15504007331) (lf 15504007331)) (lf 3408183))) (node (node (node (lf 11074183301) (lf 85771235328007) (lf 11074183301) (lf 11074183301)) (node (lf 15637733541) (lf 7084369473998944649260) (lf 15637733541) (lf 15637733541)) (node (lf 5436399625) (lf 116554944135252) (lf 5436399625) (lf 5436399625)) (node (lf 69826572574799) (lf 8191246162823429537812) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731789) (lf 1053942377423388726) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 9150638997438796218412) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 8855473106447699329120) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 936849889374634032) (lf 1859795) (lf 1859795))) (node (node (lf 10805764245) (lf 1035951066443415563) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957911) (lf 9150593965840568942644) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 134702523793446) (lf 14832853205) (lf 14832853205)) (lf 3326221)) (node (node (lf 10671579287) (lf 864776897073512476) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117023) (lf 954868680830386240) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563297027211302) (lf 7305793433487435923464) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391821))) (node (node (node (lf 1138699) (lf 1116978478823964700) (lf 1138699) (lf 1138699)) (node (lf 15637880969) (lf 8633941012189639344172) (lf 15637880969) (lf 15637880969)) (node (lf 99740291233317385788735498) (lf 8634112170965712289876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994831) (lf 8781587010278994346006) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879587985) (lf 1035933474257109003) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672337) (lf 7822284277342989189172) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 1144046255204073572) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1044943977549987910) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404098780955983101962) (lf 1117019159478976523) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526455) (lf 7822284278442500816950) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862863) (lf 134703463465030) (lf 140202833862863) (lf 140202833862863)) (lf 3326231)) (node (node (lf 12953329821) (lf 8634031075386093895708) (lf 12953329821) (lf 12953329821)) (node (lf 106115691323553) (lf 8486484164185122619456) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394278) (lf 6272559594774731063308) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 8855446047466539712540) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 9150639008433912496192) (lf 1613893) (lf 1613893)) (node (lf 136355549880550) (lf 8191093036038052151308) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 774704907278172292) (lf 98961147199499) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055131685) (lf 94564711579692) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 131948912345174) (lf 1695823) (lf 1695823)) (node (lf 1657386792259289136) (lf 999900283084193824) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 46732801187861) (lf 1008922873824018516) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 954862082821095476) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 712789) (lf 1103503963624030216) (lf 712789) (lf 712789)) (node (lf 1720444884563640414) (lf 8560226109981379395658) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88521223397525) (lf 8633850931400998748188) (lf 88521223397525) (lf 88521223397525)) (node (lf 12752142490) (lf 1080963973643943990) (lf 12752142490) (lf 12752142490)) (node (lf 123709958095056) (lf 5534689829625983565832) (lf 123709958095056) (lf 123709958095056)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 119853479051340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690218) (lf 828750302298767380) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695889) (lf 1053941278180196404) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 9150593961442522431532) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 1035947767908565082) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 936849888703545382) (lf 974899) (lf 974899))) (node (node (lf 99516339626117) (lf 136348502523990) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 1144013269855027252) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287405265141786) (lf 1103490770423824406) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3318163)) (node (node (lf 2214846487) (lf 9371756723147742019612) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893667069982) (lf 954868679756578880) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1603338648727339076) (lf 7305658325498614562824) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3350935))) (node (node (node (lf 73735) (lf 810733698323546123) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 8486322023603420708908) (lf 12416508041) (lf 12416508041)) (node (lf 663621) (lf 1117009263874195540) (lf 663621) (lf 663621)) (node (lf 110620845065368920025317422) (lf 828753600967917590) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473609) (lf 1116992771199516683) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 9372062976718496792620) (lf 7449600047) (lf 7449600047)) (node (lf 131955422773392) (lf 9371999954911015813216) (lf 131955422773392) (lf 131955422773392)) (node (lf 2040053) (lf 936853188446388286) (lf 2040053) (lf 2040053))) (node (node (lf 12416376969) (lf 1117015861950873696) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669463) (lf 1080962874132430900) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 1103509463195516966) (lf 14832803997) (lf 14832803997)) (lf 3260687)) (node (node (lf 14966579351) (lf 9150449837458353291292) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 9150539929242110165056) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 8781532959386884407304) (lf 131407277777095) (lf 131407277777095)) (lf 3342673))) (node (node (node (lf 614411) (lf 819749693805658123) (lf 614411) (lf 614411)) (node (lf 1044936279761125512) (lf 981879282807177260) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 129207314768067) (lf 9371999948313946046548) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773452495) (lf 828753601236353050) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 1116998270033264704) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 864790091213045812) (lf 11879702701) (lf 11879702701)) (node (lf 5704933397) (lf 9150666050922397696102) (lf 5704933397) (lf 5704933397)) (node (lf 16712130743) (lf 1044949475108126800) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194837147) (lf 1117021358502264843) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 8486367065097252634678) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621479630) (lf 134706147819630) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3277083)) (node (node (lf 123708011454621) (lf 981870486714236956) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115624206496) (lf 9371927879724791709760) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870067985174806694) (lf 7231790286609372577804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p31928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20dc363473d90621b1a009c73d00251cee39d80128e731ce400947378e6e004a7f7c0dd00be3fba7d4c0631f513efe08280611f7d415e0de9056a05712dc8154f75810a3dd27adc6df1eb53d1e0368f469e9703d47a54f5581f23d52240c0870901027e040809e8137020404d43458dc60d121a3c6e3068d3cee0358f3a8907021c2414487810e121a128c06b04a10a6e042829a8e171b7c38545098dc214220aac06902a9025e0408096813b020404e450f8dc2143a285c6e10a15141e37085068a1b1b8428643438dc60d0a1a4c6e306910d0637183408e1f1b7c387470d8dbe1c32798c0831e61062e041818a888b01b4222444780da111a7bfc6fd1efd3d8e3718f629ec3104c7b04f2980d63ca282cc2f31fed3fbe7f78070a0af01ec081818f02ed41562dc80308133020404c47a785a2038c1f782f88f371e6c145479d8f4e1e72224c06d0891414e3b887baa0a307542c3504f8c920b12826c6650e65412e07c84de8f7b1fdc3de50498da61cc254dc56715351f4e3df87d28e9b1d343bcc8450ef1401603c80d9055a00fc0464797802640143cb50478106076c81c5045805a006421950438c321aca7d1c2ed0d1902d605a86951f45410626185fea07f0ab406c8fa68487018c121475f8ebe02d281ec063069a3f0a81dc0fb096e034281cc0fb206f12e40685035860e0342819c3ef03c940c607781b8a05f01f47f647c78ef61f1a816c37d06cd40ae03585e5088d203e2e98833101d402680481e8a033102480c4fc39f8602d27d4c2d51f5140a607d9024a04f1f1c3e8c8470fa1409604282e101a112160438484862b0c540684fc5816a3f140a44489810e1222811c06b05c60342115c22b074e0be2810c4b90b11407e1a68fb6a03b0d347f647638ec602d21e2c71d0789406e02f8148a033188c23b47598eb202d27d1cfa305f93eae7d582429067212441986c6a02b017c80a50178e8e1ea280ac03900e1404e06e82cf1f6d404602f8fa0a01f0fbc17e4fb780be3f343fb87970482003c0028fb69f9b017c3a587751f993f0e7e182449f77004c05a8fbb0e6d1f3e3df87ce8eb71d6c05a4fef9fde0792806c7470ea1402e27685630a710a1e03e8286a0131dc43c347a18f421fdc3aa500783ee06ca802c7f70e79400e3738708a003213c3f6c8490fd920fe420883e8ec31d8405a47e390921f8a7b2c6190d711e6e3cd8f6505f13ffe1bb83fa9ffb07fc1ff4ffb8de2159c3914ff98c0a3d0a7cfc0eb1f3d212e426884b1f353fde25d80d09feb131c2c24fdd81d23f727f9c289016a3eec3ce4ff1908a1e6a3c9c8390f253fbe3c3874790721d1a7f6c061016a3f140a74feb8f3a1e9c17d474f908e1d3a7d2cfa505f53fa679a88009f631b1c7d888009fa301f403182111fa20a243c88fe7908e1e727e1cfc30f253f960ff84009fc7018c7e84fe1837a064405a808f0eb221143a64fdf81b20ab417d4fdd8102012404b4fdb933a26dc1138a249fb3012402581b69faf2b4c7eac653159d1d763ae80b48f9320e43e44fd38f2e1fdc3e64fd18422090a7e7c4090a3610fa7e6c0710006051a7e5c08d05f21d3c3d3c8470f4d3f260438fc7896a03423d6c7ad01691dc641c87709f8b1dc47e1c8390eb91eb63af85db028d1cfe39f87ac9f83196c5264f9f810206ac7cf476d908a1db27d0c071016a3e843a1477f90421dfa7d9cf6705f11e3e7d9878e9f7f07140a34fbd908a1e3a3bdc8470ef53eee423875a9f731e0c0f347738ee620843ca4fb7828e01c47dac76d1f6721143a14767908e1d9a7d8c84d10613ebe39f87969f5b213c40bc849102d3eae3cb80b50e7e1d827d4c21104813e9e17c8fa5816a3e8e3d28fa1908a1d627cfc051012d20ae42986990e831d044154f378dce3cda7cec66b0e5d3e6e37387229f3320f43d7c8490f5d3e5e371832506853e5637f86df06f61c327bfc6df1efd3e4e37987229f2304d47c847b5909a1ed27c8c6df064e0e341a14f8f826e06ca7c6c4ed0a713e2e1c48f869f130ebc4cd4f878dc20c9c09e83429f0b1b7c1c8870c906b20d436347e590821f927c1c6fb0e5d1fae42687ea9f031fac426883a9eff185c3854f7d840e03427bdc1ff0b4d3de636387ef108220d27bbc39f07420ccc14d4309863a0c240684f7585d20a6a7b9c71f0d2e1396425884d1049136e26d80bf09c93dc61cf83a3010a0854175829a9edf0f341cf4f5188263d427b6c087097a104c2444f6b8dc60e0c1a04f6985f63d9e3c78f65908a1e923dcc8450f71110603684408bb720843b944438886176c2f186dc9ec70c9c1a04219818a03240184217842e086436e4f6180da12f42204f5f8d621ae41738f5d898e03427adc6fd0e1d135625084d49eb315942ca47118dbe1c427abc6df0df61c327aac59b0972138a7a9c2e70d153d4604384bd09013d3e2cb87189e93021c2068f489e9b12dc2c1c06d0816110a2bfc583019a15fa7a5c4b709c53d2625a84809e8f12dc2204f4588ea18a27a1c7090b823d0641e88039092200a79fc6db0da6075c0ec83689e7b11d429e4f3b8be23ca279cc10d022e06ca79bc7090e4220ec79ac84d10953cce36986cd07021c32798c11703153cbe1d583b114f13cb64ee83a913413cae27984f500613ca610d82e904a13c9e2b184ed0a6d3c96293852f17c93c8e5f785231811) (ReplayFast.packedGroup 6 0x43744ab91050ab6242c493910f00fa193c3328f4512e5441631987f1102a4354868872d21ff1b2438c50d18c661fc440a90d08c6701ec03f910509ce18cc83bc53d129518ce31990dd12ae443488286d30e5a199433890ff10b201dc03f807900fa13dc83b84830aa141de369872d0ce219cc398854b03b2034426c839b0b4641dc712510580f601fc88d8927219e252c88e88710c6643744ab910d21fe216403b854f02fe448439686c922094486339867101a2446426c85a2a23f19cc068511da20a1b8c1d788b6a2371b84882511983fa07b406851058c6643744ab910d21fe1c64882864b129622442a783b1030a21c288bc143068d445609b8508a2271b9437d897722231854384510d80f601fc2b08573129624e4276853e8c6725d486e895721fe01fc03c807d220a252c2b9890b0c6215442a686d30e621cb4327863312e618a4884c81d0fba4422319c1d905e643744ab885900ee01fc03c807d0cf6034488186331c4a03bc883d0770b4518c6883892721ba255c2b99111221a1cb43189102a1b7436c24d5111a21e130434382f3221a1cc2887c72d221b1bec49c852112ed441e4ba91070dca1bec4bb86150e1220f43e0890b221701fc03c9109899e1262883d0dd12ae15cc278854d0dc21cc439682f309821a1c3188718a20b01ec03f853d09da24e287fc07b00fe15542ad894b219e249a87ac2950c7d437686e881d0fba01fc03c90ff1215437686e90e3a1ea25ca86ed0dd21c6440e87887190dc61b3c45b83ad1122440614a839ca1e31c6437188b7074e43c286ec07b00fe01e486e88710abe1564493894b1216433c3f887db21ff133424c50dda1ba43ee1d588f6a1bb43741e6872f0cca25d487f90fb10e143fe03d807f0abe1564493894b1216433c87990fd8fb61fc287dc3b1075e224445b90f9852a43de193839ca1df0c4c35a50e3a1ba01fc03c90e312ea4354323864b103a242c4b387dd093610a4493889107520ec41d688f710e222dc19383cd02861cbc1ce834705da085610a829aa1c7437487190eea1eb43a44b350f380fe01e487050efa1de259a878c3cd11ed43be87490eb12e543b61c18f62a1d7192444883a9075a23dc45b8327079a1cbc319839ca1d301fc03e90d2a1c701fc03c881d0fba438a873c83f1031439618583faa1c7242c870c4d10931437e394839ea1bb24e437d852512ed436e2148966a1b30f3439750d78972136406850d180fe01f4327866521a1435603f807d0c8e259c4b990d38b5a18aa868c62912e5433e275853c8f93018c3e687c91f5e1d740058242a0ef020407580d083cb079483b808ca19b015404c50cb83aa03e481b50c9833202321dfc2d107de0efa863c5b30c79431616883ef21871d843de83bea18315740dc50bf8092026285ec2e70d4e12ec34350bb811a41dc0f350b987de07047f750b783920d340a34fe1853e083c7f050b58d4e138a82ac5bb20a942ce29985808bdb12e42c345e78bce17b436e50b18b92111a857c051013142b63708718a157157c38c50a9882e105436e50a7835a02627d4c34d02023ea43b98146a14b06b438c50a3900a42863f78536a13f19c4396509d841a40543c78240a1370c941a0509988163d1a84bc647212b199432050938d5a1c62848c0d5006a01c2847c0cf09b942360828176a1170f9c19683a2a113192c163508787960342842c2e503c240e2841c1e11eb94206345868920ff16cc321507d8cce034283dc10702a941660ee806920b141e60168440a0ef1d3c3c250759e5e10ca834c4c720d13d761798f5ca0e7130c22350718ed21d42837c6470c8541b6205906b89861102834c72b20351e860718199007a1e82833c491011d1e8615187a08e7705242ed873aa0c741848315065896e1372831c0eb09bd41863548718a0bf102c220505d805e10c282dc6df0e313da616785cd0d263da4121503f82921db43b2503b8a36053a7dcc7591f71406e179868aa033140409150138e56162210bc2170479403e26285829fd712dc2244fe7898a03427f0c2cd1fd60a227e8c72b05e60f9a7e7c7eb0a6d3f2e20584309f8703bc04d4fab881610ca3d0c08d0f420a223cdc07d053e083c3cd4f2f8822103c36e42bf80a60afc04d4f2d80e23ed47df4f2381b200fc1568f2286db03e426e428b8f223f9c145436586ca1b541b6479b859a1e6a791c0791f95213603c903e9093018c7d5484780c63f0a422c0d71fc1110e036844290830b44807483980fe406241bc4ab1f9d20d67928f22906301b481d482d837e406a411c1bf2025208616a8fd080e3017c038417780f605da120c0630481024603c8090851301f4144417980f605e20bdc07b02f5023603c808c887f019421f424780c6091a122c0630489053e030814e829301840a4414b80c2052a0a6c0610299051e0308146811f01e4047481b89a2124a145c07d051511de03f847690233cbc7964805908220d23ffc84110211f5e42088048f8321243eb47a390921e8a39cc8390e711da641c87688eb321143ac47b38f821eca3fec7ff0ff91fce3ff87f28fcf1ffc3f347dd8ffe1f7240ac82d1035204e41688128fb720b43ed4807905a201a39ec84d0e79203642688148ff3213440647bf8f7e1fe23f4c7bf0fd11f7e3df87de8fef1fdc411478990421e2239bc8470e6d1e36423878c8d8f)) (q (ReplayFast.packedGroup 6 0x369291cc327068548de22b84631dc948d60118015086548ce37f837b0e1d48c6294851f126948be1ca8067245e373c917806d08b63bd2917c0c9018e1c3437d8586a45b091c3b9814ea45702e406484dca4533bd42e88f02a44f1bfc387522580da01ac33585fca4470f341ff52218ab21c6290fc4511dd14876187829a877f07041df521b859e212290cc32d073d485e106921585ba090a909c55f0a0d484610c8448a41f1314224520d817e02f4395868ca417103424052098e061cba903c2d301b21d72902c53502f50f160e682df0789480e0e28105029d480620d86dca3ff02e405b840d00b200c28fec5491ea147ee16a8246a3f3044c0aa51f7898218dc20d8482a3eb20543f851f386ee0ff28f8c06900ce08140b551ef907a200c2df51ed8cd647ae380872ca3d3142428791e789e610c28f2c6ff06fe1c328f1c42723c316b42df51df8aba168a8eec3731f2d3e6638183d30e611ec621286130b7d1afe30786bf100e170435d86c30e123e6419e46bf8f62210c19e86bf0e11476e0e99146a3af15948eb86c10d7a47663128fad0e3d475e2b29135239947561c8870ea3a71c5c0da81b300a2026a8e8c6070b5616fc24991cf8fba2022899c5ad226618928e6c5650a6d472e32885b10c4941fe043808520fd47261fd82f50d31471e7778dd308a23be28e2cdbb1d72114475d51c38fae20a28e0c11b06793e763808f9ca37f15640da51bd899e1a5a8ddc087010615642a84fbb88123eea8dcc205080146de79a8720a12b191c84a51b586321ae271fc6630d6538f671f8e3d032237ea8d4c555235146ce3768f42a363201c3d851af81020214189919aa35b1c5c16251a78102020c8d351ab8b5a17028d4c087010615cc2a851a78aba07fc0da51a588ea14da8d1c0870106155c8cf51a188ea18aa8cfc4f10aa5467638b81b48bb3176436e519b8c960b1284ac087010a42528ccc2670801465e2b28538a32b07dc1fe51938102020c2ae919183f206d28c7c80510a1463617a869aa317015404d421f843a087c36e51898dba087c1d150278952102421f902708ed461e25684090ba210fa8c2c1051f89460e03f84ab0eb1460616d81cd0eb945fe2c785931bcd45f61c2917b82720d228bcc6ef0e4145de07b917583a603428b9c0f722e30754068516f9c92118c722516d898a111a8b5c6af096e137a8b4cc0d07522b0a425c84b1075459e2758538a2cb183c2e38f419e821c228b1ca9707522f7a8b0c5ad0b89457e8a380d101060e8a8aec48d091637fa788c42508ea3c428add0e70c4d456634c91578e82210a8aac5ab0b622eaa8a9d0010a710d5607c80eb1c090d3e1a786bf06a9454614f8286a29f1a548a6c6231fc1452e01a848d011d45262f88250a11b0714846500da01a023280cc0452031451e04282eb01a1451606f8070a28704040828deea283026c32584e09f8b01847e2513f8b6a1c1436e513d817e02f439586888f3b0b3417c879d050d44ee0eb810f02a9125625e8494a273189c89bc3b3050a0e7289ac7f310aa1fc440a86530c4a1aec38f512d8732422a887c3c7065a0e72885d10b0801259e102855b12cd442e84285a6905720ac39050778b561702799c7f910011ff63fe885492f715742d04977861610024bac38b068525ce09a834292af08d41a0494b826a24e61c48342924f156c38c490b8ab6141a47bc6530e4123561d983fc916f0bac1f34891903a1f74885487189e2141a42cc6470e3118c6263868a892b104c22444378c6225ec03d807f00f212544ab84371272249c2ab890b1e66252a21bc43711aa443c4bb8939124e141c89686d31f0a23da24ad10f12ee216403b9077092a22441d883a9075a21c447b88b703fe0e1c4b3c5a70b42100484283fc892b259c83b910f12ee1b7c03f80790e32192c324890b12ea25cc2128494a0ef156c83b51338b7e44c63eb8818892b133c24a443791aa242c83b8505083e443c4bb86df00fe01e424d87d5101a259c8748973086e4354448512f80b210c221bc3b1075a10da896c3ab074e10de4388143116d10b6216801d086d125624a90e321d1235646a9077924e24e628f893891ab18c44bd807b00fe01e4894894b11aa156c48589571e67133486d87f10fb6126246ad129129618c44bd850920ee24e43f9856b10aa18c44bd86f10da6443c4bb8f330e1a23541c988f707721c8a895c7f10fb6126a894c55709e21422893c32707454496214849aa2470c9c1a351218c9e1c7a88ec3190d65446e8719102a2272054315510f8a4e24e2886c327220b0a541d151038ca618a287dc6cf0e3143c60ff83fca1d7156486e50e3901a1f5286ec1850a9d436e2b2853aa0ef01ec03f84e709e241da86ac6490e313d1618c84008c6713c42a64631a1ba255c7a2894b0aaa15cc31987f1102a436c86a86310a9a1b4c39690eb0c9e43444b950dba1ba255c7a2894b0aaa18cc3f8881521c53d1631987f1102a436c7a290e3a206438a7a2cf4512ea18cc3f888150fde20fc4b390e912e6444c87550db8c661fc43ed90dd12ae01fc03c855b1216436c49350d180fe01f43144f45a1a23d1218ac30306293d167a286330fe2205486a90fb21fe43ec31987f1102a4354878872ea1f743744ab85770af218cc3f8881521aa216403b855d0b2e21c435a830921f53d1631987f1102a) (ReplayFast.packedGroup 6 0x1fc32892312395495630888b2a48f192443d88b30752227492386010c06183c21b88c324a71bf48ea5247913e22cc2129246a4a31344879869f0fba20ba923c64910f601e41d8885f0752227444f871700fe126c3ee882f0d3e13242688f7b115d48d61e99208a463205c4138698a45f0c9c1cf522ba0f605ca90ac0ef013947ee14f87a6a3e31304176863b0d0d47be26381e10e5616128f4c21123f545fe02b8144a28b10a48b050bf875e0ec452950b78ab61422838c6110c161854675503f88ae257a806c3a305663dc26e1c0351b853f8e8e186989ebb019c0748f5c9eeb1dcc0a64f1d841a0b6c1204f1981d242fa739c991133610a44c94e4f89e2153a6f1c5b7006137562ef920e9b8f086c7ba4dc381aa40340384dbf833e3cc26dcc4bf0a9216126d9c55d1cad36be01b91449b5b36b45ea8521181136b628e852517bd1a160ee83e68d071a0c06786849b3b0a5416148678dd216ac8f7870880d3174490a401590ce005422d806900ce11349238dac926b15240c548e7837e038c7e2486b8f7a0efa0f2c0d703c9219e43580150a2e367408d8daf126a47c40fc88e70756219a49ac9350a5e0e5449f4daf8236393a6cec06710d6046c034816e9233072c456c51b029100569238014857f44a42174015802a01b46da82bf002a01b448c80c9017222b4915859d00da367c38c495f92be118c2348f1a92bf3c2c2378f0e923311b42338f0a89fb11a46c142bf80d221ac033811b02d50056036806710d6372c4af8014818f066406b808e802b019c0368023002a031c27e8501085e375a063c06700da01a408d80c7003e24646df8d9d057e36cc0c581a102d50afe033806d023624646df8d9d0172005404c806700da01a46d78101038a05243b787671b7e367408d818d0246010c6dc816b01720afc033806d1a3642926dfc06700da01a46d781011b7e36cc0e2903f1e3136fe01e806700da01a46d7810100d636fc063801f0316063409187650ed21db43a890b702923754050839b011a371c6e14919a25224624afc86b00ce01b44af8de31bc2117c7398dd69e3300f40c981229ceb1da43be4e739ce6046c00a91e9246939ce01180150ab610ba6f1c95f10d6046c6f14e55807a035c8384de39bc6393e033806902d5378e033806d00d236bc2cd85151bc5257e033806d00d236bc28a85230a4e48bc4af4dc785460a9c6e382651b7136de22a92509b4f0d344114da58e8601c26d0c2ad012134fe1068240923f19542e948a38caa0ee48bc486b819202e40118015114621ac48f8d3f085e156c26e4d3f80da019c495c92b1b96119c772492b88b611346e4491f9146008c00a891f0aba156c217801f002a34fc0a2838d12562464296893e9a7f01b40338d3f1b4e119c7274d3f88b611346d2491fa45621ae451886b0ac23c646d08d3f02c636dc48f806d00d248c4233846d1e1639cc2828515123136de2b08d3f00ce48c422d84530a26113448c85051bb134fe0b185a4914721ac4518f191b4234fc72a856100ce114c289859f126a058c6db4e5580da019c2b080691bc236bc2c685150b3e24d269fcf190ac201b4034845b08da39cc28a839502c624fc2d2852f1269228e72a845b1caa032405c806d00d2228c69f84711b5239d2451c86b1e3a14541c7838911ce0e9c451400381be0b3c3ac8fc50e86000c0384f1d9e3a395603680671fc648ac435917f1ca9493622c84651bad45fe2b081630b41395603680671b4e11349238da49b4301b46d0845b08da39526d0c06d00ce36846d34db78b1e36da7f1cdcb089a491c6e44f1d80da116c23392471dc93c6603692531e1b116c2368ef29b6b119c2388f0e9b3f119c6c1491f8ac201b403480671b6a45fc6d78515126921ae48f845b10d53636108884890d7247c0368023002a21ac233846d08623c2a69dc2d51fc521ae48f847108ce01b443592471e1d21ae48f846710d634ec6c68d9f248e165c0368d8320c1367e05c80c909bd24ae293851f1255363606480b900da3634233847108da3c3478e8f191b3e36a248fc06d00ce247c92a8de108be493292ac06708a611349238dd89097212c801525380da019c6f5cdcb08a6373248fc86b1a76247c03680671bd61164232924da48e375a6f5c0b90192137c9238deaa4770ab47d24deb8b2e37ac830806d00ce39666f2844d1bb9395e32587189bd701b40338d1b089a34626d5c6fb0e15247e03680671bc611346ed891f1b3f008c00a8505085d247e033806d1bc611646f584531bce347c6d548ad8d52137a435d24d245e257c435852d123d21ae9268d3b026e04f443583af115934ee0368023002a367c69d8e55086248ea69dc06d1b3e34ec72b80c90172396491585971b513966033806d1b4e11c472c4d9f88b6367a6d5c0c9017236a683084de9b43114c6d44d9f80ce36ac0348d9f249a494c6d084530a2e36a42cd8934a4a7019c03481e302d549362c5924ca4a3113c6ec484580f621122fec2db203d17e62fe86d10bf141c60cc9070a49f1b9c38f524da45e14bc291893ea497083490d52258e024892922c0c9004649128c2c1c5230949262ab8718a48f008c00a8430a0e3023c8388122a48b191c2415243a46e372a913c37f244d490637d870ea47f16ac2df523d8626100291dc06d2476115c2318e4ea47701b40338da70896))) (q (q (ReplayFast.packedGroup 6 0x4b4e38085fea5a326dc1d58b00a5634ac44d852cf8c1231f493bd27710a14b360eb810f03154b2e1dc8aeea5933c9c19185b11ef149761e6925ca58f0ebc1d389dea58b183c34c527f937a0eac583516fa2de49fa961c3c724314b062608688940f148450352bf875e28da95ec521167144268848818a227444c95052a9a55249e295dc3b324cf05d41cf5205a40a499a95cc3af14454ade40b92b5904e1a5a959c4d30d2d31f637786550e3d31de63b8c7ca5630eac57d52af87b60da2956c281056609fa955c6fd0be945be1d783a713b9368e8b78da298ef195463b52a9875e0e9c4f052a783de0e4c1fe49f7875e27da952c6530cb6335a63cc6530cb631e2951c6530cb62d9a7c0cc05183e2f6c6108f8117f14a8627591cc9f0313ac8e686e71f014a7e294851f16654a7637d909ea51316b494491e2a5372d4c2958b6ea53316b494485bea1ff43fc84f529780b610ca94ac3dd24314a4e36a839ea5230ebc4e0528f9e6a36fa7c0cf810e11444e2d691130fe14a3626086b4a45748ac0b8528b86220b22944d1310c5549d693a862c98f7194463d5287887a174a316c5b10cb618b2942c805103218aa941c30b05914a062a786cd0e3149fe4dd83ab160949f6881865324f720544298720a4f326fc1d58b08a4ef20fc8015275900a2062939c65522f149c687f8730a4df44c42e050e7a1ce440a936caff075626d2935d26b075e0e9c4e7526b935a0eac57b52698c22478a933c9b907562c0a932c52318b5497639987310e0247c292cc6fb0e61481e0848144a40b0e9c1d789daa3af0bb434451d1802a03427b2cf650d1942ee06b90ba90cf1814433491f8dde247a8e5c079240d460621291d0a2ef018c8c04fa983923ea23d0c2cd0f4140fe264903e9ebb02047ae4d9d8c9236726d0c03f1b4136de22e8db69b6b116c6da516b8ca6475a8a4c1c7240925ee0fc897aa0cf036c833514181f645aa86ec2e522ed432601e90c89083038c4204839895220e241bc065106d22162ac8884a14f155c92c4db983b636e249ac1db1269031e01e80c69fa3180c83b4f9f85e245226dfc3b91f2524ee0f08fd0915f03ac8534895826a477204fc64b0c8e165404f80bf013a026c43f801d090d027e32586470b2a1214241887f003a027a2cac82f1122026a15ec8af057a165432386491129240e242848308324372448c01b003a223614d80cf0905222e38b872d0e661b4c1cd854e91131b0429e4885830a154243fc71710b706142a786db074520be05e80bf053600bc2414595857a165445747fb8986034231ac4c70c530bb40684595875a1654481807f00f218a48e5888c8c53240c03f80790c96472c4b5459592fa192c44942bd915e240c38b807b00fe01f4314882f0ac2497431a88850a76253443f87d50fb63cd43fd83ad10b6224c0c282bd111613442ca81e3036a0aec04980951d023a0c25f9140857b158438b857303fe260449d81b50de20af439183b31ff921fe314807f24ba240c38b807910fd221631489030e2e01fc03c87f10fb621fe8798499111613242d381ff10b518d641788af0c9249742b086290e2e01ec03f83ad10b622443ea8f350fd614ec44481851b7e221427885530c6a443c1d0887f07660f347c988989b7f18a46df888b0a3a221a6dfc71703fe169c0da80ef23a5224631488910c92240c03f8079093636fc21488849b7f01fc03c89030932132424d841f0c5243cc44586490e2e01ec03e85a70a1e242c0ea8f9f09e236fc70a86351c1920be457882f24bb49743249263874e0eb4440525d8c520e9c47c487380fe24ec793894c905f22bc314890324c6222c87987d90faa20fc79a87eb24ca20bc439926924ce0f3439883ad24b949a638b81850a9e154436d8f6f073e0e8c1d9863512763fec4c048738c9224a428e893a905f18a448190f324ca1f7441787d50fd6134438b807b00fe21cc92c92670c92260486d894ca4cf0eb403d807f1132436c44448738e2e0f3443987310da61b547b7819f0a114996314885aa31b1b541ce4873879a1ccc1ff864f2319216e1d783ad10e6192442d52638e2e498610285a0a4bf0ebc4394891911a19244b4488b92b619241d6888a8c5318a4448807f00fa43a4881897091232244481525d8dca1c0437d8437112e18243845109907e1c22314c3a7120601fc03c807d0c524424315525b83fe477a92cc1851c9d495e36a8f6ea4ab0c2c7fe462980f601fc03e86c10b6216b421b88f30e020f3439787310c9e18a440e87dd0fe643cc29e925512a9240e4818908a4ab15cc4a449039206495244ac3ad1129495692a83ad11054956325890ea4a30cb41b35247872a1c42481c3ad120619244414903875a184448152318e2e4942481c883121a43a440c8815107e214c1d783a710ca238418589031226400c29792311ffa241a481c39108020fec48181ff076648c47fd8906a4630f3448b48af913e48c443d9247118222bc459842500fe01e426784990fb21f5c30882ab0b8d48c603f80790c9248c2928c5070da61c32923c07f00f2491a457c07f00f222bc46092478c8e48c645e889f1166472e874881d0fba109424d48afa48e22f445790e9116522be8e5843724aa491c45e807b00fe207440b87f3104e1a643278653118e47ac2b0853b115215cc4579251113d472e92a9247117a) (ReplayFast.packedGroup 6 0x47847b28624a1c7262c23989b9135626d421485ad075226a48da86010632447435c864f099218948718492a36b26ac4da84290b5a4a642df82a924fd216e2ac885a8337008c0cd8dad875e4c926a2c4192401223618c89e283370ebc0cd43f78b62196c312419b945a4c34011847303360fdc2a283a107460ecc36c832d1b5a16b41d890bf14aa28f43798d450c9e196c9558a4c87ef066c011905b217d066e011819b0aaa0ec42958a48833728b401184730b2a1c64367839d1b5a16b41d9888d08520ec452a86e7236a126c249819b09920fdc6a2c7211f5a18921fbc64f0d6a0fdc2168d44a36b1b9c3ec87d50fae3cd42df87211ecb1804327911c9b5b0ec4525488d876229022cac3ab1ec9087644688910b2a371c0438903030a06d406780cd08f208642a781b71eee0874369815702c607dc1b583e6945b008c6d691b5145a4a0499bc3ad13254cd61d39333875a29aa516c28508e62c2c59489ad164a15642d690d320b620645168b2ca36b0ebc0118dad1fff0ec45214dad80460a142398dad236a4a04998928126664cb48698819103a0eb43eb87dd132239cc7ff53339356262c4da842921a60abe40c881d0fae1f748a282af09354cc64dc932f875a267a996c3ad133546d66d6802323694ca626080d0a36b0a1423983af23694c9e3829250a36b46d4992c3b1149d46d61d88a4b148210a48698819103a1f5c3ee8fffa3c2124c30084c9236936b67ff8023264a16541428473265236b4993932b875a29da993c3ad14d229cc993898e9b5b26a42ac8185036a07e46d653299ffe008c2ca8285074e11cc99483a9149d4ca61d48a4b1482262c993c42921a615640c281b71032153c08d87e509ce140a992c82f24be120c017829b05c20bb435a84dd0aaa416a92fc4b5098218743584fff80460eac1d78f65876228fa446c02b005a22324e1c0530131008e043928113864c947ff905b0a8a0e841d1832d24be3d9494e848300460c5406882c501de187435c4f65a64a3d941f3525f81760334241801d0132497a7ffcfff25024c9c938926aa64f3ffc94089c31eca49aa988c24f0bfd441e18782c29fff270c9409325262246341f0910724e24c9c7ff89df0a5627527ffc9c325024c94988918d07c2441c99391ed074e3ffc4de5107810e155487f84830046034418a84d9220e0b12993d31124e20eac1d79313960e14ac57e5311a502270c7b293132622277c29089d0a6230e9c98889bca6274a044e18f6507560ebc9898b06a64b02f4067830309060b1400e80989ecb0c4c4f182c3058a014c04c80bd01de3d9298ec3a713654a3616182c50d7208dc0778098a513451493fd1cf093549d68a2830f04460b0a7ffc9b513564c644db49f5875e27d27d1c3a713b128964d583ab15e927de2aa871893c712d494649c989f206242a749c3a4fe0c4c9388a252502270c4e4927f24e24a244fb8285250211cc2d690d3075e20644f189fb145b1f5c3d849c3a4fe49c418989c3144b4c7c30e8fa2940f13348c049c3939249fc938928906260a149408473138628945038a36944b49fc93883af2511270e86983af103220743eb87dd264a16b44f689ef0dce28944e18323100a13a44f24a25878e3ffa4e4d27f24e24a2494089c9075e289a4e4d27f24e24a2494089c9075e27ca4e4d27f24e24a24142928108e64c7482d854525864c7c1d78a2d13922894191927509d2280a98ed27f24e24a2494083af0a5a28aa938c3cd24e21cc42a29256a51349fc189828508e64c749448b29165e434c40a8853264e2cb482d85550a8a2c8c96193290c9e196c3598617164d4ca657186f30e3e159c58f532788e60a1459490d310321f5c2d687b116154a2694492bd16de416c2aa8b530a3a2ce2944c313050a11cc8698819103a1f5c3ee9289264b10a48a2849b04460224164528988e60a14869881510a62c749448b1b20b615545889325263e2c52992c65b0dde1c7c2b38b0ca51311cc3099288a6471b9c990c6050e114c76239927f164a2d8c2968b6120b615545a7931d16b64c7e30b9252a63b2d74142865b0c5a1bbc40a88530e3e159c59a4fa38d721acc25a8fa2a637219c60b53198852219a98bc3dd0e061cc293fd28124d649fc142928108e648141d383af13ae27348698429103220743eb87dd228a126c111808925c14aae30b92aaa62b0c3c35c529f99a21474650527fa50249ac93f905b0aaa4a7a93fd28124d649fc98883ab2627148457c53118a4226ba94cc9ab136a10a494c530f865a44fa965d2cb16e136b66d68af8a61b104c25e8482a6171b6c1cf52818ab20614940508b8316422a984c6d5074546368c68730a60f3de4950525f861e0b127b2cf6521dd217e42f83ab113922f692f88bca60b0e9c4315303896a167a980c0871e56141c284840d025e00c297fc56b0a6d4bf6963927ea5f7180418786b6a5f303341f34c878ace321a97bc8190fae4782964cbfd183230245f78b8309d64b2297ac3a717b94bce1d38bf4a5e30e9c5fd52ef874e3052976c3a718254bae191833c8193008c06452e9874e2f5a973c3a718494b961d38bfea5c70e9c5fe52e1861e0b2296fc6f307721c8296ec6ed0e1107ae0f580d0a5b715ac599511396c22dd48898b56a5b3093c2fc40c98192122296bc0f903694b563f988550e3d49d62d886ef24e9)) (q (ReplayFast.packedGroup 6 0x478a43cc7eb101a21e29b6cb4f16262d0c5ad8565099a196c790536996b22d8c58e8a0716d520be011882f26d63c5c9b4536b896a12129b4c485090e033c06689e3005e00b414d9368a5b30e9c96c53698632167c2ae808aa54307e48ef4f17804612146d6c30f13c5222e23992a111164b8c78b8fc0911711cc950852b1b5a0eb43738abb0c5a20f430690028c5b16c427587ed102e20cc867888b0c594a8692292532542159429587f316d24d9e42a8a2ca4a7494c57e4f17a54215943f98855145a0e9c60c4a2d8cb61bbc38f49a98cb6108c2668f16905f008c4178a2c8d8f4d9c27586c7075a26a2363c5ad0fe21fcc40a90d3075a0a148878a6506461bcc3635367875a2ad29b2c3ad15914d861d68aaaa6bf14ac1d68ab8a6af0eb45565327849e4c9a998c4eb0b5a1b9c95085650fde1fc43f98805102a215419090d3226e3e6a98fc52b16814b9e2958b4e95bf0eb456f5299875a2b0293ac3ad159528b6516929924e94b661d68a7aa5630eb45385275a4ea4c4a94cc3a7075a29c42958a7aa5130e9c93fc3ad14dd49d6929852b24e30ea4529525387522922922cafb24030ea45234f89874e0eb453e4a3f94aa0ea45844a2d804628b418989e3090928b60118a2d1f1228fa845c3b306420e727c4c4730a5a3e247e0c3a718113e2697692e325421fbc3f887d7102a434c1d3828524ea2f32721c3a7180136b61d38bf2947f14b42948b56945b289c973852b074e302a513cb750a562d620caca27032a36b2513c023031a121425a84c121de0654902488b850a222a0cac3af032926ae14d839c93532ad49508abe931f1b2436585f4832b008c4178194911705d443fc321074520be4468484832b008c417818d08e6121424380cf017e0334016801d081a02640a28195050a022a0cac18d21a6207495883ab0fe6433c57a8195032e10a46ff408b8316022a43cc3f7168a4a845a8482f831a49b2045d08b0741008e0118717011621e4824887f105e0f34935487990f2008c325935f0116222c32593369207146c703488b875e21e6011864b26be022c10fca43076226b2045c0230c961c5c3898473043e47b44c7887f10f2022c1d78a2713d628dc98c8a2e8117022c4dc48798046087c38b9049105e0f34389898f10f226a41d689aa90ff1c5c43f89030982222a4d5c64b13560e9c53d49aba3da192c4d583a714d24c6453a49ab8c960e9c53949a98e2e412441783cd0e26263c8f6864b08e626444d483a9160d26a64e489ab07520abc4d490d3050a21fa4d5c9ab240221fc41e828526ad27261d48afe932328b4529482fa48a192c0438733231a1304339882f01a1263e37d9259253a1cb424191f70832153c1cc86dc90f3008c10f83af076221e24c5c3cd231921e6325887914a649641e6859490f3192c8f68a2c843f008c325935f043e4cc43258dac843f21e41d688790046192c9af898b132228fc4d280230c960e9c4c7821f263e268a10fc0230c961c4c922871713920e9c4c7821f131a1bcc19185ad24e2200439e84e9132913fe2d6833b228a13fc7d84a3f875e21e24c8c0230c964d7c7c488789317192c239898b0b5a264421483af133a269493f83f68d6f0c6435b437b865a443c1e386ff06f6371c1b349918c960ebc4c8498b8c963e2243cc0230c964d7c2398879136a262c21482af21a60aa41529288855f10a4157498b876226aa448c3a915e9087e38280872586443c2a58891043e4c3c01848798046192c9af84731496290452a92d9131610a47e09361075628fc43c925314a521e6011864b08e60af44c58a4b148216b41d58a3f0de610a443c871713921a3c94c864f0d4213043128483103a205400e840d0fba214c0a2849b09261c7c39080db033a12941dd83bd1f4a390a94cc64b149629049b0842908e60c6435b84c909264a643ec4fc18c96292c2d68fc1149a189493fd27f10314d8e2b3871ea6bf1c5c10e887e936f0ec44db49b5876226d296cc64b0e2611cc5258a41147a10a4196935f0e0a4d8496c84c123ee120c20c86dca6c3185c2968a52a5b34c3496c535f8c96292c2d68fc1149a189440c87d70b7e18147b28a52a093061c1f090490a9d4d763fc883a9ff316ac3748ff8a6b70c8c37b873ca6b31ba45765357902e434a943c5b10cb64a1a9aac31907f54d4e2a586dca6a329ec1d68b06a69f0e9c5b0534d874e26d29a5c10111cd4d261d68a72a68f0ea458153458752292a9a1cdc724a14d0618c86b4a67b185c387533985da0e7294cc7d724e140d618d9034a4e3184c8f14f658dfe18747b24fc19f8229527b2c37f0e1d066e37d872c8047008c0cd9299267a49c499c8f64a67f0eb44c7533da67249c499dc98b075226a299cc55921fe240a990c49b239e171294cc02303360ebc938859481172c5c5278b5d16ca10a404585ab09361f6493fc7d70c0e16fa900cb15162639ce3749320945b292c52093191499066e516885b0046066c739933713592a5654a83ad165139ce0cd80231ce5438e32786b49ce70ebc7ff419b945a216c011819b21c639cc99751b5875a268a7b2c3ad074e263a739c023145a216c0cd90e3236a438c98683ad08e6266c4d189a51ce60e9c82d898f0a8a443c7b283a30742263442786d907661bcc390864f0cb64aac4ce51b5875a216c88ec52113293d962d68803102e) (q (ReplayFast.packedGroup 6 0x2d5c5ba85650b2a2da49878a8316c22bcc36a8b3d1e4e1fc43f9881510aa434c89b8f92937f2a4c243840d0832008c9098a93090a130425a8b85160226fa5c2ca9300462e1461fc487083210349094b8581922e12542d271160d26fe06492c6911b15ac2b28c9881932a4c011888d090a13044df91ed213e1ccc36a83cd090e0074016802f090a03245428c3f019a11cc0c583a3050a434c9688819107e39ca542c40d0832484c93649bf9526121c2068419111a008c5429213090a033c243802f098212d4580841b005a03347b6808708e6062c7bb8c43076626fc52c89b7936e29324dfca55076226fa542c88d1526121c206841900461b8470e9213090e106c20c802d090a130406680cf1eda11cc0c59279150a36549684e1d9526121c20684190046484c446926c9b5b371c1ce49c99392292a621cc43172b0e8c1cf82eb053522365498023172a1214243840d0832141c38b888c972b2a4c0648023075e1214243802f003a2e5461f83a713aa14944e84d95a61e0f9c9498a82987f157c9804b958ab64c0a5c7c46b08ca11647854b8d8db20e725c5c527192126f685f89bc970b0ebc8da43f78de216b432d83f7087a181c40c8a998ffe174a549c9a9004526b62128a5e9353155c27885072252103489746b78dc2192c924462d80b6015c286408ba5763e6a011c08b004626a454a40238c5a008c35b89ac951b18741c8831904f51ade24284c1096a187435b4a598cb60fdc7d69178935b008c242862d253a121c20d84c11eda4aac0458473032a4cd45908b2f164e2c7c2b5859493231b7c19686ff0db918b64c8862d0116008c7b68485090e033c25a84c1005e00b400e841b081a2c0414d89ad14b22c041d68a9694b312d42608b0108e626b40668a5924b6062c1d186d515062a4a52cc4b50982443c4d680bf1602026c11e8a590dda0c8c25a84c1160211cc54c8a830daa0e741d183b302ea2e143f68a8d0a7a0eb42768a8a970b1edc41e83510e1208fc30085f8951b0eb45464a9996022a4a52ccb8f172a2e145c58b8d14b2089c2b28eb11d56124470f4a93875a2a4454c8a85152526b65808b2d1ffe26b492d8b230a4a2c7a580c64b21dd2646011808b13222c0424283ad032a29aa580c3a713212b4e1f3839c950b1b9c302910907ed0e9619683a494bf3d048f049918116008c4c8936b254249aa4c8c08b165a008c5908473164626448f68b27164a39cc41e87ed1e4e2c7a4c8c08b1646008c5908b2f0aca11cc592859513222c9a521c3a914852646011808b16422cbc2b28485090e2c2c06780cd096a10642068991065a44fc2668d9493232cbc57b8ae307ce0ee42128f048b2b0fdc7d68a2c8117022c01189910b29289e9a38a4e8b2b165404591ed0c5a289c60f8c0f179210a498d4a27811647b42ca83a716ba2dbc58b931916c91656045862d0b29264694e84848c5b008c1e689910e651656011862d26d6022c24289a90b2920be2748c8c8b2b165452f8a27105d16562ca8a5f8e2e167a2cac595144f157487f49a98046065424249918982121243cc595105f0e9c1d7933e8d8f0ebc99645958b2a4cea316c08b262e47b40118473090a130484f929d0e661b941e6862d0d8e192c417852b0a420eb454e482f874e4b22363c023011612142608487005a00bc00e84b513c61ac498b80cd02aa033c187829b04e609d40b79317019a427c0aa86d5028a05c487f81a3074518b62429313032a0ea44c841958c9636b204fc3ad075e267a045c023032a1c5c325809f090a12d42d180cf090e00bc14d802d019a08140fc808a813f06543258023090a121c20d84c11eda11cc04f92ab0c5a20bc3638879075a2af45038acc90f30eb454246c7875a2b12316c023032a121c20d848509823db404f92ab0c96033c017829b081a12d423986c710f226a42d68ad306f6289c1d68b0109d618b452f8abb06461bcc9834b019556281c5574ad3a51218b453fc3ad074e29d2513c3ad14fd26a661f89a90c5a0eb45614879944e3c5c43c4a53961e2d045038b44944f4914316888b96020ea452646c7890e106c24284c11eda4aac32584730d8e4da23f0c1f703711b1e243841b090a13047b692ab08e649d4154c3ad15a5027e0ca864b1f0211cc01181950c96027c24284c1090e103400e802f047a033c14d8a27055203343898a531116443c36386e71c3a13ac99883ad09ff16b45408a5b08520c8c39e84ff0fc2140a70ec52b26c1222e017829b083610647b6888b261e0f9c1ce8c438daa2a0e30c85f494a74d7c9b242a995060aa45ab8b1b14a62d2c889856508520a9475542a998864c7c9988b1108520abc86982a50552387278bc6010d6d310e5249331148d2a0e9738b60944f289c94c852b15bd06560118a83032920be5ae8b53162e281c5b24195832a20bc62180231e2e4dac94d936d24b64cba9b6d36b2542481294dc9b9149e496c9a34c43905e310c7c0d29b1f024bee1d68abca3c72ac41d68b46a1172dc41d68ad89f0314ac65fc3ad15ad310e011882f090a12d426090ef08e6121425a84c125364bec1d38f80905f20bc0118a83a4be121253fca7f0c5a2a0a569cac115a6281c544462d89d616c432d86ef07ee18b440c884f100a422c39049a9996e26a465f4c3f987e310c62485650dde18b44278a2c90f34da49b688791002) (ReplayFast.packedGroup 6 0x15941bd93b50e46213c40191ab0c021c4257ac391140d2b3e7f491aa95373e14369911494f33fec7c98b9c94d33fec7c98b9e94a70e2c10e82ab149a478c5298a9b03ee4dba529ca6914f2194c5298ab790a61d045d14a53a68e294a54dcf5b169129e654d83ad253529a655b83ad169929361558a278dbe0c9c1c393730686069c0cf871926de193210ec2ab07161b7c0c28559275e1c6436d83a3073e0f2c8e9821c93932ce4448c51d16511e7e1fb86530cb64a8c1d68ace87ef4ecc7d6872485570aac9a48f9113910aae1c582ab1f220fdc3cf88911f1215941d383a9144e4a4c23a85951efe2932448c8910f3f2c242b28af50f3e29e453b84750b2a3dfc53a479f875a289c95585ad08ea1bc42768f270fde1fc43f98805102a2154190862b226e3fea1fbcf91266a4e5a155c38b266a3e4415583f714d11af635e853887ef0ea41fb83a70f3d29a61c593351f224e54155cb0924fe29a415583ad0f3d29a65348fff14ed0fde1fb8a4e85570eb458142a18b5a1a6415082ab24de4eca5d1c61125652e5e1d3929294a72e8c6448b970ca6294c1d9872497471bc47fd871f0766194c5298ba2a7574eac5824f8987523e2452a4b099f122c22645c5650ace322a5cdc6f10de62e6a54dc56515354ed637886f315c93d062b28f40a4f749ec9d9c5ad0c4d3f5632d8fd4a7634a8c3288b6aa66b0e2c2ac8185275e1b4c36d8b950746006c6e39335043a30fc2c388b7017e0e0404d836b02ae06d28c4d189172908762ac8185043a15429d7c559030a43ac2a98c3f25414eb61d38c10a7570eb453c53a9a3861a7a9d3cf83098e49629d2c4bf0b014e8e5fa83a915594e865f383a9153d4e7e8fa86249fcf01b47f3539d87be3e0c17690f687170e2c7bb818522254d261d3934887170e2c9ce83a70a464aaa9ced39d273d467e2af8185233d4e7e2918af8a73b0eb42918a6ca73711d42495345a7360e9c9a2539ba6922bfa9ccc3f7144d4e5e93f939587520e9c523527fa4fe2bea1c5c38b24820c9c36f838b0c3a0d041a1864d1ee2069c38c5393874e49129c8d33315ed22461d3889095eb29a41d68af4a71f0e2c920538d8fd620029c5d0a908914e261938f7107163d8a9b9c327070e4dca9c3c4cf09254e169508552a3a7161c05f81f723a54e0e06684dca703193c2b0819a89c30334270537f850a43da9bec327129525ce1c28972a6f712fc24253798ca6387a9bbc473219d4dd655f83a918114dce7b8834095632fe41d48ab0a6e330141d48abca6df0e447a2536d80aa06da9b4c65325bd22de1d188b7073d4d9e3f99366a6cb1fe4412535f8ca2336a9a3c6530de61c7a7bbc3cd1eed4d0e25f8482947f210c40985d48f3f28fc7ff8890850f083c39c879f050d21fe142887ea6770f3499d533f871e05ca99dc38f23294c4e6239313197a3cf466e5335836606dc075809aa663443c6e387031e2d4cbe027827ca32f13ac8cb515ba2b61c22996d2d915094cae5ef83a71659290e99a8a4315ed4c7e19186ed06a14c6e2978bd4a6331ba45b55313997a13ac6365307a60e2d5c2948b2ca60f14bc2968b22a5df3fec7c98ba0987f030461f4a93a5422a4a973d2ef0a5214bc97352ef98aa14b4977530183ee06cc89d816c98ab31542938c6ca5ff0eb492f52ef8a3e3262973c52318bd4b2625f90eea2271bec1e690ff1f06131c2c080c122254b1e2428a41897e13040cd48919122290295dc5b10ca2189a958c6ed0dd62b9251ec3a914794aae52283a915f14a8625f8586a53b4a6c5a68563167d4a6e2b3856516614a66587856316192e9623a8ba4a52729441d48b04a513074c0d952798c2a2db293ac083010a0e8292fcab520162a9a92ec333066a00c292dc083010206da92bc6ed0dd62de27bbc3a1073e021436a8f76a273495c87f512f879a0ff2889c1db187d3dde1e68f7707424426176872ea1ff0f3439850ef881a120a7ffc47522d50aa62af82a89f3716c432d913922f13e060fd83fe8fc304dc3f04f5b875a2aca7a0c56717c53c5e1e3837924a13c160ba8f3c9d63139c2834eab8ad6493a70fd1592005387632a86090d2d36562fd85f7190f13142204c3f819607847bb4ba589da15ac89a8536970b15ac38f4a71875a0e9c5384a7f89da4bfa529c6ff065a0e746e38ba4940f186c7ad49bf865a0f741ce498ba21e0f1c9a1488b887a247a0cac40d090d027e92e898a804703245498485098212d404f8b01090e103420c80232426481204fc09f01922a4c2438485081a106426084b50046289c9a087170a0d027e5498485032a03245498023187e027a1fbc3a726550aa609b850e8193008c064855b0b3e12d49b5848309e2103448540c9952603242428487003a106401784c124be192c11e80cf08363db4955899104a24a745468473137e0aa4503936914a615942ca888a85530aa41fb8a7f0b2a159494443f787ee2e141d38c02970b29641dc92b0937f26fc5c292ef174e1654621c3a718192e9e2b28c86937f2d8c5a78b5b137e2cd2503cb5915fa2ba45038b50974b0e049284b9987723fea5c2ccd3180233345d28a07877229621fbcba707ee2e624dfc5670b2903260118a930192156c9b5859e819303242398b8523da26fc58d8b5716d2281c5b04b859526121c20d8419090a13040648f6d00461b8423989bf1696))))) (q (q (q (ReplayFast.packedGroup 6 0x13b48a9871e94b702fc2c44a2787c205f41cf467387be19cc397497389d613b462f462b87be44241ce44ff8abe1422150d1f51e7907960f28a2705421b6c542862a854313fc15081e50a4a32dc54f44ff92e613fa315c1e50c560a82526c3b9139118ae296852518ad13fe15081e50a4a4e82150cba303cb18ac19381e505424bec5a942a18c561b6c54282a1149a0794315832d14f20eb45478a5b15561bb427584fe8543293453381e50c560c9c5248b5905422d54532879e83cb18ac36d81e5150b157c88a41e583ca18ac1938a4d0a562a5253cca790c5529960fb8ab883cb14bc0f249398c4a47d429d41e5949a157c2d6862b065a0c8436d81e512722a145608a65154e2ad437c84ed100a1fbc54e925e958307943158321064e0cb42d68a4d12721b6c54283ad0abe2bcc59e86f9169613b440287ef20162a760ba8137200d2a160c28f77275d24e60f292d90c560c9c542462b8c5624e497d85ad0c563de47ad8e2f1f02443c99882851b8e3c5c37287051f122a745558ac1157615ac32d8cb90e3d3e261d689389f03157c09b838f2601378e2da8de29ef307949734f6f830a0e7a7adc62b12961e7a758c6131e85022e2b5808a9d3f107c7584939927218ac4a58cdd8a4e2cca56fc527193524e631581e516ae29340a189388c5714bc3154a89878e47ca540c3a714d90a8632982a0811720f441d87ed1e6a022c29c498b86ee262a516c37726a918ae74f853303ca252c7ad862b2662443c9618dc702ea3c5c3828adf0aca2a0451687f325fd28b642a83ad15ae28b45684a818aca2dbc59e8b6926ce402a315ce9f03ca252c5448cdd02ea2a0459e89c920160ecc3f8839d102a0a143154cdd8aca0e7c1d183b3050a4bbc4278851102e18ac1d68ad714ca2a9c2d684ed1b5918ae5b785ad19ba18aa544cf5b1d3e07944a58f6f1ef205d4540ca890a6613b45404f79a6762dd27b7cf6f15bf2b7c5ba4f5b83ca252c96c8a8583ca2a1274fca4d03ca252c7178b6396c62ad2725d2e3169538be0c2839f0dc213c485393af0e5246226e7c231047200c2551cf4304463daa538c3e705e60bbc2fc4a4d83ca29345648a71064e2e9a538c1e5149a2b245388c1312e62e9a538c3a9159129360f28a4d157e29c45514dad86461bcc4024cdd88ea2c6a55cc38f1e8929362948a4c94f3299c36d93ae94e30c9c52681e514e2337453c8ab921da088c7b88175188e4c4c9c6914494f307949ba8a7194f229c255cc3271571334e1b88f62997f15948cb90011f2529360f28a97156e29e45264cb99f5a189a55cc1851ee23daa526c1e522c5289e55c8a4d064e25cc5134cb7875a2cd2644c3a715d52e8e0f28ac917462e9e1d68b6097470c9c4b981e515920ea46094b9b81ce1e72150c60f05412d8e1d68b4a961319ac8f686b3210a1ac2152c2270b5a46ca150c2a1104e200c40b91ab054a4eca565d2f727652af6073869505a63e9255bc3ad1659299e99d8a6695470eb45ab4a9b875a2c8a549c2850c9e189a544c3ad154d2a0654085ad197d2a061d6925f14ca08743f74a79864e25ca533d37d0f3e299c1d3937d14ce29c41d48525148929c6533937d03ca4b649384a6794ce14ac9be81e526a1299e9be8a4294bb2efc5ec842510cd2956326871894a70ea453048d58dfa4cf2448d38d22c1124e7c080d0855743f424942299f9e20020f2c2ab0452079455c8a4d0452079465b8891064e0e1c9b98c9122260d0c0ba8cd3033e23544e44a4d875a2d3a513cab9075230021bdd1b7104908a60f28229157a0dec1d68b5286f708a40f2832706f60e1c9b98c95068605d40c2819f1972444c1fe8cdf076627221bdc22903ca4dc2157c32d1b5a4942114c2ab03ca22448898a27149a294c1148a9d075a2cca114c37b0b5a13b42b58a5504520aba52ac4ed075a2a0452d8475043a4282157ca4916222c8c23a84290a6e0abc3f790d30fae0a948b04a27944e2242529d3611681293656083ad16b1272637884ed0ad6454c391489183ca3e443cf4581a4b24e9c2c0479f94e2494a1c5c6fb072a1c32155c559030a1b7c1c58f7726e61c64155864c8e4b4a949af8ce287170e2c0f28a70871706140f2938924a50aae0c293af0db60e7c1e586df0ab21c6454991d3110908a62af8a9a843b0c8c37c880483cb0aac1bd838b03ca3e441148b9b043a2e9c392839303ee0ff41d98723109e1fb43cf83ad158a2a7c52e84ed064620cc2d88af515851e7e59a8b5d1e4e11d45894725a6ae2d0a114cacb075a2d8a0f2c2ab06f60e2c10e857f14a6293452a856503ca0e4c0fb83fd076629e442787ed04520eb45518a610de213b419188330b56281c5664229967227242af889083cb0dec52a856507d206341c981f707fa10041e5879f075a1c94114833b1d3e392c099907b1cd606fc7f781e51b9e38bc079809a8f3f0e4c0fb83fd076615941bd872526de1e7a392c1f726de1c9252ad08b0b5a29541d68aa91512299c276847514d30c8c37c8f791e4d29562d68b3f14aa2c7423a8f270fde1fc43eb88150c560a948b09145083e0aa459749c99672402c0ba8f8f13911e7e9da872310a61d045348a51054a2bd43cf4a698ca62e8a392c39303ee0ff41d985650b5a0dec58483ad0e4a2a945318a690de213b4191918e8e4b194c55b872496130e4c0fb83fd0766) (ReplayFast.packedGroup 6 0x2884387883b1e6a210c3a0883d10060c2c75491c71ed5493e41d8f3510861d0434b924f1f4e4b128e3c65327753aa614e86e713aa21b443482230b8246ac2d48a1d052a43d4887864f138e1a5c9278721258a07341dd8fa68f631c3c41e88031d52288430c8a1b0b561ec44f34f6b9b3a2872754c31914421b9c387883b1e6a1acc327872107660c641c783fa9c632884373870f10763cd441e881710de00543008a190c0a183c50d8a1f06321ae4359864f0cc619bc3908a1d07664ecc14293de95334f844cc470f953226649ec8e31143e471c3878a212006183c50c470f95ea0e443878a1b0daa3dac4d98a19044e180c75451c79c62287c38d86012006288457a8391143628642d5865527ce0bd413a8699104e20a440187ff0b7e247c20f843908a2112c8e38dcd09763d4a9f3c6012006288450c839115324f649ee899927cb089c919cf63136538c671886010c3a400c5104e31a7b2286418c8a991c623f76303861314362bd45104e319332400c510839124660a0c7ee8e30a7b34f6450d93e5143e4f9c5108e7314314f9e18c822327ba28629f2d3d91436088c32a93e314420e4450c860323933f449ed88030766209c8e453e38c12400a9ecd3d914314f861d689b2a7bf0e841ff81cf11ad4f6657a93d895330c2c50c8a9904464f749ecd3d914414f76437801515ea0e4450d83fb08020ecc0e993db143e187435c86b305e6235a9edd2731fd23f4254cca1906160b0c9ed8a2115ea0e4450d83fb0dde16ac1d98a012466180430e8a1f24e6195421e8a9910a148ce1c88af524654f6e50c93d98c26400a919d2331e5209ea9ebc37903ee0fe29eac36f1f2d426e1b7909a9f4f039c2528fa6a77716b440388152776170295bd2b70c494f4e40187e30b8e0cec2814fc7839e020c07c8fc6a7a3072c28a9334a06f03d403381e1206d4f3e08181bd02f14f360878934a077072c81d53cb8c76475a9e4c6650d654f1e332863e9c9f155c72753c58b6643d2985c1852615437e36a86d3030a437c87553c388e618f29e0c4511e294efe1c78170a77b088c7e85157a2ae1c229ddd3b304460a14161539d8c960c4c359536185ea0fea8c2d0f5052a2e3287ac64921e943261b983428f2f08343cb8f1ca18b191c9b050078ab2401a7aec1e11eb9368606c8da0975f035c86441838ab2060a438c55710e11eb603087ac975707048624b81837e4cd2577c7950e9201c4002824294a701ec8c249cb86220c0406843f587ea2e044e583a707122bba4e5cf571395236e07a84de87eb0e3c1fa912e885f0164217432b82aa0cac1a148d781f23fda1faca5307ea1cc40e9872d05e64eec46d88d70406034425d859e87eb0fd44e5c9cb176d2e1e14683a09397149c5ce43f58ae615dc2bc8a5311b6235c38689cb1702081c0ff83f501a21cbc176862b074204540c549cb8aee236c46b83ab139644641d3939d15dd0f5610383d494a71bec5db820517021c045d786e50d924eec38c8b87176a192c5294b878c121c2441e8803175645543d88b86a23f19c488f53bb840a15749dcc9cb07562e029dbc3d50e5e1cc41fe93b587f64ebe173917287ab0f5c1ea80d09f2715947c9528b81264a2a344c0cb019a1a221b5c083010e154a0a8c15106d5046636986d502314eae382824f1b294e86074809aa72f231447fc3a711fd4e563bd8744a71b03042c345ef8bde1b729c4c4eb0a054e0e38285faa6eb4c1c96cc3a725b14dce2af813724b532364468c8d19794dc61cd81b0a6df074c45b50a1864a44fa767c52d214138c67548e31054e3b3a9b3c13722514d86331863ea6bf020c04283a280bb04cc02e53579db63bac38e8eeea6ab07841cf5271830204b40db4183830649c29a8c5870aa14d2617082e70c7d4d1e05d9382a0cf0104833533d990a14a4672533582020522998c4190901296e05d8a5aa637146c8c24c638ab213e40c18c6325274d0c2a94c638ab24a4c2a7848303060862417c973105e318a0bfc17f0a9d4bfe35c92ff0d650cbe382832f0db94bee22a846f1b950ca6194832b00610cbe19792faa63301547e15313957e14a454b5301817a02fc34652ff8976137297dc33100614bde25c84dc8007018c0014c8d8ace3232977cf010e3a3b7a971c5290a462c7a1a4c13506914b6695a8bdf0a52302295ac52d26354ace635851f192d4a965fe856518114a8e2ae905aa537042c08686dc952b1b9c54a41eb83ea07aa949c5590a9949de04981b4a4e313e42a7526f8e12400c98c525f899a2c62929c3b9197d47ce93b924ea3c73fc43c151d381260b12843c3c9210d46de0be83a0a36719248c4c55d0e31458e04983110589454e2938b3a987f30fc47b5137876623da88ac5271671444e30783b91e6d44262968527151543b6296852718b542862938bd094c30eb453040c9a6f60322846c5ad0f61422e302860f16cd401e0c285529b870ab46e14ffb8da6141a7f7c8911e793f3e05e80bb07cd3eb60fc85a69f13167c2d3857722313e0620584449ef3135c26c915e9eb716b43124f178c0e33fa560cac10e3138be0ff8a8899730e0c7a24cb785ca0f9a61fd13727652e5e5cb93aa9747373c1a04ac1879a0ffc350872e8e9b1d348464ab7874e2cba55acab7152d2aae40192b4953b05f461f4a958de21bcc5d04a79850a4eca533c6f10ad6)) (q (ReplayFast.packedGroup 6 0x549d3893f073a4d7c4a192d902361c54364871302d616842cf873111ae135c87680d1204a400c14b86b3107a20ec6578619102e3cd47cd936082d71c5436587130d9a05ac06890d710de12fc263818b0c7a1ad4015921c82d71c4c183824b05da44ec35986b50b3605aa9d3c6cf26be1c5436493a6927f1b3c9af87150d921b7c3718b3d127e4f749d3c1f9030a05f42d085a709ae435c3158588a1db1b7c3708cb521bb14b46304caf8dbe1b848768cae84971b24367824b2059367e86e801527b24f9496c87150d9e1c4c9af83d91ef203442cf85a71ebe130c26381f90c324f8435a936104ba09d46cf93a70ba2344c2338d58a1bb4f649f293e7002a43729f3c6cf26bd4f9638a81f103c2168286ed3d925b2046c38993e721ba420c9f286b10d6a09cc13a816ea7cb1c4c2cd908502d61aca86ed3d925b21c5438985a10b3e135c06890dd05e61acc30c8e1927c94f9e9ec92d90e2a1b2436793e70b3e4164396913b116d4f9e96c871321064f9c35986b1060e40e29f3c61920e64f969ef93e18dc210b29efd3df1b0635d422d82771a314f7e22684671aee09dc68d53dd8dbe1b8462f811f14154f6636f86e125cd05ae0b5827702d94e9e2268d889b3f367c68d52d9a5b21c5426c93a6a53f4a7c63a53b58a5a4ed296cc6e30dbe1b8498392d904022ae29dac52f18c94ebe0278faaa7531b847d5533f874e2da27eec1f7267d250e08d86df0dc21b8c9d48b3d18be047c50586df127e32844a186010e2a1b2c36486e125ce07e430386110b42169c7ee8ca91962076c86b824d0cde17da9d4c52d0dc2184c62b53a78406169a9b0c6e10dc6281459b811f18b102d607380b4927311d449c4acf959e23da771c5b30c7d39b67618e6d069a3b8a8adc5b10ca218248ad4f83879a4e9c92c93611f054e861c890e4a6c34ed4897535581260b22855c6e121554d4e1e683faa647186c78a530385220e8a82ec64f2469006e00d905ca5df037c80a47fb8ff617e2927c67524694926267869ea467131c9d751c9a752171a8e3c1db26a93c8e1f782d11e4538367069014a34b1b84924518f833642147c151578aaa15740c5513780924e82877c6e714bd08a627585ad085216fc23a8228a18b13b48d250c38ca6189a856d35307453dae3ce93b29c1f192414a83a1073a1b6408a89350c851e362d990c483273dac0c98e0e84571e443c9878d0f5208aa850c55f0a19405e30186550dde3dca804c663218d235e04282ed11ad3f7638a81b29ed706647074f438c760a6a73dc6830d0e131c3984e19896e111a13dc377049e09ea35ec5651e6a1fac35e871e9c1f38640c78e0e8327064c73d4ed1a2ae1a7a3d5c7890f552a8e25c8aa29d63156c856408d806a0232082c10502913aa625f920a9c6314cc0c54411882210c2706d01705f12a8e8498a8d81f6137a50fc0bb019a137a50ec4b521dd283e00c8a0e943301f403d8e0c816b0b4c05a479d841e0a7c3ce4a0f805a10c24f3c1bf2012051a4f1c649254527560068011802221224ccc5550ae6153a437c57126061532436c66b0be921a602d823c8cdb19b42fb4369865200c4094834282af0dcc381832527aa0f4c1b4815707f91fd636b854f0aa6106c9a147b1a31e1c8a3d1c55920b51c3e25f84808d871b8c850456d8ada05e43bd87f48cb319548e443bb899e1094158c697238616fa152c9d5054a0ac4510853f0776287a29fc3910ccd0eee4f38a1b07760bd432a8a190b56180c34c882710060ef621285be87770e441fd83b324e6214c29f8a1885630a9450d89d5056219643d18a1f0c121954436886914321b0c1bb8f370e1e39cc4e383bd0776493a361ca190f461b0c50f47a38c96191c4cc8a19143a181438787b1107a4c8a152c2b10cb2275457a8a210f46192c18c86470c32266450c8a1d0e1e09ec12789c71ec626cc7ee82a48f47275415886590f451ec640193e523551e8e1c78a1f15ea286451086c38dce183c801883b1e6a1b0c4cc830b0c920fec89b8a1c8d870eb4919465993aa088c50c865914362bd451086e70d86287c8b2842513cd1b0e32c8a1b15ea28843738647143a16b475846598d86287c32589990e1e19643338a208e1f0e0c9f046c38b561bbc32a8fd127b6180c40183b31e86209c510869907224d82333c61d0e2119663029077100e210c9914657839a129486145d793c6199c31e43d183de0f441fc45af9026214a29fc6550c0616ac403881306a31d042df891f08961a5a158c9d50e1e210c41d88130e823cd41588af50722286c3778a190b5614fc2d78a1f0c06195493983510d3116be57a8a1b0632187454686b3047e193c2eb843d140114fe387883d14322bd450d880304463f4450f831927b90ac650c89d514421b9c387883b1e6a210c3a087b1143e3aa44cc83ad13660e0c1588721258a0d461d9936085ef11fc2a642b194421b9c71887b1143e26641d689b30d860e0c387883b0f6a3cd44218741107a1fb43d1880310da005432786530cae196432a8a1d143616cc863863f050a48e47b18299052e015c11185c10d8216bc29f872310de0f1c4e3835106a6072c42482f70d3e036c158486f87063d8c3278ee3245e09a41fc8ed11f8e1a54977453f88e621bc00a83b30e3a48bc0ba81090a7e00c423f8a0e8d871b0c1908aa29d5327543d88a1f1c62) (ReplayFast.packedGroup 6 0x9746fc542184c61154704522d84be37ea901cdf91fdb09cc6fd424788d211242058dfe801f0724030834d24061d747f68793001e091a901c009001648b27b3c69501ce0b2c17782eb1bea37dca108df31a763d9ca16477385960b8c1728df51bfa08441a682470ee6480a1b0c1bf038237b41b08dfca8ab17c4700944d1b3603d4a29c4531c0951362f8944ca8a3115c702544f87e624ea8a8c2cd22a1513670085e12897117470453f383c21cac31d93f30b1151266fd82551be51f36a0f8df28f971f2c3e685db1f5e0524007824281e7019c07980d0a88707041688758a817502ca21815d1bf5511e05280b10946128425284a71c02380c7038e0b010e1254919941b1bf140a616782d51bf240a46fb540b82b6511ca058e04a88f128c2509445a8323802a21cd9b281611b4702540b9a46502c6cd817306be0d5c22d8e01288342a47a3543f88263d1a797c06b1a4640540388df30066084c01d80311e5e37faa1ec455287750347045439853e37daa1bc45306a9240e8418902a84f12bca138e06a86b0b446fe543382ce37eaa18cdf904e237eaa17c2ed098218ec8f88483090a00bc2a28e57053550b614f82faa8570d746fd4da5839e37c232ec3591bf50ace1cb871b017e0bac159900d063e188433d868f0cba382a6c6c07d1b19091612288471f7a00046d2542188ae5082410c29f104150a635184dea84f12a42518e031c0a021c81b542580fa01ec6fb9423873637ba7d2c2cf00c621243b08fa5041608443fb829d1bee197c1cd8621072e2e52a10cd9b283f09ac6fd541d9ec23802a0dc1d5098601b42ef8e09111e506c86580d11c0a03c42378d9aa83717c46fa82cf0b920bb43378df700fa08444248f551c0a1284a0ccf611c05407e80f8deca82f09546fd541584c237ea0afcdfb02be504e22d8d9aa82312c48fb8e0aa81f503c0ae8df0a81f06f489d8deea81b09dc6fd540b82be37ea2eec88f0d221a4c7028df905ca20c2202c5d1080a12c421f45d98bba1762a04c093037138f6068911f213e12e435a4193832638f28aec3ab134505fe2ac817e9cb717c48b64e53a2ba394a248c4911cb6123c70244918922122c701414d837e145c0a6540782021eb2a02c577213d500e2598758a7ef01440a24d9180b205126b0d3f7058d356e6ad85cd0b9e36426adcd610b96356a9d4c055275150069a5845508de346a9ffc3a303b20e729fec1f10b494fee07792f6a6a3088c6ce4f598b0a4d440684ea9a38e16224b6d1c70b0d23fe6e78344916b115c2258ddc8a83150475447fd8ffa3d62447c8ff0c26223a43ec14310f9223e89388b5111e0e9c47a488fa24e22d44b691af075a223a140c24f050121f62af925a90c3005c013823d27ee4fd242ec861075e2172430c87d10c141be043808520dd21b636b86d310d921f61d8887c90bb0eb442e496da7f623fc309896ca7f7185447f50898102021484453f7802e009c9fb53f981ce1e729fbc30f04794e7e23a939f0a6d4d4606280c1010e020c9a851d5861e1aca83fc64920fd3d1636a86d90be923fe89391d5118a3d1447f53f5810202148cd4f45a3aa23149fa838f24ea031406180870102021404191a703ee3d148ce840106160f340f29081a10219029fac3af10ed475630091d51b564d6e06180c1010a020c9f883e707414c26276935a92bf180422e895ea3ab0214041930923a93eee2548fba92eb1b544ba53f38b0e15542a953f1865a4d7a9f7c19103cd4e36062938c86cf093c2fd86d906cd449e0428083224d1f1e41b87c722914fb637e870a869308d41a453eb8c96416a9f4c4ed08ea087440c8624a7cb0a546ce82c701da02621ddc61107754f7e21491e0a7bb1b2c36486df0c3e09742ff534b9a424d2c6cb521da43a2cb24a1c45708c6250a9d3c5ff0c3d4d862698b3a9287250c6c7534b88ae363a96cd08b16b618245af521d88522c6a7e9c0e101be35c20a5c10102953ec640185c69b5f12748e785c69b13061496144939396124a6bcc64f21e935b625a84de9abf07fc2d04d47852a443a613cfb10b7d2a461528a229287361c02d93a88f1f09d4200416b92861e3c0398a9127521b84219840d184e100c0b586df1a8e187c137826304ea17246a68d571ada35dc6bc820d059e12a41218fd3087d351e4a1878f00e62a449d486e1086610346be8c2784ee09c40b3825f02be363c6c98d731a8e357c6a0807f09520b3c9a54a918f1e05ac4a18715152209dc138816704be09ac0af8d871ae6351c6af8d551a82113422f82cf041a2e046c78d970eea3d2c7d785a1048617248394a919aea1b842808c57084a309a49fc46708da36123c7c93f15224f840b589430dbe48742338d870c3e17942ef826d04e617246ac8d891a9e35bc90b878f1b5d487649f8e43a7c2390a876c20d1f830b3c1214e43a7be36d2063c74f018d2a465488d9e9b4310b46c14d9f8dc232be2168d749523119c49fc93f27c2345c68c85011a2205ac36f89431a42187c2e486e10e2609841398d131a2a0b3c10682430f221d3c9ef845f1a3a32bc68582c9055a36842128a90995f12dc55cc0ef09bd24fe4a18d2104da345a46bc42d1a31135e7e08b56860f390c5a742978dbe1b8c5b0811f145505ae9ec816b0497081455c416b9b3e4f6438a86cf073e05ac0f881db0b4105ae9ec86cf073e))) (q (q (ReplayFast.packedGroup 6 0x94433b80d10bc238243468e0108aa381407a89e788ba366a3e9c0ad28c237e4168946c8d1b02b434685ef1c151a36016945a8bdf17bc0564477815a11dc70585ef85a651922f4ce070bcf4524701447788ee12ec262878288ef0094165801f00420344056802d003200ac691925d08ee176412886870d1a0c6c1ee94351bf117662f485ee88ef00b4012801f0032497405682cb01fe00ac010811309f2045c6f684891bde380c23b85c90be238041cf87c72026381a23bc251252a1a32056c0a3059603fc0168019003e009401580211bea0b7416d82cf05aa382c6fe8df91bee02b406880f31b3649741cd8def08ee0a6c80683151be644f43438e070bb213e42448e03202a4e548a445d99a46179c2ec8781a896380223bcdf505aa37dc16d8dfd073602b416e8e0b004211dc70387398e564fcc27c858888ef37d416a8df705ba382c31d8e030c420b6c6fe839b1bde02cc07f802d0a6a45243c087d308ee10246438e00815b37d416e8e0b0982380c2628e010812131c703801f1232381416a8df7059e37e416d8dfd016602b405480ff005a0064012925d073637bc29a91490efa1e043e984770c4240346f9820d0e7200e4a1e8d9a92330b747058021097640a2456c72d0da218f2435c1cd281e0d6c6fe43c3894e12c42568e051c02380c0438830876b1c6c6f881bf0696034c05b8df9004201bc07e8dfb06b237f4a2b83ef07861eec3a3825528c500366fa820d1c0201a43cc87930f9e00341da85131c0d1e0e70284cb88a63802006c4b105ba1744031843f001a132c1da8e06899750cc6f881c30eba038c6fc8275099515a61738ff6876b0ed4700940d0997116470443b5a87641ac205856883773ebc8f44021837600846fa83b51c0a07544f38d9b286637c43c18e0703be07840ed8ded1bfa37bc8a182db069a01ec3d684cb12311e0e1da8e0513ce366ca198df10b2212940ea80211bea018c0dd87831bda07740eb8dfd1bde0b6c03d875f0f1222b40f44783876a381425287831c0203346d281d91bfa42c44354da593ce366c0108df51b4a0b3ca184da59bde0ed470284a503aa145452949e7876a38143c18e01019a240e23189029233279c456c3ef286121ae0108df5076a38140ea886b03760b6c81e486b8f063804066807f1c06104c22041d581c203940ea4783a8a60ed61da8e090f06116484c8e008f070ed4704856988ca37fa1dac3b5281a366a1dac0211bea018c0dd8fbf1c120ed46fe81d303b207846f88def1c0e037403d87831c0215a46fd8273213237e46ff82cf00763e822b4c4b30956382c2b48e028f070ed46fe81d91bde01ec0e98df101ba078470381dd1bda450c7df8e09004237d40dd84af0a36246400185db1bf21d2480a88ac876b3efc70483b5240515a62098dd4876b15a46f681d11be203740eb8def00f6077c7038fbf1c1206ec06680bb07de0ed40f4858b09c600846fa82db00c606ec34786a31082382ca0187a4876b15a46f681d11be203740eb8def00f6077c70380211bea0b6c03181bb0f061e243ac8aef095e17241da8e008ad300846fa834d05b63efc704886b1e5a37c406e8da7213a15a2456c2691be521ae3ba8faf004237d41a68fbf1c1206ec2fe8f1d01be15a66f982691bf10ed625584951c050086a3280210437038c06f81d59be250cc6cd4021a8be06ec0658dfb04be098412a8d9b1c1237cc02f946f03aa1d2c703873f004237f416891831c060ed46f681d11be20fbc8fd87a705fa37dc14e8e0b04363d0a1dacdfb04be00846fe82d11b3651bc3a5873f04c238240ea8e070e8e017c6d282551be6517c3bc876d241e21ac7058df1039e0ed48a182f912320a7c7008f3b1bed0086a2f876d1b4a06ec0ee81d9115a37b48a18e01241e052470580211f3d0ed60dd81d1039e074c7968ded1bde450c6fe83b5029201ec0bd85690eb922b60dd81dd03b207846f69143115a381aa2fc74328de517a17ec2d305f951be7df8e0904ba095c6fc92ef1be53efe06684691bfe117482f8e009b4b505c6f98da528c93cb60e881cf1f7d36969168d9b00720d2c06f80710e861db4a378dfb04c20d747048ded1e5a21ac6d28deea8df07740ec8fbf9f7e37b2a36c65d1bf907560ef81e103aa37b44358df0a8d709846fa545da1623802a22c4b1095a5112907d45d03a6483c6f8545fa45a366aa2ed22d28be01ec6f781cf28ba37c2a2fcd9b1bfa0b7ca2e8df1039e07546f78e07096651ac01c8df304a6517c06f8df8a8d7075470384b305be01840dd8fa101be5196a308df8a8bb21aca16d4151c11483e91681e11c0e12cc0ec8def00f606ec0668d9b01ba483c169945d285921aea30886a9f7f3efc6f7486ba8ca382c6cd80dd1bfa06ec6fc9469069621ac7e654699b3637f41f782d101ba505c6f98e0d053e37dc79d946788ba3802a32cd9b01ba37f4a308df90d2621043d494170e8e518e80a8df2a8c309646fd42fd8d260bf2a2fc07b03765126a249010a41f4c6c9078e00a8bb03346cd80a305be0b4c6fe8df903ba07640f08ded2286381c1298df3007201c43a1876d1232380482f945588d237fa907c07b202200ec481d05f1bfd00860138021241e17c4a2a89031c01483e017920f0a2e3802a2dc5f1241d51660ee8154a89300e4a24545785a20b7c6fc8e0b01f612ec811542d9c12) (ReplayFast.packedGroup 6 0x3802132c4bf049b1524240417b8226381c08b81151c02037c6f6801f004a008470290cb097237c406881bf01ea366c28b81131c0e00446f781151c02037c6f680ad01fe3f1403f84511c0637fc2a48f48822f007c012802101a6075406884b91c09044e08981171be9044e0bd8df1049a37e408a8e010226382c2e880df1bda02b46fd82b301ba0992159c1cb0a3604420bdc1131c1609346fc81151c02037c6f680ff02f60b946fe834d078a414c81d417b822a38040898e0b0ba2037c6f681cb0a3600446f780ad003e05ec0ea8e051f8e380c3e58836822709346fc80df1bda072c08a8e010a3602b407f82e702263f14120c0111bde00b4120426584e2366a126c21b02f7037c6f681cb022a380428d80111bde02b401681110ba2382c0bd824180fa01fc6fb8e03098218ec0c4848882f7037c6f680ad03960454700851b023303fc7e241118f92275421f4011822a380406f8ded00c202b403d81c5022e37d42b78df9049a086c2e481111c0e146c25787630f9e0042088c2651bfa00942b7801f08ee09340888e0b022e037c0ba8119022a380401680190e5605ec25484a31c063814a0885fb0d464f2c159417b8222382c1328dfd0e5600942b78df90482007c010821b08ee034406f8ded038a01ec03080ad01fe1d6c3bd817b0a66296a132c56f1bf2045c6fa80df1bda0d34132456f8222382c08b8df501be37b40e2807b022a380405680ff003e009401082e7022611dc06880fb1c0a128c6fd931b0f5a381c1a5834d289e37f223bc1111c16045423b8e00849b044470581151c02093423bc4bb28a509360ba802d0032007c01282b3022a380406f8ded004205d40888e0b1bf2090412681171bea0d346fe85dd1c0e146c012801f01a2086c0e280ad00f6018423b87630f7e1d6c3bd80ff005a179c38d856f0a6614d4701863b0911179e980863b0bcd1776012801f01a200b400c920d24ba1ce41d1447781be37b408b8df5049a0d346fe8df9048204447058175022a38040168019003e0094010849f095e12a40688e071c06483431d82b3a4ba0e8a126cdf90482045c6fa81151c02037c6f6801f004a00841328dfd049a127c251942701a20d546cd88231be109366fc821b04990996120821b022e37d412681151c02037c6f6801f004a008424f84a301a2381407a83551b36369c6f842418436044470581171bea037c6f681c5022a380405680ff005a008406782f305da37f46fb834d048209340bd84af095214cc7038e03091219f42c44111822e37d406f8ded038a045470080ad0ba212c408882651bf2086c159834d190e37f2132c111022a380408b8df50ba2037c6f682e11bee145c3b94111822a380408b8df50ba2037c6f680ff003e0094010811101a607540688e05097212d470387c71c05044608a8e010962045c6fa80df1bda071403d8061015a1d847d782651bf204440348d9b05fb00147d0426581be37b408b8df51bf6045470084b1038a02b403d80610ec23ebc2e88265242e37ca159c1151c0212c406f8ded038a02b403d81171bea17444234117822e50b2126c0df1bda01ec0e280ff015a1eb208bc1151c0237ec12f89e6822b037c6f68061015a348c2f9868d0b921e0c1598df50be217947058e09022a37bc03d81c5022e1d8439f87f7049a37f4a308df90d260bf41dc8660849b037c6f680610f06348c34682b31bea04546f781c5015a01ec08b87610fee1d6c3bd85e51c1217c470585c901fe00b400c801f004a00842ee925d08ee13e40bd86610cbe17ac3108f6d0e3616242f441178d1a0acc6fa824d003e009401080d303aa034425b8e04822b045408b84768567037c6f6802d0566072c8358e06856700b401280df1bda17cc1a68dfd015a1a342e48783190e0d2c0108dfb1b4a37e41f988311c0a07541f380611b1a37dc1cd8def00f621243b0820d0fee37cc15984409b4b369426290789b4b02b410d87830d1a17246c68df701be37b42f9834d1bfa382c6d28fa500f6508a6d2ce0b005a1a547a38e04990f0b941758df91bee086c6c647d3a45a37d23c1c02d093e11023bfc0df1bda007c0128021210a03ec6fe9023069a37d2346c02d088917ce83c84c31c0e037c6f6849f039612dc70281d501fe02b425e8e0300fe1eb22f7d4611be917ae26184bd1c0e14d470142418efa1e4c108815f869a0902088c21b0ba2492c3e640df81be033c016811081bf00b406f811182be110470040df8222037c0ea81131c0a12dc70094131c1650cc6f880e31bf2075470284b704ce00346f94111822237f42f58dfb06b6503a2f5c5eb097a12d43c145eb821e37bc03d80ad093e037c6fa80630ebe1dfc07f8e032292381c26185d982be3802089c01f004a008406981d501a212ec7024011802210fa088c10f076604441cf40dfa856044c088802b1a46094406f8e0108ef17ac2f986dc81bf044c088802b04a2043c6f780ad08ee48b46cd80df0bb2071c70384b928a1037e06f8df904ba512a2eccd230bb248b46cd8e0b0962019403d85ee88ef007c012802101a211dc6cd942101ea381223bc025003e008406880d31a46044c088802b04a2176470584b100ca043c6f7807b015a11dc2f7cfa108ba00e470482571be511de012801f004203440de8df108ae0d52056c0250596007c01084770bde382c01580ad0fa6)) (q (ReplayFast.packedGroup 6 0x51e03380d3001a01c46cd411780fe380c6fe8067022e37c4a1b941c822f00346cd807b1bde01fc7018009000201b46f681c900ce034c00783ef217240540c687430e9224d43dc876d0f12381c41681e90ace0f0208ac1471f6a4052059c06701a600346cd805f1c0a0d5407d8df1175637e2052cdff20be0aca036c5d9001e00840aa940b0696019c06980bf001a366c691806d1c0a0d5407d8df102e637e41ae835b06be0d5c6fa8dfd27160b3c0e085c9048901b6006846d1b35019e0dd8e0100da019c26180b31c0d019e0338e050376380400689031b3501b60338e05001a366c03684631bfd01b60dd8e01081606ec70084410376380425e8e0300fe11142e481d480cf045c0dd8e0100da019c0a78df5059e00346cd821b004212dc12080a5111e03441768df7048e36342e484690229091e12081bb1c0201b425b8021014a223c06882f3048d09060dd8e01049a09047018e0b0376380425b802100da0b8c12391471bee188c0a78df50422019c167828b1a750b8e1208e0300fe07540dd8e01049b172470c41d5822e019c0a78df5059e00346cd821b00be0752123cdfd096e00840e681c11c0e37c48398f550b363e742c342418376507208bc1bb1c02045c70584ad2831045e08b82471c0d045e033814f1bea0b3c10d800d1b36090408b8dfd037638040368021094a12cc2558e051c16380c1798fc8848f09046f680b103763804033821b001a41b46ff82471c0a0044a0d916c848f00342318d9a8483003c010940b02a9075617e884882f71174052414fa82a05ec0a78e0482f705ec1748df705e2382c033821b001a366ca0a8e090d26505c6f98fe10c42188c7018a1d28a905ee0bd81bb1c0105ee0bd8e0500d6008425b80d10052223c70485e51fd506ee0069412816702cc6fd417b801a366ca0a80df88de3822059c86b039637b2033cdf901be17bc033888f004217342e78e0b1c020b9c7f34067801a366c033806d28cd019e0bd8e0b111e1804006802103aa019c6fa85f9037640940688df701660b9403e8d3b1bfa1e4c0068d9b08d237fc836944522ee381a033c00d1b36519c0068d9b05c6223c010806683ab00346cd81bb28ce00341238d9a8377223c0068d9b0042033c22e8e0100cf20c4033417b911e00346cd80210142019e2378e04801b50c4a0f940d1c1206ec705888f00ce05ec70280f50042003425b80d11be61f4ca068e090d260b2c10d94331be2173410682431ed21e4c14f87a91bee21041758dfc83775034704888f00ce05ec70280f50042003425b80d1043650cc6f882ed05e637dc6fe83ef283e1e746f9400d82f6381407a940d1c12223ca198df100ce008470081bb001a382c25d80d105e20bb41798df51bee37f469d87930f5247ec3e6400da83e37cc916800c837703d4a068e09111e019c01085cf0b9637d470582f11fed05eea06814f88d6382208ccdf90cba37f408c8083074904661b0834b0436003c19683bf0f761ef43a38fcd1e5e0d8c6f641179bda072480f41159e9a37fa089cfbd0e864052052cdfb1c1251ac70480df1bf237ec0898df104361a8c03182cf04ee09b46cd8df30072083480a87430e963fc47de873f048604542e48dfd20d245447038df7014a47c470141158f4e0ec485c4113a866366c25d846708b637fc70085df0b0504462058dd481bf3fb470440b39b36519c6cd81d51c0a11a484c8dfe815b192416440a58386460a050c0fb0ad1004600a8010803f17f46fa4011803e008400882e72071007e0078027002e00a4043888f1c0638242548e010bbe4842008cdf11b3637e4008849f0042034400f8df5014202941da80ad21ae513434540ad893e00842c340a59bfa0fbc6cd80a5016651a4a0b8e091be617847068f29287102866f88d9b003e37d424f802100221cac2c38d9b0042435ca269068803f004405280b1016600844118da7069637f449d83e9003e162c86b81e920d21e242e48aee803f1cac24f858680230bc41798df51b4e37f2007c02d022a38040088def001e127c25784a90222381a007c0111bde037c6f680ad01fe007c01280210226381c1e2800f0142382c12084c701a2045c7028355208e37c44738df8822f04542654111849a380a050c1151c0204646fa85d10226381c0078117078a037c6f680ad003e009408881bf1be250cc86594511b35003e1e281191bea045470080df1bda02b40bd80a1087e382c2e8800f1bfa0b941758df91bee3d9c69d8e050f321f3c8c384051c063d246ff40a1819e0f1408c8df50226381c08a8e0101be37b407f80a103aa086c7028df90efe0b9c170814f1c1637dc3ba85d1037510fe1e281191bea037c6f680ad01fe0bcc1768dfd1bee07241a6902e82f70f1408c8df50226381c0088def01be37b405680ff0a92380c03f817b087e382c1798dfd0392407221fc17b002237bc0898e070a92380c29983c5023237d408a8e0101be37b405685d1001e409c6fe862305d637da0bdc0cf078a044c70380df1bda03fc05081d5043638146fc877f05ce0b840a78e0b1bee1dbc3e8817a878b045470080df0a2e37b20bdc0111bde045470085330a9220e4701411981be37b408a8e010a2e05ec1718df90436037c6f682ef1bfa07241748df700fa02b408c417b82f60f146cd8115284238021e2c1151c02115c0bd42b388ae) (q (ReplayFast.packedGroup 6 0x48d2068c0d1167117762bd909e81a303442918b5281a32ce40688b6f0bba0e2c5b8460b8c3636aa2eec6fd01a22dbc2ee861b0e15177634985610bba182c5b646fd81a22dbc34985610bba2db437d86fd16e2182e5b2860b087a16bc5ae4775a3ca05523b9c55b23ca1d1e8fc907b0a1114e62ae910b21e103462ee86930ac222ec45f874716e215cc2bc857716722d1c37584ed0ee649e4384883d0fda14e40ba80d1240a272c1e683a107fe0a347be40d18d2615843a38b710ae62d1c59c84ed0dd617743b992790e1220f43f6853902ea4af459486e10ab61c642bb8579117622fc8c88093057603441ef83a08ee71d1c5b886930ae62d1c59c84ed0dd617742b093991eee05d429c87ef107e49e43844763a2b21c223a3c5dd24f21d1a3a4c55d1ef51d1e2ee8b6d0d2615848f9865516ca212c1d9864f117622fc3a3874913720ec4527874b871e43923a4c1ff21e20ffc12c830b060a0c5c1398a9d0ff51d1e2ee8b6d0d2615848f9865516ca212c1d9871b16064b2c39cc705049e0cb4816469b8caa3cda272c72109ca1a6a356c55d1abd1aa632a86ef06f51a4e35686a90d261682356d2610d5315744dc86a9160608141c7840106164c92354c55d075626e2350c4bb00211a4e0fc92048bbb1aa45b786930bba16840fc86a08d53177435482050726169438886af08011aa62ee897b24091a8690286930bba4982349c55b0a5a2ca2346c55b24c117762ee911516dd174e2d586070ba5177659c868d0a3e1774594468d8e2e192c5ae8b17149e1a3459c911516de10942d38f7f0d5a13643548b6520e6181c21e8f0f1db2462c00d8e3510d20ab4756468d8c964e643258a4f03fe0ec44dc46698cd233fc32d8d048cd3194c32a8cfa8cc3340c68486511a0d197625d90b48457083415680d9007e08aa2d7c5ab18fa16bc48f463b8ca62aac8f045fd8c8618f42f9c2ed0d150dee1bd86968bdf195403645eb80fa3fca2f4c65524e616bc2ea427984f20bbc12845e783b20f9a1c3c3870bc30d0436a870c8bbb156c82d42a188ea0a8431245d98b5605ea2b7c6fb1f0915a689b81688a7710fc87f44af840212ba265c5290a462a2a25ec427084a30b2257c3170801127e0f0872b093e06d426381850b11079e0df81e6893f15642ae91ee89131a8438c44778e0215dc33f872c887f0ff41fd92330e5d10468548440880b016483a43c58c36489a1e1c0eb01390f0632993b2877f199491a43b58e021cc21d2c1b500a206ca1bac05700a606da1b9c07f1f750d8e1c4855b027a142436d84f309ea23fa1b0c64920b50d7e084818a86b704240e7818a86af0dd47cb4355a15211121a2c38324710bf61d78b5885d3302c1d38b5885c74d8459942cd991a3392159d0710566184c3068ce8856741c467a90711e2d0ac63078f36855707847ce428b8c920a54163413f8836121a08bc13f022d0936325823725c1091e332872e848b13cc9d5424182a60cb4957421b8cc64f12109c64b06261ae20eac66920f906ee194834682f710a42df414fa136015c9ea4139864a0dcc09c8344828f04fc1a34119846a334a08bc23b224504562ad85a680d7021c03582f1265103f604384bf22e103de2b18cb281bf32ec6458cc881730d9412d83fa8167076c9d240b186260fea052c64b09bd022e23a91350a7501b630185ab0561019e23a82ab218900ee32384110c7900e6276808a806743ac80391c7254100860f08586803f192414a864280230bcc8ba400f83323c8a006c101069a1e5a002c2e70d4e0c7a001c6830d1613043214001801e37d4a30800d1b36000c00080671bf203f416980051c1605ec700400f9bf6000403380b9123238141678df9001a366c13980de8007019c07b8df90006001600082d11bfa0b346fb82d31c160b3c6fa865d1e75000603380b900020014a238354800b0004006801100ce03f40028e03001e5072002c06d1bda003425684ab0009004600f8001016201b46f6806701a602f40068d9b004203ec1e18e051c1612940088e071bea37eca2785fd1bf9007e00080b100da37b403380d3001a366c1a5801f1f6e37d200fc34b001e3804058806d1bda019c069800d1b36505c6f980111c0a0d5407d8df1022a3f3408c91430e7e40ac704801f1cb6382a00fc0670022381407d8df906aa37c43498841073637f2008c00f1c0212942538e071c1617c4839400f80da37b4033800d094612c42578e0506aa001670580111c0d000ea1b8e008003001400080031bea509403380d3001a51246cd400380025094001800580ce01b46f681bf1be20d540e58e07001a366c2318dff08a641b47004003801e37e40368ded00ce034c05f800d1b36017c3ae8fa100061e4c0028243087a5172007c001284a01b46f6806701ee37c40df80fb1c0a034c05f800d1b36017c7d0803b014900060368ded00ce034c0068d9b1bfa072400f946500ce034c0068d9b00be01b46f68dfd039200043ac8743017e045c6ff800f1bea0d3442380b30b92115c2c18e00801f01b46f68dfd039200346cd805f00ce034c00087590e86045c6ff8147006600e46f9821300ce02e405b800d1b36003c018840b04ae1e020a3c06d1bda37f40e4800d1b36017c03380d300023e8208bc00d1b3600ec0a340019bfa01b46f680010016045c6f981470e863ef40af94171be9) (ReplayFast.packedGroup 6 0xc9c08b910503023c8a6eac185064e375470581e1116d3f8609e91288a7307fc8d385390d593f3633b867923a1286650c90c69f9347d4862482d8c96199441640b38cca191c123904d0daa1b44059839e9bef1dfc370855f1bed3f1e33286b09f7f0f343a54e7b9cf61cba7ddc801101a4eca5a9c717059113d65a9872c868f14341a384f509e608ec119803085ff0bfc18691d09f6f05f44e54a938e062a4a7dac5790e613c7692d91d11ebe40c478e4fa7826e157c0fc81b90b4e4c645a04ded864e37b2122c6d704893e960ec9288840f081c8e84e038ae6380a78ec55d1e390276076809c9977079443c4015802a32ea31ac0150c6933d600a8cf496df00545b74b53802a2d4a17cc01505f104ae00a812a8c5300543144f83802a3e0a3c1c0150f051a8600a86a08a73005429c4fa1802a40d21b1c01506c506ee00a81ba81fb005407e4de3802a378a0eac01503a93e7e00a8fc8814300540504011802a004271ec0151c79124e00a8492865f00541974f59802a3d627c7c015231d272e00a89ca86d300541b44f89802a447a0f5c01503d53df600a9086865300541944f79802a3de27bdc01524b93dd600a91da9edb00548b94f69802a451a7b3c01522bd259e00a8966862b005418a4f5f802a44627a6c01521953d0e00a90829e7f00548424f3b802a40e2184c01506113cce00a8f5e806300540184f2b802a3caa798c665052a1c3c3964f2f830a4a52796c3270712255a791ce5b21e93c7600a8f888c6f19942b98e0d0c6e413436987cf0736266229dc7030a753c5e360817a9e1718749c74f078766439229dc01507a614ea76cc64b10593ab607681b48e1f425c38787ce915b005432386650d62381484a88ad0c7a421436882469ce339c43008daa9ce310a423a8229270244ca21fc0150e0610fa1eac16108010c5e00a93b7062e0f52737c6e110b12e3614a8b8d003d398e98590069cc31b6c8034b6d8446046c89142f7802a2db417b80308c6f15542b986d70da2153431b8e0c9cb7005482a4e3f802a15cc8d48b531c1938d627b854c9c4f04a45d14e158cea4f12706c5730e59382e08b8dfe974700545d14dcf802a08c46e785b916dd3826104922a816702cc31e470f8b721c3a703c0931555381632393c89c0743fc36486d3079a0ed4399918d22721554a17854c9c0315cc2d04dff802a216c875829116d9196630186589bfb0e146fdc20507f937e63a08fa70d2d37be0fb8400868f37bc1a34df790b207926fac6490c7d37ce2aa88588ec718243b14df1846a448a6f7c6db0a1937b611a91168ec71ba4328876298c7318c7384de5826a48e26eac3271edd369e2d5843d0b7e3ccc48f4a3f8b5628fa6d2c6510d2d366e2d586030b7d07ee0fd9276949701649b649b58c9243ec88246c78d8e26d45254a5189e23cc24d0c9a1075e2942257c38f095d1fee3fd8de927823c6a6c6c257274d357e1c28f868ff740fc3fd8de48ad344ec2b44b418abe143a245c48b0d2d05de73a81768c4b4a743128b40816b129c05a4d3b9a7638b40738e269a77036406d8ed69a473b3c5f7851f17bd341603c807f1c29151e2a384bf266133d60418f3f16de0d7a669c55b0a1d32ee795850c990f10a48b24c638a2a145c7834c4999a233e467a8cf122d633025d5ce6307de39825b8c5131ccd2dbe36e8b6d89f213dc01846c388321b0a5b2c72f0b112d760e9820896a71cc42d086a10b3d2d1e37f870c95270f744df8a930e5d2ce6374915a9653007c26090f4944b43d4442801e90df28941d3886e962f10949c344d989b21ad2584c61f05052c0e1d78b5e93731f449ca89b895df19242dd82930c7d2af6794863e95570a54827415f83920d347ba815e8c6b021431a4a9d9852109c62444e181761382312d2db16b1122e245862494b70f341ce4a4fa626132e29684ca886b013c21a4a199ec217fa4f3c3af132927566818d090c0633e24e6cad115b6180c56449b9806e037403844cb89962a3a49ac7171f591986334866087ab0fec1ea8400887f3e641e9836f087d246628985151cdd240e36a86d90bed23fe30385ab0779239e37785650e4522fe30c8e3e9177134434f48b58c321efa442c4c109011eae016801d02890be61178237006107a607182f90f5607a216bc2db05ae3aca437c3af139921ae8fb854c90d30e9c5af4849952a1be45de4847874e034241cc563099a019a41bcc8d199504ae095813b00611eee0de87ba8d4303e435045af8c0616ba416c61d23a9057e16d815e90471bc49b147fb88aa22d23fbc55510dd175e32385d6803300ac00c47bf8f7e3e721aac6cb06a9197607d865c8fa7187492345978b2e4fea002c0fb00090d261c483488fa3063c9e747cf8c8e4f1a1e8c37907a118ce2ab863286b7067c1ad47cd8c8e40223e5c07914311f2607790cc8f8f129c55e40198032318a3dfd22516111ef62be90488c5318f432184c50c5102ce2a480b28f77035c9f74105838a0412046c2a301191ee603081c90ec11eb602a840d08611ea60278f19086210b42078a848f4f036491d479d8f3a116c229844d1bb11e763ce846708be37823cecf0b08da375a3ccd2431de51e5e2ad859e86ab1b4436c83548f0705040978de28f03008c442477f8c9642aa3bdc61d1b551c2e2af8f8e8a770ddc29d46fd862e07ec20046938cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x358678b93d2980b065c5f58525180a404c2908bda99bb021404082c693a72bec1d789d2964b192c04280811ac20b124cad089062a4d548e8433187560ea488e8992832f33741988b25032e264c1d483ab0a3e2652198d37d066133767968330850f43a47ad90d305b20a1a592cf8b0661275e29689d694af14bc66e49d78a4e2c7a198cfe10662275c59a851f1649275e19886ed032e0d94384883d074e200c52b4331832e275c811833106ca065c4eb90230ab61bb4384883d100620ec52f8e9f083e0c84485850f10e213cc8065023a0263e9a4ebc9d70dda0d9409b855f0a1e107c52f8f24a02704dc809500d90f204dc9af812ba05a04aa7f0c3a7032d3c96293852f1921275e1d383ab15c214944d7486f88ea126a0cbcecf10de3c94806813d0ab614242878fe10dda107c27383650e12297c41e89d717ea1fb43e08bc708ea065c79e486fa01a21ba74fc5ad0b7e3a7c39e486f86ca1bb4384883d100621bc8114df1827a37c2816c333052240761d193ff06bd0d8e8c98362a02707e42ae81b9012a2a148f38b40a01b1bb41b28709107a1fb44018f251d9e15740fc8a85026e44a427381b3168205d420f91e117ea3cf45e3500989e24a4c7274ae187564c724e0c3a7164526364c689c0934f269c9488ae0947b0e9c51e4fad874e2b8a7d1c09323a1264e1d583a9132526361d583a91319269e1d383ab134d3dc657c8e3f875e2742713c445082a141a6f0c3271bc1382e8938e0a9bff46ec6ff48498dd62122046c0d5011937b62ae8fac803300b400c4d0580f63412115c2cf04550036031800c86e701941b9456d838e15b2680c0e32885250e237894294ef19249f24a57a11a14b4585486fa11a21ba4edcf2d1f163b3c1d49108938327041d88a56939f29ac1d889ce933f267c53b83b113b5267e1d483ab133d2e8e3258eb093d70eac4f54ad3884a30aa4d5d3ff15a51e9e03c87a687e7149c86e43b587c20f7c7b3436987c2471c1da432987120ca41b44305860a0fcc4d54249879a39ea110c24904412956329882286d30da40158ba292fb022424e460599ee1814680496b830a22da23bc97d21d225aa18bc70108ee0c5a0b8c17114aa51626f0c3891c4e48e20eec389040a37f491581dd277d375e11c917c832f065c24d4cc9996613b46644221852208826dbc7011c7d3226102817297170ebc5044a9d86163fc253ec65319d929ce96883af1f4529560b9810702e128a61d78a0c93c340c45f649d9966a0e9c5f349b98a6a26e2126c09504992696809901c9337008c2a8495f8dda4d622f3c5e712bd1e0e3c1899d075227623c1c3ab0f05179e1d585e692bf27841d88a7c8bcf0ea44d24215864e3d8c10a85e71ee108561938f63042a0e721f1c13907f60f8c35c488f875e4cda02bc55500ad21a65c582c28ad3108c54e40578da2015a075c0eb05890d9e1c7856886cb257c644836706ca1854309888f18220eac5148ded10d1223e4478fec92bf0d9464486e106ce156c52a45698abe04dc0fb81b90ad206ca1b3c3650c2614bc804436599121b841b383650ab6395a340c95f1b6e375c2308de087a34bec6e6845d1de50d9e644836714e607941b3c3d10c260d9c4cd83a913ad0d9e309868106cd0f461e88d5f19110f4664483d114e607941e8493583f224d498c90c093432684816900c9387192c9ff82c3058a1b3c6d989c29913184c293852d18ad312e2118c4a96fb07fc0f2486b99122df202bc6d70ae621ac706405380a6015c0dc428385060d6413e502d866e0eb44d04fe586163f92806c3b113753ed6192813d2191310e9a180229717270c1624b5ba47a223c3008213a73a084c35080b0841302fc066820894eb16c49cf43e58e060f947da4a738ab61b8409b81f91682169c72b9319037119be337868187560ea44cd404d8c1a184c026868118862d6c08c9168945b0e9c59b4783876229d2340c6810cdb0f1c51643e38d42100208ac20502290f4630986c6879f0f8c8e8428187b20f6c8e841538e261ae209dc55f0dae1e0c28441398e2e1aca02dc05b265d01360a98681009a40b409c900d0a4204ec5c541538d0201341d3852714e50546011854c82770df4127870502a2223c300813a809b0ddc3008319050209ec026824f0e0a223c0a8815307a201d46f183cf0cda474281ac5f70bf216d4835502d920604e480685250c262d3a806c61316692e2e3098b2494e7184c5f34903874e3c92337c9d706cf0ec453943658a5e184c5c5415386fa093c382888f0c0240b41b38365120613140a9866f23a23e8403a828082730df4127870502a2223c30086e3064a04e46f1900c8277091485b890b0276378c9d5840b27051a0630986809f333e64263923496574bd45955031874e2cea817c203002140a638382b2a04f08148124e3f8aaa38fa812c3c707f9408e80989d686630e9c936415186620542563d2e916491a063408895158d407e26384928d031c1c159861516be2c0c30a93ac8cff1a0433f91d096070f1c1bb9326958f18545148b0302320ec45634b038c2a2c0a80ed34d13ad404e1d583af15fd40369c190a9275504e611c8138a01318546674b03960628a27fbc3ad260d37be1c78dee8caf1a5c16880e70cad3fce1c785389fe30e3c8dc4fed871e259a7f5d3c50cee19e47be91b723a13f9e32490aa9c17) (ReplayFast.packedGroup 6 0x449c37181311e56396c36e89910df619324edc389064e255c4ed4a3d88ea46024efc4291fdd1f3e36887ce93b7273c04b862e93ab18fc32085b90901273e04b89da934729dc028828a933f075431f499397e214845f0498d8b56175233ac5b90e0219d485492d304ae17d23c1cb9506be032c14d93fe8c5f18bc1d48782906f4fe434c48118c9e47623c1c9df076229ea326c3890429094606782508c7312dc546462f93460eac53d45fda2da386435845698a3e27ea11ac66f046a18342b444bd83a21d1a20ac5bb1cb6105404289a6842b379410a4491897a12422f1c0cf25f10cc61988c7918ed03ce2da80f30be9107636986d10839173e2ef861e882f02f405f868a882b1a0c72d86390c5e030c2e74387a76a4a7a198cc8318f631fa11ac60d0c2631c210acf87042a08d41c387111e5a025c1984387864e1b8c8938de12152105401680970bc6386422383870fee17f211acf871e5a025c11a86670663348c19883a922b90e1e8e393fc846b3e1c2168215046a449c6f0802d064e025c1b6807505ee287c26f88b70bfa12d425c91571c690bde5c788371e2a114c78742359f0e10b47b191271bc209bc11a870d0da61b4420e879d143e12d4825922a846b3d8c1378f87085a08543fd91271bc200b40178327012e1b8c30f8235143e22dc2fe922b22ae13dc1018f55209615340678f9e842b08543e98782842b3cb43fd91271bc200b40178f87064e025c40883870c9a105c24a844720e6033c05f80cd042a17f4314871705ed1936216864d09b62e3c26d85290a3e20dc61992b3099e3c5241bc45f089a3c6a1c3c0971ec609bc1c3882b888e02fc0668e08870f3e1c26d83869023281c3c1cf8725cd08d613782348cdf19bc3c18c748ff708e48bd47838846109c626466f884a109c617464d9326273a2ebc5d713a9179e1d9866f0bce20449ed87828c0b19348d245fd831622da1ebc4db07ad17863308f028baf1814304860f19d9173e2dc89a704321a2a2e5c65114f912be9c2854e859b323416688370ac632d2248cc4b18e511ee564861115b50f467348edf069a3afa1c2c5a7154616821c1c4b909bd04d609a847108ca11ac6ec436d9b6a49344154345a41617f2195c4911ca6394209ac13508ce117c6f441359bba11b478a4097868a04d404b43298abe10b204bcd5f012d092e26d8316846b26343ce4213842648f207bcb911b75025e1c18f63070a025a079c6d3083902d605a85cd0b9e3be205acebb0b963b1204bc3831ec603cc04b8cb903de12bc12583190c8e375c1c1832b0252449c0ea8e5b2682175c1b64097812e29841c183fd204a05c204bc5e1012e136c1c18af507a23e0407b40978462375c1c18269012e187c05a840103de0cac51e899e816b0e0c13491b909b5025e1c1826904ae08d46eb80f30ff62bd425783fb224e0ca47c2842d0b72025c1f4847b1ec241cc8b68645073634145ce8063180a11b422f8db11bbe376c6e281c7016930166e684671dd12e765ce8dc108ce3b1a5cec46d08be36f223dc6d30b72107423d8f7c97233aec22b8ebe8007000c31f49c7934e3d4c00185b90431269e31f8641010e396a4cfc42d0f390e1e21683d685730ae41d14385870a269c91c40f381e60e1c1c2824b0e224b9a109d1af04250e1e079861d04964b9a195cf97065507767708e6b069a3b02079c1dd01e60e1c4e38a9d1722267a1c3c385070e1c420eec9c7070608140ee49c781e6271a195c32b02dd28f6371833f02522632079c0f3147a2e461c28f63070a1c1c13391b925cd2d060b883fc95cb1b8c893832716dd28f60798707147a298610292e6947b03cc1c2870725ce077681281dc931b178c854821908211fee2f084da8d031a043fd427984f20fea1c3c26f070d20ae6da8e588f3312e42d043d1931a0f4423784611b910f466e884631dd903de1e880f68e4b194c1bd43d78f3228f490f8dcc86833c0477d86231d990c5e7868dea85cb08341158fc081ef374477f84571ded037e07b80de833741cc8b6819a82af1bc494340f38e4a37f41c291b901e617840ab83b305ea20ac28f8ca1196a184493486531fc5055e2f08cb10a3e3202079c385237237f4172820502ae0f5c0ee826706821b54893831701e615dc2d290bd0e5920ae63a8c5f190a184432986f1105517861c291b923ca178413381dc8e4b4b9c1c28f85070e3d5c57a86d50d060d0c4d38a610e4a374c233845b1dde3e0477c4a61870a3d5c57a868314c2134c294852318b2194426d8f0094c314a42918c5c81bf325c671856b01bd03de64580f701bd28f691b844b1b91271e4e385290a3e32524e3d26518d1269e0b09198933f28dc1d88ad6931b3bfc6e684691dd121ae9ae870886c713c4804840d0aa50d2689f8de3065d065e4358197277221ac0cb8b9d069214845c8836320262984068486b93b6065c435852d1f5a2dda435c34910d6065c6f88363131921ae1b281970692269c09b9013168228f4435841f24ae297a1a4c349032e271c4cf898c938f2b941d589c70a562712572cb7b0a562dda4cfcdf1133d0d260f28349133f267c0cb83a715ca1494574499f832e2dec2928b78832f30140cb899f26fa30140cb9398980b3cb46024e018aaa3802360c8030fc616fc3608502980b065c60292049e2f15640c287f4980b0d246028197108d)) (q (ReplayFast.packedGroup 6 0x35b400d842d141e47fc89442f18d060bc479480028def1bdc3778bbc8657015c2cf855d054a0caa1e1c3af14550cae3e9859f0aba169443b830f07861a943cb842d0aaa0bdc2628f5106564ff47d048778b3e157438b85a50d72187410292fc8657005c0128877122a23144978145023e0caa6eec16d1bb337443e44dd78ea60eb45d74dd596aa180c5a74c7998f22d8251fc6e9147e39ca6e8c1370859127e7a18081093d373e299857e9b8b32e40f2456d820614d42b64cb986ee0f1c1fe81f71971370615289bc98fb313c6288c7d18a532e615280571a8e3e544de414182823caa4deccb9137936f61cd81b49b6b07847b448618c9e168a3aec4ed0ad6428a109c3910c3a084a2fac36526f112261ca8a0686d31744258921a8693019403f84a90eb90cbe1678d3e848b0da4344405b8bea2984382805a82774fc41a4405b8bea2984370813b10c2016c12290a102824c3c370832e848b18642fa824514c1016e2fa8a61049e186409d85f70c3217d4530824f02764e0c2af86e11f96122402d48618bea29841278619027617dc335805710c209ec9ad413b8db24d7c09d4a618c9a065a2fac5b30c321f343318f610bea1b4c5424a49879a29245304c4b989631f2348d1050db2007a150c5ad1e7a0a843f787f10fae1f6c2df8691273536c63088425237a470c2e34d618d9e0e8a67ec38f12ed318e09b81f9218125ae2ef916c923325ac2c444119232318a18dc41128820c6a67ac6a71f1d33ce9b7839e8903351424040bd817a423a676c27504de0b22624d07322da1cb2257c559095d1786341857f059a17822f5c8310bfd131e26390408b47013479b421180c6084218dc4c30b450b5618d8c488423084416a85ea81d703ac43445e98dde17a2528ca5106be42da671c65519e5271e9a489c6997342fc8da4c95844e19624cfc32d061e192c5559101220a0a5404983db191a267a1ecc32d2202301488283d9191a291c1868e06991b16e40c08e5b05f202541454c8b9a8a121a531c5d714c532062af81411496428263dc4ed214531e65b9860316d131de26791c8989b0cb4880485d865a301442e4c4b9fd2366a60cd33f183130ce61183a716e5302e62984291909301619683dd22012ff626985ee86b74b349df835b02dd0d2619683488023269c32184c100212e762138425177d2e6e0c083a28c9b015c32641278302049a513c3cd144e18ac87f901f0e5d29265248aaa972b458c7be4b91861637ba5c7c23923090d8e0c284f106c6484a326c64d0d5b0c2c6f782a48c9b0a941b3864d1fe20a943568ae594ca0a9256fc3b327b52b6e19a82f895470a544d54a998c9e4f12511cc0b0756288a0c5c327052a441451293ff005a062a4d7c619042522fe41e88030f0710942e3467d88e64732152c057054a0e9c1d58527135d0a9615285271ee10f3e1f2870304721cb49048577079d140e214850285fb191c45f42a5854a015c3c18fbf0cf90a9629782a50f06015c17e8a22854b14bc54c878307d20ebc1524a998f06015c52b4a8d8b5a29f632983ba891720f442188170e82122a445c5ab111509ee18c861904f51e0e53e8a9d00ae1e0a522ca45076226ba53eca9d043f015c10f4a79841e2e6a103d275040e0ffa2dbc55b1cdd0d8e2ab8362844316dc11049c38db633d24cbc55d1e3902ee05d89c28667449c6ea421780ae085a006c0430019088619982208f9f1f3c1d683af132d29de53c80d094c7478491f8cfc94c30a54707918c939f19246ce828b2516020404a8a491efa2ca436c8e5b03024412493c803139d0ade85583c7056e443a0ddc6e1124d04b6016812d0375292614a8b8d074246142608fb6948f192414a90f527fe3f340014a198ca6122a4edc3971ef1249e3248926939f10a46b049b38852171a326c7070c9900ae015818a9347015c65d49958e0e4dd202ec09500b911f623e86328f331e642d34957a37a4e1c32793c290bb0f7490493391cf51d26296926a8d5b1d2442e86ac929714bc56f488f86ee0f1c87247e18abe1f8242ec0fb0705081e0f982068ff70eb45314127824e06ca302c6051d9d1f3e52383b11361087e296821e81670f3405946758cea26ca10fc88f043d19f6297867c8f0721747f6467d953219d61d883af149119367fb8a4e8c5f09d47f84605874e275a0f4c2d107de07a20e8c1db23a105ce0b9816f03a205522f3c09325ad0f5e25d84b90e650ade15b8ffc8713268c89143718b66286218dcc4d198211d467843039f7646aa157c2950f9e3cc2120cbcd183e11d45fe42398cfa19ec8e842318c96265210ac65108ea4ada0cdc475264104c632580bd06060bac43441199e5642da02bc097139e015c098811906e22254503862e8263193402b8701064e449c37183891e5a37844a587fb1ec648e401785b50cea2b943c141298636136202bd37d0712015c10a832712ae273c04b813107123d8c19389570252015c10a8223139e025c31786ff0bce0aba098cf650c5d04a61c48057042a3d8c11c9127048248e419386e313b61bfc0948dce80af04c412083891ec608e411889db24823c2c37d819b04de10b4572805707ad04c612083891ec608e4118832712ae48e44ed81311e161812120c3891ec60c9c4ab92390446025c4ed8a61042a3d9437f824106be179c1cf4a6187123d5c4ed4131864e) (ReplayFast.packedGroup 6 0x3acc14491e3028906762068413033906ae25a920b1ea206762588eb8820b021c2a481db04ca4dac00e85b90136192487a8f4f04723fd207bc0d51ec200ec2588eb900b200ec720819d001d036e75e80d59b76035406d8eb9089a041206dc03b1e9244a421640b58d4e287a057d0991d7501c66ab800f053a3a841568eb501b602bc0388ec3006a015c83285f9016a3f6a06dc00f0d5e136a057c4db001d01c61949092807f156c216400f8082003c75f826f007b11ac761400f801e3b0c2358ebe801f01c4750803b1c8200fc0818e7f0106040472f8ebf01b600f401a82751d6a056c15690051d2a1d542c990bb001e1cfc05781c31d6e0bec7608f4303d101c613f81ab1b7600ec7208ebf01b600f403887450e9e452c07b8ebc807f3afc047803e8247103415f8f50811f114c7b08eba807f00fc75f80db0076390401e8ebd091a023c3a887570ed21f7c091846d1b76114c23585291d763b0c26a827502223ad40f4c6951d8903de01a8f6101ee1abc6b641ab9b763a846e18eb4824300ec7208101033200f45c0876f0bb61d9c6eb8120832300ec720877d20ad051617382f31d6a03fc75b4107a0da12ba082d43f1d7503fe071903280b310347a491290869012e01d8e41006a003c0f48e21053a462a020cebf08da36ea01fc9791d7100ee01d810d021600b402c8ebb007e3ae46ab845f08ca041201dc0591d7600fc75c80410076117c2338ebf1b76012c02b81450ab6141c2798f4680b319a401fc03f0a0a041a01fc0ff1d7610bc02081ab1d7e1f2471080590076162c6ab845b08b236ec761815902c209bc13a8e5f00ae3a547508eb5037e00fc15681e921763adc0c88e7f240e07641af86330ae2418446d442f83563afc2068f49135210ba0d5c0ff033d041e217804100ae1eaa07fc04101fe041c6dd84b302b2397c84c87a71d7d041e23690991d7d03fe02080350eb2102c0838e5f021239fc0e2810d021603fc01d858b1aae21a40a487710f0e1eec74a81611b7611b423881059d7e3b0c25b8442808304140208e2100a200ec01a8d57035612dc04d8db309bd06ae75d81ab0cd3113475c41ab808238846ec8104833f114c75d4105808238840d5803b0aba169a06ac46d1d7d01060208dd11d71034e76282d31d69010602080d501ae36ec0b08e948083010472f84670cd10106020818d0076162c08285170a2a3aec76080d3033e3a540f387850e9e023c247868681a739fc020818d01a61d3404740d3891e034a082c041031a04143a9844d20ce023c75d8ebf091e3af49868f51096e00ec01a8d571be6137a082c18d0076162c2ed8789020a079c73f819f1d29262e34786af0d463ad476282d31fbd1d668578e20867f0cfc8bf403b80764b9c3e987591d72113475d898b1467119c6dd498b8eb23ae47a5897988be3afa3acc03b085912ce02b8d90807700ec75f84b31d761d643d38e5e90d314548358ec08f4f018401a845f08d611b475c8ec31b7609bc13a811102c23a8475a8ec5026e3a5425382d30d2a06fc3d390cd1c411d6601d8ebf08da19a60ac8dba896700ec2298ebe807700d401d8eb920ca12c62268eba807700d4832850500b2355c9a380bd09b613747cf84bb0076418476187110bf202d41b2800281f325ac76140d39ec23af201ac0351d7e02fc22f84531d72417c75d4035806a3b1407a8dbb0123119c238845b1d723b0c0888eba811b3ae48368eba806b03d433491c501223b043348eb901f63ad416980f51b76017c0778e21006a03e474a8f611d7a12b424788451cfe0234848409181f63ad416980f51b7603bc710803500f203e474a80d30966070c808408d8e8a1d3c3a186691d7203ec75a82d301ea36ec02f80ef1c4200d403c80f91d2a034c2588d010eb23adc0df8e5f0122123c75e93cd031a023441b409181220a8c41bc39b1d6512c625884ad1d761a1e8fe8ebc8cd303d46dd85e1a13212be22d8eba882f34f438c43ff830a26d21a3c5f70bf613148eb43019ed218d45b242b988e6007c64686908287157c0a18346825b045c193818124e20ae409640039bc20cdc60c805716d2377c532805716d2000c6ef409f8c920a548c28b8d1c1e027c26084171ea621a2001c1f70cd2262c001830107fd000e3348cff1316000c066817d073e2e141d086d519b2138414a84d30d0e1cbc4c5866902fa0e8414a85e11e522e1466c839f0db62ecc68186611d923c241a68e7703be43ac79085651985000e334898b12f212bc67d864922020a5436c8002895f25e441b8a331a0619a467f8cd922d6330c7b781850db612ba519c66924aa262a4bcc8370cd217845d9805716d20c8c4c58979092602fc5c78cfb1cf61b5437290df14b6330c654828509da4a142d68cea906f19a44c58473171a398c67d8cc308ea313a334cceb079a0f244c589790cd2192414a80030db20e8c64680571bbe2da2334ccff079a340c2f08bb30de60ecc02b8b69064633ec33485ad11ee213c40b88331eb6139c627847300ae2da41d784751466401c661472591ee214c3a0927b159e20dc392498b95a20eb46f045e186ee32e41e3898b00ae2da438192c30cda37ec2f081851bbd378602b8b689317223c4c54ddf875e28ca4c5ccb913152e167fe81ff0aba0e940da80ed24aa026a551caa322020bcc705492f8de2194c5c248779e92))) (q (q (ReplayFast.packedGroup 6 0x4b6463c4041a8b205b201dc095058900d662a8035151e00ec5ea821306160e4457a8c6526a6004a01ec03d00762f5201ecc6d006a2a3c6a3866d18d20fa4026834b123a2484635803d18de400c2fa8653108647cc2d187410cad00f601a8a8f124610fc91a83d31f321c0c59183af13e20cb43158249048a124a01dc057138100de2ac83fe80270fa46338c6f123a248463586550c0600d4547801318da19342d192cf27c6387c51f81cd10860b3c6fc403580ae2a6a009cc670c0619541f486ef27420e4418583b30cb2088c3928d9d18d1003e37486f6800f003c75c80071465003e00780070081003e84c800e800f004c75f803d001e00dc20580071d2a00d40ad8e5f10d200ec720810100b23af40098ebf094201fc088826f04ea3b147508eb505a6039c34a8fc5229a072c0e48eb31d823adc2618f74806f3ae44bc8013801e42640038e950026056c72f40139d72003c25b80071d2a355c07b826f1d42004c7108049115e418a009c03b1c82040403080591d7a101c02280071d2a01fc02580130e6e1cfc3b780368097016475e8407091e00ec7208501008a01c42158101000e3a5411281250eca012c3b54071807639040038e950f8a1f0c025c73f0eda00de9e88ec113163d52007c0071d2a00dc75d815b001d00de75d86691cbe067c75f8ebb000e3a5401a80371c42116c6dd80711d82072c025845901b23b0c13a8eb480e3166c97b404b88b636ec28b803b1c82040402c8ebd0952019403f8035266a3f143b884591d8609d40258eb509be472c25d8ec4806f3aec3d4800f88b636ea003c071000e003c71080371d7201547e54071800e067c75f403792f2001e02c8ebd006e3ae4003803b1c8200d40388e7f010602340eb844d1d7612dc8e880bd006e3ae402c8ebd0076390400380711cfe02340eb810f089a3aec25b84651d8600d46ab91571b5101c6081818f0a6a406473a87d080971abc35180d2806f00dc72f803b1c82001c0258b810ee21e1c038808f0146079c2c580350242388498c84db09ba0c3c25d80d2811f001c01b8e5f009600ec720810100b23af425581c303c601fc7e280d71bba3882025c51b015d00de02c8ebd000e12ac0e1807f007639040258dbb006e03740478e7f03ae404404180350596474425d8ec505be0b6441b8eb6811f36ec01d8e4100b23af44dc8006809701c402c8ebd000e12ac01d8e410b1e023c025856d1cfd012e04180af000e163c03880591d7a12ac0e1807f006a019422c8ec304de09d47508eb501c6012c7dc8eb705a64164762408f8a2602ba038c03b1c8206340cc87c91c41001e76080591d7a001c2548ebb095a01c4762408d8076078c0b64071a0da3ae423280f8800f001c76280911b7601c40468eb703823b040f180591d7a01fc01d8035011e3ae40b681df20da18d475d8eb305ae019422c87611d861cfc13782751d4247ec75a408f800e3b14226846501f23aea038cec103c600ec07280d701c63afc7108eb5010202840ef816c800f001c75c8ec100e2041c6dd4071811e388401d8e410332035c0038eb9011a3adc16f864f03823b0402c8ebd00fe41b475d806508b21d6c7dc8ec30e9e162c1378071175d023e0038eb9011a3adc16f8ec1006a355c8368ebb00ca023c75f84b9263202947a784dc811f070402c8ebd00fe00d4072859301323ee2003c08d00b23af401d8e410a02119c6dd80c7000e019475d80db1c42107c22f84651d7e023c76140db891e3952063c0591d7a01fc0468eb703820b7c2338dbb083e00ec720845f089a119475f8ebb1d86023c71080d7091e031c3ad408f9d6e3b040f1803b0b2e09d42878eb507f241cc1f7861b1a45023606d8eb9146600ec72080db1d72140476080591d7a00d40468ec51eba3d0c7108083091e39540818e7e811b00ec72080db1d72011476081e1006a023425c8f691d66078c02c8ebd05b2023c79f8083010239fc0d881931c42215c2478844811f016475e8eb30c4600ec72080351aae3ad407b826f1d42083c3d08e2109ba023c26f40f79d72119476140db9d82023406d8dbb20da3aec07b84591d8503de0f0803509723da4759826f04ea3a8475a80f728523b1207bc0e300b23af401a914d0d1e137a06dc5e1011b3b0475f845f08a6023206ac8411a021e9204cc18d2199003e01d8e410332003a047cf191b6644da02cc03b01ee388406a804900b2023c0918eb8811f036c0c681051cfe026476081c70076390408181772031016675d80d50076113475c8059011d026607b8e21028a3ae404c9137146502660a28eb901ee388404c8049146502660a28eb9097e00ec72081051cfe040c07b8e21006a02640c690190eca1de40c88e95035a05fc242853302f207142338e5f02b636ea0c8c03b1c82041473f810320321da40c8417f9aae43520a2c0f71c4200d46ab918b0a8243549644105820a023e0478ebe81b703dc71084731e32036a082c0f71c4200d46ab84b503561514082818d0132485400e90d5090504160d5854b1aae00d407b8e21020a05140bf8f190f9236ec2338eb8828b06ac2a2803b225200d407b8e21096a39047cf8145013248543e4801d1d720a94241850106c227ea0a2c1ab1aae00d407b8e21020a3b0425a808708e606840c18e950386067424180db0c420b2c024913700620a74147820b15de) (ReplayFast.packedGroup 6 0x267208ac0410e1a1b5408d83430da6281c59b811518b213fc144c3af1409045638686d502360d0c5038041166e047c0608a0480831c4430e8041022a1c3436a811b06861c443698a071eae0afc27f90b70a12142c38b84db1f020c5c1378f1925060a2215fcb1f18c2317462b81c50766439464a8a8a808306b408a826502363e547ab8a070e1a1b4c0d691290a1615fc7c08a0f008205cc0ad843d1dea145473342658a4600d208ac11504ca047c28f8f5701822832132c1150e1a1b5408d83431eae147c59f4115822a06b608d87110c5e32220b8c3b30389045638686d502360d0c08a81ad020e14fc59d8171166906b608a811f0a7e03045008a03141205c62138bfc822b1c3436a811b06860454095c51d020d04567ab811f01820fa42918a9081831c447ca81ad03ee1e3c0b840419f2a01041fe40b9811e0e3c15f80b9011e1a3408a8205225e259c06091a32041023e15f80b9032e023c035870307ca0cb498b92950c5615dc5288137132d023e29382bf032e3ed405c855b06ca099437381ab107a20ec40182cb13b2023c74f91ab083e0ce4438890b0552334c45392ab09e604aa132c2bf17e20e9c1328b3e857f149c02b82bf0c090b2e06883a717d50afe05c8ff3051202e454e8748851f015c8a940b9851e02e402b8994851f298405c80570e0e4c1c1d6888f099502e605c8a60851329141d689e681730a24147910f078e02e40f287e1056a4f5a05cc3c7258644a41bc92cd01720d6a147c13705490a2602b890314ad099609e8d5f23ba065a124c05703ad09165d8843d173d08f6325861d262908be1d38192818f0614063422581a20d948d5414390fa050a110d2ed16c1083e0268708841718442128c76838b18440e29272840702cc0f2412d90061b045b685c681ff070407f4025804a04b20f4c60f0d2d042e085833e81b71ba406d41e78c8e3f1a0efc22f0441075e8a98b72838f1b344e141b18b6610520d6c393232906ae0269002833b06a455541938326041e0bb818f16aa084c083418f82ee063c5a88af50355063e0d58177020e063c42988b107224e841d992731f062d620c7c177033a063a0d5c177031f2d5c326818f01a205dc6a38106833b2d3c5888107031e0344324819d03431d043ed8807077a10942d48956831f05dc0d0818f1f2a2d5a0c7cb4f034205dc383818e83432d3c0bb864d16ae06842b78b5883432a34588419d8d1e05dc6ea8af516a105de0d08b55162206ac068817716b2194c0c88b4e82ef06740bb860b16a106760d580d103422d545ab8197033a2d3a0d5cafd15c206ac01a817716a206845aa8b11099e136c21181ad169e10b43089322835b4c1c0d5cfe7020d06860d081ab260d06860bb8f7f16a105de0bb8607169d05de2e48afd03422d640bb8b5724de20ec79a81b115d24b7c6df864f0ac2041c0cb8649052a461487a85e30dae0a9487589d482ef06845ac85c915fa1f4c5aa81c7114649cc57481ad065a03447cd8817104e0fac0bb41c783422d643e98b55169e07162d58655109e214442988030ffe0d420d6c107076631320d0c1ad03422d54083882d01a216c458881ad03422d545a783bd10022034083864b0c3a3b64187864f0d724bfc9d980ef050a0b120d8c1ad03423d945aa41ad96ae1ba40d680350e1220f44018b110bb22d3a0d6c1a116aa06ae57e81070efe2b820d0c107169e2c442d584cf084a23fc1dd88091006193c32887dd104e034434f8649052a0bd43208aab08e6022424b419f8df62172083c79f169e067c5aa81ad16a206845ab8b33087a06ac2b78b59020e16bc20f88710c4906ae28f8034833f067c32381a116ae22c40d5879e835b1e7c0d08af516ad06ae36f87190c3a0c641c883e2834319d43cf8dc50c99067e0f28674831f063c58881a10d262d44212819e83432c440d08b5716b21b9c2128090831f2d5c59986eb1622063c08180d0831f2d54026818f0c9e194c91a8b588343040c5ab419f90ce2d5a0cecb11032219445a883c50327295c5ab41918b5a0eea0c7c5ad0c421c242458090831b047c01a417f871a1c320bcc6550c12387a0bbd3b10d3101ae6db806a82a30df46be406b80d638020a2cd21024b363c2288d8680d715cc98b806b024a05140a8806a824b015c31b85730aaa04947064151a35219c4817414580ae01ac31b85730aaa1cc4092c6d302a101ae70191a90ae6155409292590e621ccc369864f0a9a2664239913b039e080c11c806b028a05dc15984c9032e000c0bc861f1cd905e60cb83f51772455495b4177943a496424a81670c3e0db20a2c5730aaa167a092c203235215cc2aa812503a60f7c70686d323521fdc8e841258d42167a091c4cf11fe10948e7849c81ef2d2c07b8b3c824308e479140f781ee2c6a087c6110caa222c9b28696820f18446d34105850a443a081ccb90c9903e6266849d239e23fa07bd0c501a1039651b8a1708ea27b206ec55b0b41036e37786f5196903662ce859906561ad206bc64b030a156472b929521be1b3c18785dd25023dbc1da893b0bce1ad2069c1850ca60f047ad828508e6031e73083a2815f194c39240a59b7a0b12051cfcd2789026614683c907410246068808f86ca297a046ccb901a101c62b58bf480b31ba443585d4804f009c0428017010e08f43248642809700bc00e823c808b)) (q (ReplayFast.packedGroup 6 0x241c4ad895d12ca022c4a3431785f60b8c16f88fb06ae0e9c46042fb80f601fc03c898512a6251487090fd20150b7e17182df11f50b8e03f807921c20b5c3ea87eb10e50b7e03d894f11ba293449e42d9874e231a0d8c07b11a624949298948822b024c04a803702fa060414a8d9d014604540d889c6857b1b7c03f807d11e2256c4ae896522062054429936911a2061437f832d191506a603f890f122e24348b581851209062e0d482fa823f015c08f40a58026029208fc2bd254502964b782e3014a25fc18b90e9103a0b64758892c814b029443a811f0762225a08fc0a510ea0c5c03c807d037619244968295031627dc3718d611a4e230c0c493f7023e34da0c5c91310ea01fc03c83af1186062c1c485a9044625bc214932085b3029443a831700f601fc3f983af219e230c4a886e313ed029618b807705b20b7c052897f23661b2c195cb290653192414a8b94814b0b7c16c83b3062e15740ff807f00fa0f341e583c70792261c46f86f324fa260c72b864b06261b3c0528f790126477c24f86b485b30b4c18b8ffd06160b6218bc01312820c5c00983290a3a24b2194c0131abe230c15e90ab075e21d218bc01312c10bee02b82bd20b50b8e02b82bc85bf015c46182d9875a225a16bc07f00f201f488d90e085a7015c46142cb8dbe015c15e9220857f46bc0614293854a298411086e10abe435432682458a5e091213cc6d709e213cc51242218c26088432692b484a3015c57c424580ae1e7a110c057074e19340c98221048a14945864245874e4ac4384883b1e6a2984152852b163e2b8c01b8b99165e38541578244825b10a4295812d0325092e1938aa2848b2984383895f03ae422c268852b1da22c9c17a93511ff108863cf852b1485081629780570065030e04280870186031484040eb8c960c4c075923c835b3cd440687212766341a0c7c2a525f9055e02b8220822b00bc32485bb052602ba060c0311ef64c0a057c63f110a190a020ced51dba0fbc74d4033875a064a00dca95109232d2009c3910e22187402b8013003602bc38886010e1a1b9436a80330caa010445380c107660e741cf8dfb07fa4a9c1fd828505c205d408382e304020bd48e8869d25c6209c41288171e6a1af495d871f166203442b0847c8183071459a40418036004c29180c1031d00ce0098f57167e0304019401b80ae030400d80130067148c083401b8026015c59d4013822a199c009801b0a722e2a00dc667022a006c0098c5d0a52325a009c01b0cce04545038f570066147c29180c10025006e333801b022a1c4438686d31eae242c438857f01be06b426d804108ce117c6f340419e2611b46ed401b8e22187400d81150067327c29180c1199d006e08a8f950066199c3fd811500663e543338b9f1eae2eec05785ab083e1c44300870d0dca1b44503801b044609142e188010ff2055c2e98d791769006e18589770e1a1b4c5038f95085a006c13c816101e213fc28490cd16a500ce38886010082107c1d68323015e16ac08a870d0dca1b543698f57075e309c91f880110163cd43da87b325d6088c10283b306a6092c30e8a3b199214e4019424b87660454057870d0dca1c84391865b0a3214fc5528a09139e32b2102c115066e1c3436a83fb040a13b433390e513423dbc55942058e2218741858aa4822b08140578655022a107c02087110c021c3437286d3140e3e04125827507f60ecc390884f10a6200c3a08d9b237a10040b0842d0a12094421e8c34849704540608a071f021a3c125420581821c343698f57040a326c28f8035150a4ae2128c5051c8d08163478337015e1c343698f570a4614a415f8a851451045605782050e22045430084d30a4609441d686a91e0e2a7a128c205022a02bc38686d30a46134c34783371eae14a480b83af057e159428388710abe27fa102c1150d1e134c291858b1eae328c26d8c3d084a3ba20d6c275035904565038115040a24ac8b68dd308ce3bba102c115015e0cdc32786550ca2010438686d1140e3d5c7ca892b092a111470c84471b46033491581f701821eac66f92310c7906362228447005e094208ac70d0da61c440208275035a08140c68114840b0104388896b08020584722844d1c8d06b61ea850a831b02bc32a871104ea3d5c1d7840103ee27f428f8a0c822b0f5472640af8182281c7ab80af1956148c66d40af9eae281c38686d10dca1c443008115018214fc1d686d5059606b40c68f57140e1c3436a86d10dca1c443008115018214fc1d682cb0e221c3430086e50da2281c1f4820521ca0ecc05784d306f6193c29190f519490b2e1f48959199a2aec66b90e507660ebc50d80af0dfa0f245238cd4840b045450383ad0a462a820d6c523194d06362918c9c822b015c503818d022a2c9c45c8966831b015c0838523140e04aa08aca07022a04ae02b8b36822b015c09580c1840a1c447ca840104ea2d02020c0410e1a1b5408d8343140e0b2c0608b270a3e0452060c2cb0082281c16982cb035a04540208a07018214740c68a1a85a703044fa42cb8e2218740208a071eae046c38686d3216e44a428487170a1613fc36a83430da20b2c5b58107168a2c545b38fff01a20d1459489b685971c34369811b0a121c5c2859129216e13fc02086d1140e3d5c1d78a35143627a45098a311ffe28bc1d683451652) (q (ReplayFast.packedGroup 6 0x4682004c0310752004403c883d0012083c37588870012062c602801100f220f4004820f0dd606ac4a2400980f220f4008800900161bb488840098012002e018805700f5002603c884f006200d41dc92df1b7e01dc03c87b70316188400580090156029c054865f103e1dc43c98243069e14540a44077802201e441e86ed0e121edc73985cd263e065201ac01100f220f43768709034a00c40c583e9006a261402b8e15172d00d60c58011006201e441e86ed0e12180403b864704361efc01a407b874e226a03cc05700fa023403c803107d2004402b807b02ee1494452407b8376062a03cc0df00f2029403f807b0fda433c0c5890500ae227c1d7803710c9029601883a9110501e605287c100f2037e01883a7027d02960188057066502361d3803080fb037c018c011006201f41b280a5011a4b7446940a5802201f41b281a3029e00c4083864d014a06ac08f898080fb01f408341a38022041c0d1864c834b183421b41a38346023208fc693023d023600880310356053c083808d12e1068e1118107002200c40a7827b023d053e0a780110062041c32681ab130a01dc29d419580ae22ca0a7c0110062444400886eb0dda233c00886e9086e2c0c083411f9ce610da046c3bf017100c6083883d102e00c408f808c80f301fc03c9124823f2b94008407d997201f2046c011020611da018c107006201f63268010806320f440b810700fa43a401883ad00ae0232018c83d102e041c03e90e90fda01ec03f811f006232e46c4894d219e24a415b887312b500c6083883d100601f440b90e9023e00c465c88bc80630044026807700f601fc03c86e3029e0dbc192909b27aa08cc11190770b8210dc2d487050dba00c47468e2b034a071a018c7050dc64a6c3618030823f0044081889280fb20f440b8cb912d201f4868905d12e1041e16c810724c501f6008807f00fa439c0d541078346047c47d801100fe01f40d3883d1076205c79a81951202440c47c8c4d0766168c9398106832b069c41e8817034630140ca88f8834f00440d1804d0e121bac47441a385b2498c479801111921bb40cb811f11f601ec03f82a50c1e1c2441e87ed006e23b429e84ed11d1047e008811f10c6015c44e83ad11021dfc7674195a1d223ca0c5c0b9002102968d5913121d100460c58011014a015c42f418b875e02940089304827f015c450411f875e0b62083ca99086d004600882d3014a00441d388fc8023029408f801081bf0e9c1d4887a8023015c00880df0752498c43d40df8022220402b83ad113900d61d488988023004403f8079006a037c1c08e2a81bf004403c807f006a01f47128d05073605f416580df0b0215fa06fc01100f201fc01a807d1c4a0a54682839b1c66496471c81070abe037a083c03500fe01e40088e3900fa389414a8d0507364964719810701bf4fac06f4107806a01fc03c80111c7201f47128d050736496471982cb03460b5c0d381b11c35037e16580df020e0b8c47883b911a100d67c882cb002201ec03c8f51006a0a549bd936b027e06542438023083226440c58e131c22112c70b418b85964b1c0c540359f220b2c00887cb02fa0bec16f8035258e4dec011818b857a062c18b81a885bf0e6416f8a410bc50bee03c807d0702388a16fc6df090a120455586ff0df632da01ac07715560a548c287cb098200d20d8c07f00f21c7471d84bb1c6e16441f688f0834f004403c807f1a0a01f4712839b1c6605f414a82cb00ee16140d38e390efe4fac18a82d7034638a470d83ef11da159447841a780f201fc03e8e2523ae161471d8e390e3a041a0c5c2cb034e4fac15e81a905be0bea01ac17d05fd004603b86df031600440d88057006a0ccc47941b1812602542ac87bd244237fc15d857b07420f7c8e8403580ee025404981af0dbe01ec03f807d258e3a0415d90ab214a00d20d7d105052a0cd41d083e1024100d603d807f00fa4b1c7408e7d056a3a1c1f888e111da238c73888f88023062c03d807f0022192c3bf93eb0f4606bc16b80351212241c470890521b615943f887f3102a21548748dbf121a232c1969104806b06c403d807f00f20cdc4a38035219e10a4895433780fe01e419b88ed123610a424d87d5101a43a41d3894d221a22a219bc07b00fe01e486d85650fe21fcc3ed881510aa126c874842911c624a46df9105065a23320d8c95511e606c41ab8333874e22ca16bc07b00fe01e44a989171266433c3f887db093610a44b8401185ae0044083c96505f6245a008c18b05ae0ccc0498095002223c44a38107066e15ac49b4107a20a0c9c1d38106802301dc03d807d05c6441432482950db20cd426d89a71d060e840088f431cf2164474242e380fe0b8c482916b12190cce03d807f12ba23ec4c2894f21b615943f887f3102a21546df88dd065a441423b42d783160cfc16b88fb121e2614266833307660ee490c88dc8667156426d8093012a01ec03f807d1d263a0c74882eb1bfe12fc0f08f5885af025416b42d980ae227216bc55900ee00dc6ff80190fea158406084f713220ccc16c88e111f20b5c48042d985b201fc03e8343121a232c37983b924f90d0e87982d70faa4a3c46c433f8ab2062c04a807f00fa23c44ae8965067e00dc6ff87f512b6151c329910313222054468885325bd0cfe03b855309f213dc060433780f6) (ReplayFast.packedGroup 6 0x1b2c36486df0dc200bc9f08d8308d2346c12d85fb04690a6e19f8343005e0c346c7402f85c24f9c7a38f61106238640178a1f0f9a0a6a186c2e10dbe0974357861f143e0c321a1c6e10686365c216845f1b0d0d0e139827527c224fc68b433f8dc210e419f845d08a2115c19482e127ce03ec1a182730d5e0c7c9ee80a10cba07cc1e583fc86874f846c3433f88b20cde1928d2104e235f2199c42d1b0d0ca62168d84854f1b8421683290d961b7c37087130cde11341998f610c860d9419b82a71ad609cc6b243379aaa09cc6a643339aa20a9c6b443299a9e0a9c6b3432584e609d468b4151832e0d940a8431788c235d2070c5c91a2e001c6a680e108ae40546bb87430bbe3ef490b8d7e861b03ec18680c509bd0c3636586c9014217aa180c6df05650bde17b865b0ca233da17dcce70b9633a217bcce319dd09fe134827304fd0b8e6cb82e31a4109fe370827f1a2e1abc6bd8463195d0b8e9a5900f05bf118c6c342d988de361211dcd7b08ae35da0a3c23b028d002e005919685a3159416842d790320b4e2758dac85a313ac3d842cb81260254626832d0502441459481811cb505de0bb8192848f194c12342c79ec218a42d98354855f2c944cf42479032214461f4221865216cc59441af8e0e068c04780d580ae063a047c0d5011e088412382cb02430a54324819f058e2aac186823702421a4404381ae82430a54324819f058e08dc555830d010604820cfc081012602540d78121830205f4090412d806e0aba06ac12d180a0352096c08f0346015c4df92951e5e0a140ba812d060e14ac563412d83a220f440b808f0346015c096817f074e03442d6819e825b0b440e8883d0fda013402b8193025a2c3c94c916685a3074441e804d03460e9c493852b17890aae187864b23a638f2047c0d5011e301405c408f854a035416582d10cf6029c152808f01aa0aac2ae82cb21aa3854383861f1892363c2168d8705ee114446d8d2085a3157486a86cb21e90aae1658e15205109ee02b924481ab03540d180570a424aac1d68a80848f068c02b9344811f0a94053808f280a157403582cb0cca091c323872d13aa15e41cd830103fa3ab426c408f8346023a053c27b04720b440d182ab00ae029c29092aa85a30aac05386fb05a10aae155852d014d0aae155851f014d0aae37d823300d620bc3808003014e1c0c3728ba119420c8c2d5873d10020aac0bd8c3a8557181c650427b8e060b2c16986fb0e02000c13d823300d620bc05386e50cde0b5c3038c2706460aaa16bc51f19410b4e37d87030596029c168c0570a3e2cf2165c1a3032d035602b81a31485029e11980570df6029c06a8a9d2655035637d80d5014f08cc38181a3032e0a942ae86c921aa029a15ed2f316850aae28f8ba0854706ec91142398da21b5411c4289837644ba13dc5ab0b6233c2121c1e5137908e6880872721e908ce37d92e68377068c2b783cd03ee015c3a589bc83474cec15241a18ffa239a0cac1cb032901e603c81db1e6504ae0958be900ae28b2095c0130256000c32681a119260eb455083771fca0a220d0cc9d0006162c1028aa1111e0a4a0cfcb0b01a24684590417f82fe067c1528bde82ff2f5c5df81a1033e2f7c0268bd10dd605fc4d68bda82ff0684119817f180a2f820bfc23302fe00dc5e9417f8342067c5ef81d110763cd4755823300b22f640bf8bdd0c9e194c11c419f80b22f641e281a080b32f5c0d0834b02fe2f742d5860300ae2bdc0cf8bdf03a23fe41d688430e82068c02c92c50d2e039c19782cf1f65068e1218be100ae2bdc0bf8bdd03420eb45358651180a2f6a0cfc24317c2015c0bf85c90342067c52141798caa1c6c30185ab069606ec02c92cf02f23fe42d18843065e204c3a08793123e387425180e70345090e2d5817f17ba195412141a184f606845ec8bd70b562ddc0bf8bdd177e2e7426788ff0bde20045f0805700d62bdc5e8930917a509ee1328bd0834308cc0bf8bdd17ae12245ef861516ee1bb45df87091086065c32481a084870eec5df4239a78a2f6a0bfc7d317be2f5c0bf8a5c8467015c9c8417f80ae2bdc99986191efe2f7c5eb861311ca192c18787bf05fa2f845ed8b9d21dd03fe0e082d101fe1e240bf420f8db60c848e0850c83a306ec05c820f0dd607441d683a71972301453641d1841e06ec02b80b90dd21bac59b924f00ae301495541bb809a400c1f98057009a400c10786eb167e0eb455480b90376252a047c08f0cca191c84a8129079d035602b8ab48013002406a41c780121cea0d8c009280d06ae0048368835300243dc41a780123402006c0090019069600487c6834700248bb419580123f120c5c0090e6d05fe004875e80e301c460a417789a6497a0a7c577060105267718002827f178c010413d82fe04f44ba410791aa0964083411f855647b2083c6fb23da19ac30b9034814b1c6c05240df80ae2d141d38bf681570fa4054c0572725029e02b8a42814b0e2c03e408d80ae2d8a03fc3a713a500c61e680311c2a027a03ec07d06fa01fc5a38cca80ff149c647407d80fe332c03e864d17fd01fe02b8b4d00264b9203ec3a700ae2d3203dc07b054e0ab46b1407b9a920a8c6a540798972074203bc0571c9500d62128b17239e16fa018c3cd14920a548c6918501260e840ed823880230a547f5400ba3ea))))) (q (q (q (ReplayFast.packedGroup 6 0xa5432483a10516045415240058c121a6a000c6e1000210b401740018096007400080050e2609dc359402f8096000400e86cb0d921b7c017804900a20aca024c04b003a012400086cb0d92361c2268d8f00a23862024c04b0002007436586c9005e0124028c25f0bed00be017804b8dc2012c6bb844d195d012e00e804b1af6000436486df0dc21c4c9f08d7508ca35f4131809b1c31012e22f8d9e80934f8400080050e261ad436f86e1056636646b98d971b0e1a54248402f84ee0072000c02f003a0124389800500020b2416180e900961c5436793d90b42471c31a404984d60072000c01d226e007401781650096012438a86df0dc206e4028800100be350c69281990ad205aa02fc01d005e059402587150372012402f80510dbe1b84371822700de2cb2000c0051a6a34e4156800080a31b7c3708a970a3e2a9a025c02f02ce0072024c0490a4e05aa024c02f003a1c5438981650a5a012413b841680931b8430a83650c261834639866318e100be00e86e1009635ec017846108aa35d49d78d76805f012c6bd802f0dbe35f430f85df0091012e25d801d01ea137c017c6df0dc200bc3518d7d085a35d411a866f0cc60d92017cd7b000a054c017804988a635da017c11108be35d200ec05100f6012400e809d009600ba04ec0050e26054c35a8111127d01ee03d8049003a1b2436f86e10e264f8468c844d08ca346c69086a320e640ac04dc371017219ba03dc01d000a1c4c0a986b51a3a114c22f8d1b02223462025c61920e501260248e430096012400e807b013a186470c407ba132012a037c51f02d5012638a86df0dc2347c0378d0f0a2a05ac68692e700921682037cd170e2a1b7c370815d0b424b9a025c7150b3e4f62024c1631a2d0076370804911ae0074024845f1a3901260258049003a001436f8fd308da35749f08d850686365c30f85c91af609b46a9811321d9012e00e80051ae2012c68a405f8dbe1b8414b8c748097001423193e11add012600e804b0dbe012402f82b31b2d017e1308d7a8093012c03d809b0092017c1be8f2880bf098418080051ae6355414f8d6a8093026c130807b000a01bc02580491e520a0c1ae846f000a007402f8d731b0235040e481a505c63662024c09b04c201ec002801d00de3f4c0258713058601246b98d551ad64d2c17184951b32453c6c940498dbe01244e6409b80f6001402586df161101ee03782571285012e025801d00de01ec2f28d970dc2118c199407b803a01bc025934b04c208ea037c06f0097012c00e86e1068611bc194404b803a1b841a188d680931b2c3708713035e01341b282f1157900760248601003a001436f827d05661b2c3708713085a0db425b85f109be03bc0258f610c79012e389800505921b7c1b28dc708f6001403d8d291a4a0a7c6934049803a001436f80a10c3e17240248d151a224f8468c844d1a3612dc2f28d1305ca2ae46854049803a390c25b804b1c8612dc82f86df0142187c2e48e430bca119c024809b1ab10286690802f1c85026e8768fbd0e864bba037cd2104c2345a028c6e11c86346c22688d68097119c82f8d4e8093001468a84671add00be25b905f013900769f0802f04da0514017826d003a0274690401d88ca00bc1368d191b0e007436586c90dbe180415982550bed007600e809c805f367c2338d16803b1b7c2e74005a7ce007400282e7009200bc262905f009634641a180b51061012e002802f098a012c35388da809709c46bd8005005e09c4262905f062e0122017c02f0092180400286cb0d921b7c2fd82b30d4e0b8400286df00920acc353801d08aa038468e402f803a00ba024c01d066d001600e8005005f096c12c8d16800b012436f8713005e09d413880050bfa0acc6be40058092001436f804b0566356c18780030c262b0a025c02f04e209d46be402f8092007436586df0e2600bc025863d00a2026c6904051803a3d8468d86e1085a03b2025c01d06ca345c1398d208093007419286cb0d9217dc024898e805f007436f86e1005d012638986cb1ec218f400e86df0dc2096c6908365005f10b43378d18803b1b84216802f04e635d400e802f228209cc2318d7a805f1b84216801d00de012431c802f08de0d0c6c24049803a3d8436f87130dc60c3c18c85fd0f9a0544996402f85be365a00ec01d04e635dc00e827308ae35ec00e93e70d5e4f7450f80a0803b1b84216806f026a0492002c6cb0d921b84371829d000a012c133929704d2094c6ca84450289001614e802f00a201240028f47003a07cc7e18d0a83e700147a3801d213245040f984691f8634ca0f9cfc31a59027623884671b0d001602480fb27ce027413986af27ba028400284bb0cba07cc7be83fc813b027498c8145828a04d607684fd1a3503b6227845d1a3102766998d2f08ba342a024c2711a5601247e14051813a0144070c2711af5014604e802f05360a740288d1d1b1611746cb82731af50276017829b053a44dc0289401053a00bc14d91370dbe09cc12e80e1013709fc30f405181da4ea404d809d003a01442228441019e04d47ee8619063d0a6e3708d31053610b4696429b88c2118c69982751a1500be153829d0dc20cfc14d802f085a0c341a182d91a310d0e23484611a390c36370829d054e0a6c216827108ca35d2170c6e11b1611846d0402f8c02) (ReplayFast.packedGroup 6 0x59602b8b61194205246098cb9175a0c8c04d8a9d000a192414a815d19f21bc466881630c9e190423990f50b521d720b1c4ed1046299c42781750fda19f4348415d80ae2d849768fbf0275055e1e683a08137026c0ab813b02a607dc0c2870b070d054e0ff8cfc82a3323400f414f8c020d1a0a4c057269d05167ce87310e5e000c2b0864f14e904ee5648057174d037e32580de824b067c14541199dd63b9c29a8e88822701ac2bc814e80ef004c43c4055875600d201fc03f0b4d00d601a813b0c96015c57c83af13a202943bf814517c900d60898be700ee2fac2d68bed178201545f2812517e201ac002811908ea00d2092cbe70b5a2fb453e8bc080ab01dc09d8055024a0516294817e80ab2f045f684d10b162f9c5f585ad00aa00147ff847517e24b1c0a282150256186c26d8f1e828b04645f3407797ce2fb409d8bc100aa23ac4f18be509a20a5401b812107b22fc45bc80771e821bcc36c8df50c9e04647b9413b94da0eb4128405580ae2be471f8bc117de051409b813b107a200c5f3908d0a5e2f9402a8bea828b3b3c5f7413b97de07440174135902e200c2d68a1923c104962789007006e429c964887082331804309860717de4fb4095411580d60012089c9d100ae0ebc57c4001800204ea088c0010635043e00090d481f300048d940ed800227da074c0011a890386000838481bf000491040b980022b0205ac00116dd02be00084048157000485640a9800241d2052c001231102860008e56813b0004854409b87862d82047c1d110861d0459c8da514f21d8a046cacd15aa2b140bc8ad880ff000438c402f80ae00ba03dc3a7163900be03d864d005e000414982a5032e46cc03ec52d148501565428c630552464c80989350dae1eb402a86430532046203dc64d005e000414982a5032e46cc7d3406f8cca1cb202dc0010c5a085a017c64d00ae4d143268057134a00bc8098f24805f193402b852d158d0016037805b005e00142648ded17e613345e1400580de016c03d8bfb0fa6001203dc06f00b62fd403d8bf70912001203dc005014a01f4037805b021e2f8a037c0130009016e02b83a71686015c1d3805b15ce001403783c5168901be1d3805b15ce00147b28b4900de029403e85ab0c0601ec11f83eb0bd101ee1d3805b15ce00147b28b4906fe029403e81c5000a1bfc03d406f874e016c57380051eca2d241bf86ff014a01f40378b450dde180c32a8699105220943ff8f35131a45e411f807b87664942037c3c50009016e02b83a724020e9c02d8057169200bc00280a500fa0ee4379834b07d22c3c03789e3052a064c26880770db243d400f864f08e64b7c272884f05ea1f048278089093101de14a8649073a26ac2f182f313a901be02b83a7161e016c5a48005014a01f454680d080bf194c068405b800a00bc05593eb0c9642ac052807d074e015c11e8ed9061e2c8458784c90c9e10a496f884f0f82205c24e8089235a2aac53b4051800236ca025ca850db6157c0fc897b0f323aa200ac2cb05150016017804b00a2001400a807d011e1dfc9d18015009600bc002807d011e1dfc02b805124fe012c02d860d0dd2015c384883d100623fc1d38b0e80b700bc002801500fa012c047877f00ae016c55783ad16890056028805f002a0a749d1401580be0144979806f00be012c0288015032e1c6c017824b168501be556805f8002012c0288015032e001401782930aba216200ac32d0096074441d8f35107a205c00a8f9b00a2037c03d80150096074441e8803009a0014028802f00b6017c9ef8bc3074e015c587405f80a205fc1d380571641005600a8051156200040178015009600143239189040a01440548a6e802b017c02b801480bf02e4025401d8766218200ac005055e00ba002c01500960144002819703a220f4401805701a22d0c8468b0e802b012c0288005032e074441e8803074e2fd45fc908d1785001602b800516920144978400580a2012c00a807b00fe017c1d6806f14de01dc00e82b1000a193c9e28bf6803b0144477871b00960ecc00e4077805e014402f83ad00de29bc47783d880df0e9c02fc06f009601fc801883b1e6a01ec02b805115f6023403b8ae72226228c327805e80ef023402b88ab00ed0236028827a80ff015c028807d00fe2bec9008121005d01fe017807d00a20eb41d3812114dd01ee02b8051057901be025805700a2183c15e4015805e088c037855f0096014403d83a711de2fd435f8ff9075a046c5fb8a6f0b66077c00f8649046e0a5400a840d015d01ee11180571686012c587842522ca1bac598406f80ae012c0d7807d0dce01bc1d38b431642321c587407787b200ba037c04b035e01f4373805117ea05fc8b284291785017e9e28b4480a3012c356804b0206012c0178b7d15121932025c04b1982014403b8c41198e133c308842504460234017805f00fa18ec4e78cc480bf3efc0464051800200bc046822319820c3c32582c90112310421280510c32000c07c8db319790146000830f0c960b240498db325fd012e03b8c4119821094046804b198e1844267820b1b6236bc17a80891556331432982a300f9012e03b8a65005d01263278655029100be02b802f075e0eac57d82a500262d2a017c7cf136201fc1528a17142200bc57a8a12805f029403e8213274205c450a401d832e)) (q (ReplayFast.packedGroup 6 0x99e0008c3284bf0004995425d8002135a12dc001272d0966000921c848300041204257800219ba12ac001105d094e00082cc84a30004330424d80024cf2124c00112e5091e00092a4848b0004996423f8002223211ec001122908ee00088c4846f00044b1423580022622112c0010a61087e0008c5e842f0004658421380022e82105c001193108160008b3c83ff000460441f780022f7a0f9c001184507a60008c2e83bf00045c441d180022a1a0e2c001163506e60008c3a835f00045e641a3800231420cfc001188d06660008910832f00044f64187800228820c1c001147105ee0008b0682f30004579417180022cb20b3c001170505960008abe82bb000453d41438002338209ac001184904be0008d08820b00046294103800232d207fc00119c9034e0008bbc81a3000464240ab80022dd2048c0011771023e0008aa6811b0004505405d9fb2292c02e407d8002015c06892bf00ae034400083ad074e2b5c5c88c1e80f72e1c8e8405f80022edc5dc8653177901360008b7500be075a000c0010549011e0c18004807b0bdc17d402f89e20012000c03d005e000402b934513b214948098306805f1ab400080570d8e00bc7178dc4807b01ec023803d035e015c00083af074e01344d28a9d0a562a42026c047035e0134324808d057e01f2046c04d007a0e9c023800111ea01f60178071933e0f62026c03d074e06bc02b800106ca013460a8c0f032e0cb4373900306fa20f441d88171e6a3e6c606932707662f9c42588f70ac201c43c08c10809b011c185838f009901ee023803d00020ebc1d3817f06160e3c4f9804d83ee0fe41e3802e808f00bc10f804700ae00047179344808f00bc10f8057000237149a2403d80ae275a01cc0e301fd007618889cb1efa061c1d04015803e0a540554001854a00bc0e8883d1006013401e878300fa2e4401c80010db60074111911700fa09e400a80d0807300bc0e8883d1006423401e401580021b6c00e8223222e01f413c802f03a213c40028015074e0a1401a89bf0072308200ac03d005e074400e800109e2001403e8279107a205c41d86db09ce00542d685ab01a20e9c01a808f00720f746104015a34203441d38339006a1bac39e400180fa0a940178b9100fa011c03d82a5002a074441e8803003a01f402382a500ae00f40008095049a320484688ff01a2023417a82c107360e9c047c739182d02360e888430e8201341d392491839000600e82a5011a428409781d1107a200c02b803d211a23fc00080d0811b01340e8883d1006107c02b91e101a2219c5078001874e000460b407b80fa011c66e864927e22982023c02f007a088c02688bf03a100f601e808f0c9900f600e803d0c1e011c0cb81d1065a20f441f8803102e02342d691ab0206088c1529117152601ec5e7408d803a011c61b86eb1792065c0e8883d10060cb401e89eb011a088c88b8090811b007403e9165083e050c1d38224808f007403e8649008e2f041d590ab13c9011e023807d0c923ac400e404780fa192400e8293180a0cb46269105076646948558175000a27242928a22807b0a94023801d00fa02345e58c390c9a0adc01e408d803a1dfc03e404780ae0fa400e80d300fa1dfc152403d8a4a311200ec02f035e01f402681d1107a200c01e801d008e1924061808d1366088c00a82a4811b011c00e808d00fa19240e8883d0fda0cb46268295220a0ecc0ba85a30c9e190423990cf000a00dc152408d808e00f40d7807d0c92030c047801d03a220f43f6808d065a44140ba83ab13de00dc0a893770009011e01e81d1035e00740478047107e015c196809101a6040c03d808c82071b9c12340d3a2a60e9c5e54091908e2f22023c1d1107a200c026817b0d76011a047c88f00f902360d78992808f074441e804d0852249c02b8090803b011c01e8c2d035e30c40bc8c290dce074441f807d065a091c6158c4d003a4f12023c03d035e0744152832d008e320c046800500723172046cd8900ae2caa023c2a5011e011c0028d8900ae05fc4238d8902fe015c0d781d1107a205c0698ab6808f0a94047832d035e074441e88170fda200c026807d053a0234081893118fe16b48f084752342011c2108285050e0e8c2778f0482070cb40e888430e8220f402681350072316a046c2a5011a023e196807d27e2074441e87ed100601348828015006e05d40a88223000a11cc44485c0807b1c1c296808f0a5e00f2047c07d00a20a92046c1d1107a01347d88427100646ac5698fb080fb01f4326866d00fa1934581808d00fa19340e8883d011e05740d18add102e3f5408293b2811f057403e808d02062b52046c15d00fa19340d18165011e2c0c046408f80fa068c0ae864d009a0744421874102ca023c0b3869716063f5a047c07d0346057432681d1107a200c02683e90b9241dc047808c82d71534002416780fa19341bb902702ba01f432684d316062aea0b2c10300f9057603e864d03460eb40ae816500ae32e406886530ca22c0c5b54165875a0a3a0aec3ad0e0e092403e80570c9a07444218741258a07a4073883d075a205c40183e9197203447b5822482a7393c002407d80ae01f412280571f4e21e20a4cbb9176e3ffc5c4413ba6e20b1204dc13b00ae026c0b2805716c205740a482d5075e28ac3bf83868293052460981530785) (ReplayFast.packedGroup 6 0x62417c405980de016203cc1a3020a159c4118a5504d6193c9e2807c80df0ebc0cb405980ae0712015c01921f100a683781d4802f005c30e802b07d200a400b860100b2015c6fb80a700de037c00c812d01360014398807d0ac2097c114827280df00ac1f4805b80ae0912015c0570ef600ac0bd805b075a057202dc77b005600a402c8df703ee029c0d780df003204b4002807d09d60512015c02900b2025c10140298052015c43c8029002e016405983cd1eee0a240dd92230d4a1aac03f872f0e66150c36a81db00560c12014c01700ae18740f740178052005c32593148053016400b81e700521bec02b82428053005c0f3805700b2016c0148cba80b7005c0f3805913461c5c0dd80b88053005c35c867303ce0f347bb90ff063a49d403c4017802e01649a3401780b202f400b8059005201bc042805b0c96028404792ff0d6603bc327919b16a60a141118dab000601f404d86070605023e00b8f3b217a33d400c8732810b381445680fb1f3d01be1e681bb24460f5c184405b80b2268a014c05900ae020c042909502ae32ec02b8b24802f3e741e6866b002e00a432590428053005c02c805705fa32ea00bc11f23da005c014857b1f4100a600b811f1f4247b4014864726f61aac32587171f3a005c79f85610e02016402b84c310da0c64083800500fa09e404d842508ea01bc2948839099a087c102808f00b6089c757406f8326059413d8227112100a645a80178cd6016400b8029010e02dc062909509ba01bc00280bb0d62185c11b807d047a026c21884cd1e2102ee84a80591f3a015c32583cd197501be0628059016e1374014866b08821864358886d0e2e0daa02cc38b00ae01640e2806f075a0742037c38b00ae025c028818e80b3016403780a70716026c035800500fa16b423a825501761cb42b085370fde1fc43eb87db04ae0ef4235939a81770e2c035800500fa11d404d864f0cd63d6c05d800280df01ac002838b013601bc327866b0cca000c03e84751eb602ee40c87d711fd01be1c580571d62192c12290d91d62191c1c5870100061b54035800500fa026c2d688ff100220348d0828514b50166332864700d616dc053806f0e1e04a40894019803202ec02b80971bee063a00cc0190c96016488340b184ae046202cc057003202ec04b805907c20f7c119818f164a0aaa02cc057003202ec1d980b1012e078c3c68003013616ac11180970dde031c1d381af00b210a42e2818f100200dc79a82470e45031e2d58259032617140c78801006e3cd447380048163025c1118057003203641d9807d0136063c0588003018e05d40c280c90009031e03e80c7000a078c52c847504e60902063c5ad018e156423981b514b202240828269264102c604b8057031e00640588185018e216c1d1930d03c20cb430c8a708163025c02b822300fa026c00280b102ea032612f827909d6277a058c01901620e8a05ac335173502c6002807d013616b405d822300320ecc3258321065a0c3c162808901620014129824900361ec2058c5ad020a09a40cd4019861e025c02b818f0162001402b839b01b2156400c81b481630a5402b809b0176025c03e839b0a6603240c78df704ae10b406b80b5099202c430086070006093c1be82eb010a046481b92ac816b036414a80bb012e02d402b853307660a1403e809b031e37dc06b842d04ae03241cd829d06fa3b9c77481191da63a6474484750ac206f40cc81a507ed035e04b80bb050a0a5405a871b00ae063c17583e7268e192c6fb8200816b015c072839b01b2025c075818f00330a541cb829107360bac04280bb012e3c5c06b85590032024c04a8df71336030405a842d03c23d6425f84c3083903ae04b91bf031d039602b8097031e001414a807d013616b417582850176036432580eb07c21dfc0728257017e024c118813b0446046c8b08801101220343f391a1271207a2075cdf7049903961f080ea81770c3c05d80e50c9602945d180ed01b2095c09882c505863c6409c832d066a042c136815502d104e61d1901d259a09b40b44131861e02ec07286010c960294098809b050a0a541cb807d1ef2438c56540e58c960294098928d13b61ae205dc30f0c9603b4002809b17460294050809707c20f6c05d8285052a01f410084c904ae039430081390c9e4ecc40e88150fba214c9cd81af03be4b7c08240e580fa4784400880d21a603941d58240840301f404d86b90d6a180432782571595036618780d900ae07be04b818e83c702ac0d0c3a70269036606c8df725cd03ae9fa864b07be1dfc1198e3c81b3192c06c80a0812f2a7404b40b1a3c220243ee939b03d214a40cf4097a5ce2e8c058877f071e33f44d781e3000607bc58084c901d60a541d986b7000a025c04d807d079a09fc0d08a3d020907be1c789af00062d6c67e81ef040202c41d986b7000a1dfc04b809b235e0c4c325864f03aa3e2403e93bb04fe03ac42988e7050a04142128aca81630e3c05842838b5a0a148d0427f9bee064c1d7818684fb37dc1f4818e84f7082c862819e84f3071413bc3a7035d09ce1d381c484e301f4212883906c600120a4d0a70009000600081488137000404d414580020512024c0010091090e00082428037000400d41ad800206b207bc00101ed039600080e480070004001426b800231f2134c0011815))) (q (q (ReplayFast.packedGroup 6 0x192414a910501860e8402486d9064e0cac00580ed02c602ea000c02102ea00540008143033e003c03e8649052a0124533820a801f08fc0454001802a05d4010809b0056015c005800f00fa16b403e80010646007c7ff865314ce06e200fc1a308ea012c10b400f80ae002c01580210aca05f40ba8649052a007c5c6918508e6193c86d87f3074e215438f800f0de6000c0b39163004d007e00a8057001600ac010817d074e007c0d78045196e067200fc083003e0caa015c057013600ac01d87f1102a026400583a7106902668878cb901c90116133810f1ffe01f201dc02b02ea020c01090db007611cc0a8807c805700842b2801502ea06e403c90011f1900560ba8021012e00540d7802b03be0e9c44a800a80570ee44e481b8802b025c00c8021013600540ff802b00fa16b401d87ef0fe220548d0828521ee0e74005877f065a097c16981668057159400c821b171a4614626800308e6193c00792d521b50056010804500fa00ac1d38014808b026c00c85ad00761fc440a83a723424dfc005403b88ea436c53f820a8043026c01d81050042006410d807d0b5a011404c800b21ee0a148d080b91f92040a04cc09703410116010806f027100860228061013201fc09a80b70192028c00284bf004241441d082bb0369032611a86db00d6019c06081470249026602280b7007603fc11a8103002200bc28e80d08023018404c81fb0022028c002930d25824d0c07e84bf0b6a06d47be896d07421b547a282b50bfe09841fc4045816e041404d804500fa16b423a8129026a4b0c069805700160c8c05c8103003631ea022c0b700760a5488283a1064e01140f140b7807608d40be80b7052a16cc0138b2901260bfc82740b780de05d4082812f01fe026c03e80b704e2040a05bc10501a209a405b403b820a04b4030806f0006026c09c812f021200ec03e8251024601b423980c904d104e604b8019026a04c69178124825b04b403e803b012e00ac0f1403b8136041432480030b5603fc11a812f0212175c01d8827100616fc855826880770a5405a86490d2e22ec32782f500763c8a096c10508ea048c04b81350253015c092c3a70015048e310809b000616ac097810904a2175c95b411f817a0e9c3298134822724e413b410b87460e840f0912c821304bc26880fe820f11d413b40fba7d200d207bc65104cd02960378061014903be0848e3081db0e9c0ff40eb953a015c7f98dc081cb0a0c03e40df8346194c08240d99c5a3b5c1568ea6817b075c05e826681af050c793821680b301640b540c9805e028a063cfcf0bc6138a062c02f00b2142205ecb91075e060a05dc3a7006902e611f80ff0ac6040a05bc4eb054102ce2998588815b14cc27d40ab8a66121a002c54f000902962a880048147154c00240a188f2001204fc5710009023e2ba8004810b15f400240718af60012037c185000901ae27b800480cf13e400240618ab2001202cc557000901362aa800480971bc43ae4045a0fe088201bc0171cf500c69b3804a805302041654027a0fe028a011c061038d007e0418c8c803b4d7c513400b802a01f4005801703ae071400e819309a2007c38080230c9e43640138005005208142b18067083e0aa40c740298a5205c2013c205003a064c013851d02e1009e005801f0e02008c32790d9002a0d8c0c740238016005c0eb81c5002a01f40c8809a803f002c00b81d7038a00740c984d1002a01f404d85ad00060114328806d042a4adc12c800508e6467c7df818e803b026c0e2801500fa002c00b81d700d6001423a801d000601143288425226500760e2801500fa002c04d85ad002e075c00e864f07750076005801500fa005c0eb809b038a01ac002847523d6158407b87f10fb62c5a005c01d03ae0054005401d838a1a3c04d8015009a0072005c097031e025c0bd80170156192c00c80a5032609f40b8801f1cc6001400583a1073a05d4196925302f1002e00c801f1cc6001400b809702f6192c052827d02e2064c03e809b0b5a02ac142800b02f21bcc1dc82d1197e0c84933400b8032007c7318005002e025c0bd864b014a09f40b8819300fa026c2d680ab243205d400581c4803f006432580a500fa026c2d68017015611cc62180230836104c2b08db90b2a0e7c90c80030daa05e454186f31021005611d8295002a075c04b8019031e2e348c283a1098247dc0be83150052024c8cd40158c920a54347823b004e063c01880ab009232e40bc86f3002a00141858d9d044601649e285b30cf219dc00f8473006e213c38f87210aca0ecc103819280b30c2c6ce822301361a3c0018adf013d009e5c8823b00b20ae4013405982f6016409080aa80b3213c32482950476012496f807102f1009e00a800510061fb402c80270155016604d8e15024a4ef40014037900600dc0558e1500063f4404d40378fda0054002802794fe081200ec611099e02ac8de88251e6a209c3e084250c7601f46d88223003a009c0bd830b12fa02b2013c3b325be31340bc401d8c22133c1dd86bb06f5005600a828b0c92337401b8d9d00ae0a540138b29003a063a013c0590112026c2d981230005005600a80370109005602b823900de009c00f801508fe2b6a037c2950db216e49af806e810b0214111809b00b243d43278db0810b192434780c3052a1b642dc806f8746) (ReplayFast.packedGroup 6 0x400183cd0036026c00785ad00ae002c00c806e800b005c00d80050002000c1f083cd001e015c005809b002a42cc037801e802b015c00a8070803f00049b983df1e9a157c39483e1001e188402b800b013642cc01091d11eda00bc07880a325924c349a1868101d218041cb82c1044646ac8d8820e802f000400183cd003600141f083df001e015c0058017003e01bc0308071004206d412d81ea804302047d1401b8002000c002872907c20f7c1e6855d0aee006c809919323a2024ca0481b503020e6c1cc80af0aee4744049855d0e521cac00b85a701c2044481b82c106da014c30f8de31b19006e2bb805704b63d7a002c005003607e406e401b80020014053855d232613d2002c00100060f3400780570016005c00d801f00de018400280a5008e01ac04380c106ea017200fc09b04f211d41d381f303fe05fc275842910361f643eb87e5228a0cec281401b8002000c1e6809b001e015c00580150291006605d827708ea0e9c276816714d207fa00ac01b074e09742b18034800700047df800f0002015c0058019002a000c037839f0daa1cba001c01700ae007c39a870101ee000a00fc09b0ac2006e2d683a702ce06bc01a832308ea1be463d40158136003c2d68015050a189c40c86210002015c00583a702ce06bc01a93e9043a0454274825d04e205fa00cc09b001e16b402b800b0c9e006c00c806e8037026c00780150c9e0a3493a86210002015c005839f0daa1cc401b801b00c2021403f867f057607d48ce401b8b5a00661d3816701f606ba00ac09b001e16b4000805700160e841ce817500de1b5439880118e5e15843278112801f0004090807c8003015c005801100020ecc007806f02ea2e441d389c9026900465c880ba8003003c0378b91000213b40948034800300045c8800f00de05d4028809b002a0e74190832d0036004407c807c802316b440287ef10a23cf400840158002003c037817500a2026c142829500fa16b4010881d102a1fcc4298f3d0372041449781a28023041406f81af25be077a007c0011722014404d800f00220e8490c839f050a0a54190807d0b5a008440c881510a6006c40284ed0206085c01a9369042500460008011003e15745c889b500a207841d9800f26b6005436986d70db60e8c45b828505223cac0598019049e131a00fc1e117224d6c2ae809506ea0e947ec8a4b003e07f42cd88b70502130c3ce4011802200565428014803f0cb41cb8cb70581005600081f9003e0ecc0008b910aba0e940da81b30236095c01288b7066a0052012c0890002003c028809b065a00a41d1807d050a16b40108819103a1f943ee938910de07a2010c6272342037a00fc3b300022e449ad855d03da0f6c7d283a5003e049c060401f805a046c000855d074a1c2c00ac01b001e2e449ad809b04920054882824b1e460c84005864f03421c8442787af0fc620cc19e85bd2712097a00ac00f0492006c0008b9100a2026c03e85ad002a0c8419388330016213c05e83a711ee04d200ac09b00fa16b40078249003600040288b9107460a1402b800b002a189c93d8819020608740694015823e01f2008c3b3001e00040288b9126b6157436986d70db60e8c88282850522005434481ed1f4a0e9479c8141002203040578019013a17fc07982610161005636d910507460a1436b86d30766003c0008051172222dc0088015081e02742798019003e193c988401f813601f412b828502322b2c1ac814e803301f404d800304a2036c0d6927b100209a45314015801e1b6c0008b9126b60e8c148855d002a0aec03f40158aba06dc0a0810d0159004620c80aa801f00042ae919100022e449ad855d012a024c008809f001e023c03d400f800215745c8935b012a0044049800e8023011c002806b0181003e0008b9126b6003c005855d136a027c6da80150341003e2ae8327245e045c01283a301820a3403580a3000a02840f08f5f24ee3d9a000c09b001e01f4000806100de0084008809700320e8490c839f050a1b6c36a86d901460014239930d0ac216548698131000620540b38a8310a61bcc89040118136003c03e85ad000201840378021003e4b0c54a80110766009c05280a30ac24e3427386db00d6019c3d883a301820a140a3927b00160c8c02f4027802200040378061003e07ec0438f7d097e054c9734011803e003c03e800100c201bc0109275073e1b6c0518005002211cc2b085950005007e000806100de01fc00f83a1073e0aec36d81b50146001425f9050803f003c000806100de00841d9801505220aec1cb81b5036e33cc0e98027014a028c2c3806b00ce007a013c07d08e62964001870501d24d0c2418047003f04cc10c4015876601f4030806f07461b6c36a86d9065a028c0028473261a042c49d8a5905de17fc001400f8002018408740018002003c00a82950d2244141d080870db20c9c00c832b04cd00560008021013601f400a8097003248bc005877f020e48bc00583a1050a48642d6813121a6059c16b817e802b026c03e800f000200840a181a308ea0054048832d07460a14869881d0fe6035a00ac1a308ea026c2d6801f0d8a0c848e6839f0fe60ecc42a8f92801f0084000800f00fa00540cf8ba50415005603e809b0b5a3ffc0dc8fff0d1e13b43788079109e205c419887f2185003e010868f0002)) (q (ReplayFast.packedGroup 6 0x3bac9ab858d005d00060008015001a113422f8009096e000a000c1f9001e00840ad80010025005600a81f900b60034035800f00a605bc1378263000e007c7328ea31db60d34106815f0a3e00ea00fc00f0859005602b800f002a058401386d50da60034066802100d207e4000879d1eaa167425a816b01de00b200ad04503f23642007c055000a003400a802302de007c013800f1ff5007e09b8060801f003400a816f019a009c36a8a0f026e00b40078e31003d00b602d800d019a00e2011c00502c214243698026802b001425e400d80d2412c006400380a6004c01386d303e207e42c580691eaa399c77a85150396000c137807302c2098c75290b71c8e001c106804302024f44011877708061fa421982250a023b92001cef500d2015c0b78dcb08ce3b9450788771b223bc400185351c623a2a009c1f102b60174507892a801b0084004807d02c2117c229800d004e111c3698ee5216e10b2006c05308a6008403e8263000e09d40b0815b00b6003438b80270da6111c82885091cce391c76a8ef500ee040407382cf094a0652006c05308a6008403e8263000e05840ad806900b6003480d85f3002600547658e671f52391a009c021088d0036029845308be008403e8263000e09bc13a816102b601cc0788013005a00ac7d584491c8a3b6c7328ea308060032016c01505b600547338ef91c8e3b541a681c9094e00b2009cf75002602d416189a703c901f622f846d08a637242c18dca80f713842f684e3096a05aa016c0e7036100562298edc8003000402b8445005a1eac0b9400f819a455c00a800e80f3114c74d40778a3e099203ac00b2455013e02884270846013a009c01316b901c600980c680df004c09f4001968e0002035c0130bc501a6333800080cf004c4f0406580262caa030c0130411017e3b9800080bb1dd4000405b9eae000202cc0131f9d01568f2800080a71c440004035802600d2028c01302fd013e0098bc68097004c4ee404980262c12023c01316fd01160098c1a807b328c2b28c90804b00944fc403b804a271201cc013116d00de00985e31231006e00985230326301c600802f16f6300c30885af0de6195419185ab0a22203a004c001140e002400d80371b99006e000801300123d5c01c800700763a9c00d834b088e111406685e3005a05541e8403b80123e04774826f08ca3bfa01cc00104c6489c0c6401b800200240158f570fa600e401e8f0105ba34fc22380cd1f023ba42328eff04ea006c76b803b045638b201ec4c50d1500ee0408075092a0d541638645057644da01cc0cf088d006e01e842706610026779845b08b211346e68eff1dd209d476b803b04c609bc3d680071d4e3bec004801b065e011c76f82f305d63c0476683410ba2208200dcef308b6373422c8eff04c609bc753844d1dd21eb477d800901961024003820d141e09d476b834b00363a740aa80e3000e39a41e881bf05e606ac780401b800e0834032815b02c239a41e88e4902020bcc021818b1e021e4403440098002004c22d8dcd1eae01241a5800902b6006c1e840098002004c024834b0952116477f845b1b9a113413a8ed7000e0b3c7ab8e9d01c6002473483d10a2e294c1f381d91d1d002600980e309520834167806502b21a147248edf0086069c02281c1001200e41b9878b21da01a4036811d04590126009800108b23bfc22d8dcd089a3ba413a8ed7000e0b3c0278f57065e1e543c985db008e3b7c0248e9d007e038c0a683491cd2070c0ac86851dfa1bfc1968dcf018a02a2024c15b02c239a472485170295011e20482cf008a038c74e815b02c239a40068e48808b3ebc3c984a9069206a40e08e6902b63a7201dc00108b23bfc22d8dcd1eae187477f82751a7638b476b806504de3a9c06c8263000e0b3c10682e5045634fc034843b1e021a0c310803b05da0bcc7668edf04220edc3cd403b80260d2c00382cf0d1618c42f18efd1dbe0f440e6815b109a0fbc74e403788ce3e04774401f819a02fc06784b9003d00be02b801305d100ae0028f811c4d00a6000838b00264aa4000802b0ab600a48f287d3248e0e54300870d0da6141c20f802f09921e5c2b0803700762c4c6258b188077004c267916e806f2c542678b66805f004c014802f14e6004c01b8aff16be0ee43544037802617bc8b7402f95d62bc42f78aec8057004c0c9852300a900a62448000804f1c34000402580260eac0bf4021940e000200fcf9f0005004e0098000803b0e9c5b3401b83a60f9a00cc007245214545b8401180024a8c26d40058002491c00083950002004438686d3000a14148f2855f0e2e283c0b98f1919d90046000813d0021005e22680408023157c03b40058002242c283921300220e54000870d0e22281c37f80051e3209bc13a8b5280230004005866709b5002e1ca8000800b0004009882b0f39000e01780588003015c002800100ae002a000c3af002200040018a9d0021000e00180d48023015c0088dc0800300040c38523011900560e78e30800b37040018005075a005c00080151b8a0d9a00bc01500ae4c1a00ac057000203ac1224011875a0012007c09f0b3d0016000805b1fe600140008a4e800b00040f2800319720d9a001c05b00030004001929500de05d4381832d003a0f7404d800f0b5a015c0058011262d000e00b80050e16) (q (ReplayFast.packedGroup 4 0x1b4c131807b002a001c28b851317563972003c12b000e1744914806d0079005602d80690006002407a80010b42009c369807b09c612d4270874702aa44ec82281188027000c004800100d2287c03a400f800600240008069143e014c13a922a801b01a4009805700ca003400780570a5208ba009c003001201a400784e100b601c40068021000a00ac3a38013173e148c5d4401380b6000c004806909c217b400983b9005e148c6594013800201a474b84111dc2163c64b400f801a00840348057003a01a402b801300d2000c00480211c32003c00a80270daa003402d801b18ba327c213842d1dc9006e28f8025190625ec1dc8edd03c200da00acb9f0a3e2e4a009c43d00cd003e01386d300d2015c0078a85005226ea007c3a7001b01a402d80570092003401a851f00a200c41d7804a801b01a400184db0011000e02a84c900020084034805b00ae000c01f8f8100f211ac229846d0b263bdc6e5827504c63b540038063001a01040378ef50386003c035901b1df1003e01981a4801b006c01a400380aa1324000802100b6117c2298ee5088e41cc03585a50005000602a800100d2136c004800f00020034034805702ee0e9c027400d8002016c006806b001e01a403b801f000600247aa84bb26ae00bc2948c608007114c77284c50986) (ReplayFast.packedGroup 3 0x5805500d2000c00484db000600240348a1f000a00d4000805f0a3e0142000c00f00a6001c1318003001203d4002803500020084034805b008a011c00684df00d612e40ee400f80a6001c1318003001203d400280350042386403484df097612e400c400d8ac215ac02685a0800f0004915400580d2016c00280590006002403584de800b000c004801301ea01a40028383000d0016009807300060024000806900ae1c5c00280270daa0e7c008913b240e05b2003c0030012004c07a80690002168427184bb004238640078041002e003402d802700a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31928 : (runProg 6 (evenMask 217) (s31928,get4 s31928 0) p31928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h93 h100 h102 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31928 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z801 76),(R Z5022 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5632 u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2666,Z6894,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4203,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1021 84),(R Z5261 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1919 u102 102),Z5786,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2869,Z7337,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z389 1),Z4467,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,Z5347,Z1210,Z1210⟩,⟨(R u44 Z2151 44),Z5867,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z3055 121),(R Z7762 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4719,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u76 Z1430 76),Z5439,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2449 u107 107),Z6594,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z5040,Z859,Z859⟩,⟨Z1718,Z5649,Z1718,Z1718⟩,⟨Z2719,(R Z6961 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z304 7),Z4275,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1078 30),(R Z5280 u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1981 7),(R (R Z5805 u107 107) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2908,(R Z7491 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R Z461 u12 12),Z4563,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,Z5374,Z1235,Z1235⟩,⟨(R u44 Z2245 44),Z6022,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7847,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z680,Z4934,Z680,Z680⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5479 u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6733,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z5197 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5730 u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2769 u125 125),(R Z7097 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4303,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),Z5297,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5826 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z7594 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,(R Z4615 u107 107),Z484,Z484⟩,⟨(R Z1336 u94 94),Z5390,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2323,Z6226,Z2323,Z2323⟩,Z3335⟩,⟨⟨(R u7 Z713 7),Z4953,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u29 29),(R (R Z5599 u102 102) u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6813,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4060,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1005 84),Z5218,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u36 Z1830 36),(R Z5760 u107 107),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2850,(R Z7238 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z341 7),(R Z4427 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5314,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u102 102),Z5850,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7738 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4667,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1384,(R Z5406 u114 114),Z1384,Z1384⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,Z3388⟩,⟨⟨(R u71 Z751 71),Z4990,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1595 93),Z5616,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2646,Z6864,Z2646,Z2646⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,(R Z5026 u107 107),Z808,Z808⟩,⟨(R u1 Z1672 1),Z5636,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,Z6899,Z2671,Z2671⟩⟩,⟨⟨Z247,Z4223,Z247,Z247⟩,⟨Z1046,(R Z5267 u102 102),Z1046,Z1046⟩,⟨Z1923,(R Z5792 u107 107),Z1923,Z1923⟩,⟨Z2875,(R Z7354 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4531 u102 102) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1217,Z5351,Z1217,Z1217⟩,⟨(R Z2185 u108 108),Z5872,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7790,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4732,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5462 u102 102),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2453 u107 107),Z6626,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,(R Z5044 u114 114),Z884,Z884⟩,⟨Z1729,(R Z5712 u102 102),Z1729,Z1729⟩,⟨(R (R Z2743 u54 54) u61 61),Z6986,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4283,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u30 Z1084 30),(R Z5284 u107 107),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1990 7),(R Z5809 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2916,(R Z7529 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z469 76),Z4575,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1270 121),Z5378,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6058,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3256⟩,⟨⟨Z687,Z4939,Z687,Z687⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5491,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2507,Z6743,Z2507,Z2507⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),Z5201,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1817 u107 107),(R (R Z5738 u102 102) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2807 126),(R Z7132 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4319,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),(R Z5301 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,Z5836,Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z7626,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4627 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1340 u94 94),Z5394,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2336,Z6354,Z2336,Z2336⟩,Z3355⟩,⟨⟨(R u7 Z722 7),(R Z4960 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1581 93),(R Z5604 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2613,(R Z6840 u28 28),Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4093,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1009 84),(R Z5236 u102 102),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u36 Z1834 36),Z5770,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2855,(R Z7252 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z361 71),(R Z4435 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5320,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R Z5854 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R Z7743 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4679 u114 114),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1390,Z5410,Z1390,Z1390⟩,⟨Z2412,Z6466,Z2412,Z2412⟩,Z3415⟩,⟨⟨(R Z783 u12 12),(R Z5007 u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1606,(R Z5620 u107 107),Z1606,Z1606⟩,⟨Z2652,Z6876,Z2652,Z2652⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5030 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5640 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u36 Z2678 36),Z6924,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z270,Z4235,Z270,Z270⟩,⟨(R u93 Z1054 93),(R Z5271 u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1937,(R (R Z5796 u107 107) u114 114),Z1937,Z1937⟩,⟨Z2884,Z7365,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z427 65),(R Z4545 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,(R Z5366 u102 102),Z1222,Z1222⟩,⟨(R u44 Z2190 44),Z5974,(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨(R (R Z3123 u108 108) u128 128),Z7803,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨Z654,(R Z4926 u102 102),Z654,Z654⟩,⟨(R u84 Z1438 84),Z5469,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2463,Z6650,Z2463,Z2463⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),Z5048,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5716 u102 102),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2748,(R Z6999 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z315 7),Z4288,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1099 u54 54),Z5288,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1996 7),(R Z5814 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2925 u128 128),Z7558,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z476,Z4585,Z476,Z476⟩,⟨(R u121 Z1277 121),(R Z5382 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6082,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z699 u94 94),Z4944,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5500,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2518 57),Z6771,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,Z5205,Z969,Z969⟩,⟨(R u36 Z1822 36),(R Z5750 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2826,Z7146,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z333 71),Z4343,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),Z5305,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,(R Z5841 u114 114),Z2044,Z2044⟩,⟨(R u121 Z2955 121),(R Z7688 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4643,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1363 u28 28),Z5398,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),Z6374,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3375⟩,⟨⟨(R u71 Z736 71),(R Z4982 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R Z5608 u107 107),Z1585,Z1585⟩,⟨Z2632,(R Z6846 u28 28),Z2632,Z2632⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4103,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1013 84),Z5240,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5774 u114 114),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2859,Z7262,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z365 71),Z4443,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z5324,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z5858 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),(R Z7748 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4691 u114 114),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u84 Z1422 84),Z5414,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2429,Z6514,Z2429,Z2429⟩,Z3425⟩,⟨⟨(R u76 Z791 76),Z5014,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u30 Z1620 30),(R Z5624 u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2658,Z6886,Z2658,Z2658⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z5036 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5645,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2699 84),(R Z6936 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z295 u102 102),Z4251,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1067 93),Z5276,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5800 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7445 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4554 u107 107),Z436,Z436⟩,⟨(R u84 Z1226 84),(R Z5370 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2202,Z5998,Z2202,Z2202⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7824,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z663,Z4930,Z663,Z663⟩,⟨(R u93 Z1485 93),(R Z5474 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2484,Z6710,Z2484,Z2484⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),Z5054,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,(R (R Z5722 u102 102) u107 107),Z1765,Z1765⟩,⟨Z2758,Z7024,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z319 71),Z4296,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R Z5292 u114 114),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5819,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2930 u128 128),(R Z7589 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4603 u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u30 Z1293 30),(R Z5386 u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6126,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3321⟩,⟨⟨(R Z704 u94 94),Z4948,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1560,Z5506,Z1560,Z1560⟩,⟨(R u121 Z2550 121),Z6799,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1001 84),Z5212,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5756 u107 107),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2834,Z7156,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z337 7),Z4355,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5309,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,Z5845,Z2076,Z2076⟩,⟨(R u121 Z2962 121),Z7716,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4656,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1372,Z5402,Z1372,Z1372⟩,⟨(R u126 Z2384 126),Z6418,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3382⟩,⟨⟨(R u71 Z745 71),Z4986,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1590 93),Z5612,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2640,Z6858,Z2640,Z2640⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4189,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),Z5244,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1908,Z5780,Z1908,Z1908⟩,⟨Z2864,Z7295,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z369 71),Z4455,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R Z5343 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),(R Z5862 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R Z7753 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨(R u76 Z1426 76),(R Z5434 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2437,(R Z6546 u28 28),Z2437,Z2437⟩,Z3441⟩,⟨⟨(R u76 Z797 76),Z5018,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1653 u94 94),Z5628,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2662,Z6890,Z2662,Z2662⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z802 76),(R (R Z5023 u107 107) u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1659,Z5633,Z1659,Z1659⟩,⟨Z2667,Z6895,Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4211 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1022 84),(R Z5263 u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1920 u102 102),Z5787,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2872,Z7338,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4519 u102 102) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,Z5348,Z1212,Z1212⟩,⟨(R (R Z2161 u46 46) u58 58),Z5868,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),(R Z7767 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z632,Z4723,Z632,Z632⟩,⟨(R u84 Z1431 84),Z5441,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2450 u107 107),Z6602,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z5041,Z864,Z864⟩,⟨(R u36 Z1723 36),Z5650,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2735,(R Z6972 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),(R Z4278 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,(R Z5281 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R (R Z5806 u107 107) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2910,(R Z7523 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R Z462 u12 12),Z4564,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),Z5375,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6030,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z682,Z4935,Z682,Z682⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5484,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2504 u128 128),(R Z6738 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z5198,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1814 u100 100),(R (R Z5732 u102 102) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2770 u125 125),Z7120,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4307,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1124 u94 94),(R Z5298 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z5830,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z7595 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z485,(R Z4616 u107 107),Z485,Z485⟩,⟨(R Z1337 u94 94),(R Z5391 u114 114),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2325,Z6294,Z2325,Z2325⟩,Z3351⟩,⟨⟨(R u7 Z714 7),(R Z4955 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1578,(R Z5600 u102 102),Z1578,Z1578⟩,⟨(R Z2584 u58 58),Z6822,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4071,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1006 84),Z5219,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u36 Z1831 36),Z5766,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2852,(R Z7248 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z342 7),Z4431,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z5317,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u100 100),Z5851,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7739 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4668,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1387,(R Z5407 u114 114),Z1387,Z1387⟩,⟨Z2402,Z6450,Z2402,Z2402⟩,Z3390⟩,⟨⟨Z758,(R Z5002 u102 102),Z758,Z758⟩,⟨Z1597,(R Z5617 u107 107),Z1597,Z1597⟩,⟨Z2647,Z6866,Z2647,Z2647⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R Z5027 u107 107),Z811,Z811⟩,⟨(R u65 Z1689 65),Z5637,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u36 Z2672 36),Z6900,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z267,Z4227,Z267,Z267⟩,⟨(R Z1049 u29 29),(R Z5268 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1925,(R Z5793 u107 107),Z1925,Z1925⟩,⟨Z2876,(R Z7355 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z421 65),(R Z4535 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),(R Z5363 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2186 u108 108),Z5954,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3118 u108 108) u128 128),Z7798,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z647,Z4921,Z647,Z647⟩,⟨(R u84 Z1435 84),Z5465,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2454,Z6634,Z2454,Z2454⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R Z5045 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1737,(R Z5713 u102 102),Z1737,Z1737⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6995 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z4284,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u30 Z1087 30),Z5285,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1992 7),(R Z5810 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2917,Z7543,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z470 76),Z4582,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1271 121),Z5379,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2254 44),(R Z6062 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3257⟩,⟨⟨Z689,(R Z4941 u102 102),Z689,Z689⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5495 u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2509 57),Z6745,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R Z5202 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1819 36),(R (R Z5740 u102 102) u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2813 126),(R Z7134 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4327 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z5302 u114 114),Z1129,Z1129⟩,⟨(R u36 Z2035 36),Z5837,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2951 121),(R Z7645 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4631,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1341,Z5395,Z1341,Z1341⟩,⟨Z2339,Z6358,Z2339,Z2339⟩,Z3357⟩,⟨⟨(R u7 Z723 7),Z4962,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1582 93),(R Z5605 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2619,(R Z6841 u28 28),Z2619,Z2619⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4094,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z5237,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5771,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2856,(R Z7254 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z362 71),(R Z4436 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5321 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R Z5855 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R Z7745 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4683 u114 114),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1391,Z5411,Z1391,Z1391⟩,⟨Z2413,Z6486,Z2413,Z2413⟩,Z3418⟩,⟨⟨(R u76 Z785 76),(R Z5008 u102 102),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u30 Z1608 30),(R Z5621 u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2655,Z6881,Z2655,Z2655⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z5031,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5641 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u36 Z2680 36),Z6925,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z287,Z4239,Z287,Z287⟩,⟨Z1056,Z5272,Z1056,Z1056⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5797 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2885,Z7383,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z428 65),(R Z4547 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,(R (R Z5367 u102 102) u114 114),Z1223,Z1223⟩,⟨(R u44 Z2194 44),Z5978,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3204 126),Z7809,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z657,Z4927,Z657,Z657⟩,⟨(R u76 Z1439 76),Z5470,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u44 Z2472 44),Z6666,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z895,Z5049,Z895,Z895⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5718 u102 102) u107 107),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2749,Z7003,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z316 7),(R Z4291 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z5289,Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z5815 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2926 u128 128),(R Z7568 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u76 Z477 76),Z4587,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5383 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2295,Z6094,Z2295,Z2295⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z701 u94 94),Z4945,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨(R u121 Z2544 121),Z6772,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z5206,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5752 u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2827,Z7147,Z2827,Z2827⟩⟩,⟨⟨Z334,(R Z4347 u114 114),Z334,Z334⟩,⟨(R u7 Z1139 7),Z5306,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2047 36),(R Z5842 u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2956 121),(R Z7689 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4647,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1364 u28 28),Z5399,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u125 125),Z6382,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3376⟩,⟨⟨(R u71 Z739 71),Z4983,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1586,Z5609,Z1586,Z1586⟩,⟨Z2634,(R Z6847 u28 28),Z2634,Z2634⟩,Z3670⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4107,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1014 84),(R Z5241 u114 114),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1871,(R Z5776 u114 114),Z1871,Z1871⟩,⟨Z2860,Z7273,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z366 71),(R Z4447 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5325,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z5859 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z7749 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4695,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u76 Z1423 76),Z5415,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2430,Z6526,Z2430,Z2430⟩,Z3427⟩,⟨⟨Z794,(R Z5015 u114 114),Z794,Z794⟩,⟨Z1637,Z5625,Z1637,Z1637⟩,⟨Z2659,Z6887,Z2659,Z2659⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5037,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z5646,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2701 84),Z6940,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z296 u102 102),Z4255,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1072,(R Z5277 u107 107),Z1072,Z1072⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5801 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7446 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z440,Z4559,Z440,Z440⟩,⟨(R u84 Z1227 84),(R Z5371 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,Z6002,Z2207,Z2207⟩,⟨Z3211,Z7825,Z3211,Z3211⟩⟩,⟨⟨(R u30 Z666 30),(R Z4931 u114 114),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u93 Z1487 93),(R (R Z5475 u107 107) u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2489,Z6713,Z2489,Z2489⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,Z5055,Z907,Z907⟩,⟨(R u36 Z1771 36),(R (R Z5723 u102 102) u107 107),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2761,Z7026,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z320 71),Z4298,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1112,Z5293,Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z5820,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),(R Z7590 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4607 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u30 Z1305 30),(R Z5387 u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6142,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3323⟩,⟨⟨Z705,Z4949,Z705,Z705⟩,⟨Z1571,Z5507,Z1571,Z1571⟩,⟨(R u121 Z2551 121),(R Z6808 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),Z5215,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5757 u107 107),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2836,Z7158,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z338 7),Z4356,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5310,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5846,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u121 Z2963 121),(R Z7733 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4659,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1373,(R Z5403 u114 114),Z1373,Z1373⟩,⟨(R u126 Z2386 126),Z6422,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3384⟩,⟨⟨(R u71 Z746 71),Z4987,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1591 93),Z5613,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2642,Z6860,Z2642,Z2642⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4191,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1018 84),Z5245,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1909,Z5782,Z1909,Z1909⟩,⟨Z2865,(R Z7297 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z370 71),Z4459,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),Z5344,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2131 u107 107),Z5864,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3045 121),(R Z7754 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4707,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1427,Z5436,Z1427,Z1427⟩,⟨Z2441,(R Z6550 u28 28),Z2441,Z2441⟩,Z3443⟩,⟨⟨Z798,Z5019,Z798,Z798⟩,⟨(R (R Z1654 u94 94) u128 128),Z5629,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2663,(R Z6891 u28 28),Z2663,Z2663⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z803 76),(R Z5024 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1663 1),Z5634,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6896,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4215,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5264 u102 102),Z1023,Z1023⟩,⟨(R Z1921 u102 102),Z5788,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2873,Z7340,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z398 1),(R Z4523 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),Z5349,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2180,Z5869,Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z7773,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4727,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u76 Z1432 76),(R Z5454 u102 102),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2451,Z6610,Z2451,Z2451⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z873,(R Z5042 u114 114),Z873,Z873⟩,⟨(R u36 Z1724 36),Z5652,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6976,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4279 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1081 30),(R Z5282 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1986 7),(R Z5807 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2911,(R Z7524 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R Z464 u12 12),(R Z4567 u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5376 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2248 44),Z6046,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z683,Z4936,Z683,Z683⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5488 u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6740,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R Z5199 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5735 u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2771 u125 125),(R Z7129 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4308,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u94 94),(R Z5299 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z5833,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z7596 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z491,(R Z4619 u107 107),Z491,Z491⟩,⟨Z1338,Z5392,Z1338,Z1338⟩,⟨Z2330,Z6318,Z2330,Z2330⟩,Z3352⟩,⟨⟨(R u7 Z716 7),Z4956,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u29 29),(R Z5601 u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6831,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3639⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4079 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z5220,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5768 u114 114),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2853,(R Z7249 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z343 7),Z4432,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z5318 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5852,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3018,(R Z7741 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z586 76),Z4671,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1388,Z5408,Z1388,Z1388⟩,⟨Z2404,(R Z6454 u28 28),Z2404,Z2404⟩,Z3412⟩,⟨⟨(R Z779 u12 12),(R (R Z5003 u102 102) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1598,(R Z5618 u107 107),Z1598,Z1598⟩,⟨Z2649,Z6867,Z2649,Z2649⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z5028 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5638 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u36 Z2674 36),Z6920,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z268,(R Z4231 u114 114),Z268,Z268⟩,⟨(R u93 Z1051 93),Z5269,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1928,(R Z5794 u107 107),Z1928,Z1928⟩,⟨Z2877,(R Z7356 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z422 65),(R Z4539 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R (R Z5364 u102 102) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2187,Z5958,Z2187,Z2187⟩,⟨(R (R Z3120 u108 108) u128 128),Z7800,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z652,Z4922,Z652,Z652⟩,⟨(R u76 Z1436 76),Z5466,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u44 Z2459 44),Z6642,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R Z5046 u114 114),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5714 u102 102),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R Z2745 u61 61),(R Z6996 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z4286,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,(R Z5286 u114 114),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z5811 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2920,Z7550,Z2920,Z2920⟩⟩,⟨⟨Z472,Z4583,Z472,Z472⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5380,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6070,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z693,Z4942,Z693,Z693⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5497 u114 114),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2512 57),Z6756,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),Z5203,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5741 u102 102) u114 114),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R (R Z2821 u102 102) u114 114),(R Z7136 u28 28),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩⟩,⟨⟨(R u71 Z331 71),Z4331,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z5303,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2041 36),(R Z5838 u114 114),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2952 121),(R Z7647 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4635,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,Z5396,Z1358,Z1358⟩,⟨(R Z2342 u125 125),(R Z6362 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3372⟩,⟨⟨(R u7 Z725 7),(R Z4980 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1583 93),(R Z5606 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2620,(R Z6843 u28 28),Z2620,Z2620⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4095,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1011 84),(R Z5238 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5772,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2857,(R Z7255 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z363 71),Z4439,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5322,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z5856 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),(R Z7746 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4684 u114 114),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1392,Z5412,Z1392,Z1392⟩,⟨Z2423,(R Z6494 u28 28),Z2423,Z2423⟩,Z3422⟩,⟨⟨Z788,(R Z5010 u102 102),Z788,Z788⟩,⟨(R u30 Z1609 30),(R Z5622 u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2656,Z6884,Z2656,Z2656⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z5033,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5642 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u36 Z2683 36),Z6926,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z290,Z4243,Z290,Z290⟩,⟨(R u93 Z1058 93),Z5273,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1946 u46 46),(R Z5798 u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2888,(R Z7413 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),(R Z4548 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,(R Z5368 u102 102),Z1224,Z1224⟩,⟨(R u44 Z2196 44),Z5986,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3205 126),Z7810,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4928 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5472,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6678,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z5050,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R (R Z5719 u102 102) u107 107) u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2755,Z7020,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z317 7),(R Z4292 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z5290,Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z5816 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2928 u128 128),(R Z7578 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4594 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5384 u107 107) u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z702 u94 94),(R Z4946 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1558,Z5503,Z1558,Z1558⟩,⟨(R u121 Z2547 121),Z6786,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),Z5207,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1824 36),(R Z5754 u107 107),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2830,Z7153,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z335 7),Z4351,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5307,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,Z5843,Z2054,Z2054⟩,⟨(R u121 Z2957 121),(R Z7690 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4651 u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1366 u28 28),Z5400,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2377 126),Z6394,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3378⟩,⟨⟨(R u71 Z740 71),Z4984,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1588,Z5610,Z1588,Z1588⟩,⟨Z2635,Z6849,Z2635,Z2635⟩,Z3671⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4115,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1015 84),Z5242,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1879,(R Z5777 u114 114),Z1879,Z1879⟩,⟨Z2862,Z7276,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z367 71),(R Z4448 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R Z5341 u102 102),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z5860 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),(R Z7751 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,Z4699,Z599,Z599⟩,⟨Z1424,Z5417,Z1424,Z1424⟩,⟨Z2431,(R Z6538 u28 28),Z2431,Z2431⟩,Z3428⟩,⟨⟨(R u76 Z795 76),Z5016,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1638,(R Z5626 u114 114),Z1638,Z1638⟩,⟨Z2660,Z6888,Z2660,Z2660⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5038,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z5647,Z1706,Z1706⟩,⟨(R u84 Z2710 84),Z6951,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R Z297 u102 102),Z4263,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1076,(R Z5278 u107 107),Z1076,Z1076⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5802 u107 107) u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2903 u64 64),(R Z7448 u28 28),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z446,Z4561,Z446,Z446⟩,⟨Z1228,(R Z5372 u102 102),Z1228,Z1228⟩,⟨(R u44 Z2243 44),Z6010,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3231,Z7830,Z3231,Z3231⟩⟩,⟨⟨(R u30 Z669 30),Z4932,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5477 u107 107),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2495,Z6724,Z2495,Z2495⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z915 u114 114),Z5193,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1773 36),(R (R Z5724 u102 102) u107 107),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2766 u125 125),(R Z7058 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4299,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,Z5294,Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z5821,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R Z7591 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4611 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5388 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6162,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3325⟩,⟨⟨(R u7 Z707 7),Z4950,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,Z5508,Z1572,Z1572⟩,⟨Z2570,Z6810,Z2570,Z2570⟩,Z3611⟩⟩,⟨⟨⟨Z87,Z4056,Z87,Z87⟩,⟨(R u84 Z1003 84),(R Z5216 u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u36 Z1828 36),(R Z5758 u107 107),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2847,Z7199,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z339 7),Z4359,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5311,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5848,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7734 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z578 76),Z4663,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1375,(R Z5404 u114 114),Z1375,Z1375⟩,⟨(R u126 Z2390 126),Z6430,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3385⟩,⟨⟨(R u71 Z748 71),Z4988,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1592 93),Z5614,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2644,Z6861,Z2644,Z2644⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4192,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1019 84),Z5246,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1911,Z5783,Z1911,Z1911⟩,⟨Z2866,Z7301,Z2866,Z2866⟩⟩,⟨⟨Z386,Z4463,Z386,Z386⟩,⟨(R Z1207 u20 20),Z5345,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,Z5865,Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R Z7760 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4711,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5437 u114 114),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2443,(R Z6562 u28 28),Z2443,Z2443⟩,Z3445⟩,⟨⟨Z799,Z5020,Z799,Z799⟩,⟨(R (R Z1655 u94 94) u128 128),Z5630,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2664,Z6892,Z2664,Z2664⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z804,(R Z5025 u107 107),Z804,Z804⟩,⟨(R u1 Z1666 1),Z5635,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u36 Z2669 36),Z6898,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4219 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5266 u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1922 u102 102),(R (R Z5790 u107 107) u114 114),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2874,Z7347,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z415 65),(R Z4527 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),Z5350,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2183 u108 108),Z5871,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3071,Z7779,Z3071,Z3071⟩⟩,⟨⟨(R u93 Z641 93),Z4731,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1433,(R Z5460 u102 102),Z1433,Z1433⟩,⟨(R Z2452 u107 107),Z6622,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R Z5043 u114 114),Z882,Z882⟩,⟨(R u36 Z1726 36),(R (R Z5708 u102 102) u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6982 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4280 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R Z5283 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z5808 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2914,(R Z7526 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z467 76),Z4571,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5377,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6054,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3255⟩,⟨⟨Z685,Z4937,Z685,Z685⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5489,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6741,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z5200,Z943,Z943⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5736 u102 102),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2800 126),(R Z7130 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4311,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),(R Z5300 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z5835,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7607,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z514 u12 12),Z4623,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1339 u94 94),Z5393,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2332,Z6342,Z2332,Z2332⟩,Z3353⟩,⟨⟨(R u7 Z720 7),Z4959,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1580 93),(R (R Z5602 u102 102) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6832,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z5221,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5769,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2854,(R Z7250 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z344 7),(R Z4434 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5319,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z5853 u114 114),Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z7742 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4675 u114 114),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1389,Z5409,Z1389,Z1389⟩,⟨Z2407,Z6462,Z2407,Z2407⟩,Z3413⟩,⟨⟨(R Z780 u12 12),(R Z5005 u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1604,(R (R Z5619 u107 107) u114 114),Z1604,Z1604⟩,⟨Z2651,Z6875,Z2651,Z2651⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z5029,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5639 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2677,(R Z6922 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z269,(R Z4232 u114 114),Z269,Z269⟩,⟨Z1053,Z5270,Z1053,Z1053⟩,⟨Z1931,(R Z5795 u107 107),Z1931,Z1931⟩,⟨Z2878,(R Z7357 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),(R Z4543 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),(R Z5365 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2188 u108 108),Z5962,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3121 u108 108),Z7801,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z653,Z4924,Z653,Z653⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5467 u114 114),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u44 Z2461 44),Z6646,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3831,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z5047,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5715 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2746,(R Z6998 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z314 7),Z4287,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1093 30),Z5287,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1995 7),(R Z5812 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2923,Z7552,Z2923,Z2923⟩⟩,⟨⟨Z473,Z4584,Z473,Z473⟩,⟨(R u121 Z1276 121),Z5381,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6074,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z696,(R Z4943 u107 107),Z696,Z696⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5499,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2516 57),Z6757,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),Z5204,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1821 36),(R Z5745 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2825,Z7145,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4335 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5304,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2042 36),(R Z5840 u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2953 121),(R Z7650 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,Z4639,Z519,Z519⟩,⟨(R Z1362 u28 28),(R Z5397 u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2344 u125 125),Z6370,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3373⟩,⟨⟨(R u71 Z733 71),Z4981,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,(R Z5607 u102 102),Z1584,Z1584⟩,⟨Z2623,(R Z6845 u28 28),Z2623,Z2623⟩,Z3651⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,⟨(R u84 Z1012 84),Z5239,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u36 Z1837 36),Z5773,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2858,Z7258,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z364 71),Z4440,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5323,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z5857 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3029 57),(R Z7747 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4687 u114 114),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1421,Z5413,Z1421,Z1421⟩,⟨Z2427,Z6502,Z2427,Z2427⟩,Z3424⟩,⟨⟨(R u76 Z790 76),(R Z5011 u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1614,(R Z5623 u107 107),Z1614,Z1614⟩,⟨Z2657,Z6885,Z2657,Z2657⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z5034,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z5643,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2697,Z6927,Z2697,Z2697⟩⟩,⟨⟨Z294,Z4247,Z294,Z294⟩,⟨(R u93 Z1064 93),Z5275,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1947 u54 54),(R Z5799 u107 107),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7444 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4551 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),(R Z5369 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u44 Z2198 44),(R Z5990 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3207 126),Z7811,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u30 Z660 30),Z4929,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u93 Z1484 93),(R Z5473 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2482,Z6682,Z2482,Z2482⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z5052,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R Z5721 u102 102) u107 107),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2757,Z7022,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z318 71),Z4295,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1106,Z5291,Z1106,Z1106⟩,⟨(R u71 Z2010 71),(R Z5817 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2929 u128 128),(R Z7588 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4595 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1288,(R Z5385 u107 107),Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u61 61),Z6122,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3319⟩,⟨⟨(R Z703 u94 94),Z4947,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1559,Z5504,Z1559,Z1559⟩,⟨(R u121 Z2548 121),Z6788,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3898,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1000 84),Z5209,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1825 36),(R (R Z5755 u107 107) u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2833,Z7155,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z336 7),Z4354,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5308,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,Z5844,Z2064,Z2064⟩,⟨(R u121 Z2961 121),(R Z7692 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4655,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1370,Z5401,Z1370,Z1370⟩,⟨(R u126 Z2380 126),(R Z6410 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3380⟩,⟨⟨(R u71 Z742 71),(R Z4985 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1589,(R Z5611 u114 114),Z1589,Z1589⟩,⟨Z2639,Z6856,Z2639,Z2639⟩,Z3672⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,⟨(R u84 Z1016 84),Z5243,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1897,Z5779,Z1897,Z1897⟩,⟨Z2863,Z7286,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z368 71),Z4451,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1198,Z5342,Z1198,Z1198⟩,⟨(R u121 Z2126 121),(R Z5861 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R Z7752 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4703,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1425 84),Z5433,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2435,(R Z6542 u28 28),Z2435,Z2435⟩,Z3430⟩,⟨⟨(R u76 Z796 76),Z5017,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1640,Z5627,Z1640,Z1640⟩,⟨Z2661,Z6889,Z2661,Z2661⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z5039,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z5648,Z1712,Z1712⟩,⟨(R (R Z2713 u100 100) u114 114),Z6956,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4271 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1077,(R (R Z5279 u107 107) u114 114),Z1077,Z1077⟩,⟨Z1977,(R (R Z5804 u107 107) u114 114),Z1977,Z1977⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7450 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z459,Z4562,Z459,Z459⟩,⟨Z1232,(R Z5373 u107 107),Z1232,Z1232⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6018,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7835,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z679,Z4933,Z679,Z679⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5478 u107 107),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6731,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5195,Z917,Z917⟩,⟨Z1791,(R (R Z5726 u102 102) u114 114),Z1791,Z1791⟩,⟨(R Z2767 u125 125),(R Z7072 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4300,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,Z5296,Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R Z5823 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R Z7592 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z483,(R Z4614 u107 107),Z483,Z483⟩,⟨Z1322,(R Z5389 u107 107),Z1322,Z1322⟩,⟨(R Z2321 u61 61),Z6206,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3326⟩,⟨⟨(R u7 Z710 7),Z4951,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u29 29),(R Z5598 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6811,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4059,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),Z5217,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5759 u107 107),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2848,(R Z7217 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z340 7),Z4363,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5312,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5849,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7736 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4666,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1377,(R Z5405 u114 114),Z1377,Z1377⟩,⟨(R u126 Z2393 126),Z6442,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3386⟩,⟨⟨(R u71 Z749 71),Z4989,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1594 93),Z5615,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2645,Z6862,Z2645,Z2645⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4195,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1020 84),(R Z5260 u102 102),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1914,Z5785,Z1914,Z1914⟩,⟨Z2868,(R Z7322 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z387,Z4464,Z387,Z387⟩,⟨(R u84 Z1209 84),(R Z5346 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u44 Z2140 44),Z5866,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u121 Z3048 121),(R Z7761 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z629,Z4715,Z629,Z629⟩,⟨(R u84 Z1429 84),Z5438,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2448 u107 107),(R Z6566 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3446⟩,⟨⟨Z800,(R Z5021 u107 107),Z800,Z800⟩,⟨(R (R Z1656 u94 94) u128 128),Z5631,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2665,Z6893,Z2665,Z2665⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31928 ok31928)
