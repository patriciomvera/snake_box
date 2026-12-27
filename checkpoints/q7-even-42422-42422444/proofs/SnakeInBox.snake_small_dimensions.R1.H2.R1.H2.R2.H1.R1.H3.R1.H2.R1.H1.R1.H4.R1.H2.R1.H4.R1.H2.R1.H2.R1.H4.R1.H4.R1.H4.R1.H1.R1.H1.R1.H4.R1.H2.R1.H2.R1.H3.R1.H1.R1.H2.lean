import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s17632 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 118761215098888) (lf 286739) (lf 286739)) (lf 1630279) (lf 8523800679) (lf 125355869110316)) (node (node (lf 120409073885339) (lf 14497021988) (lf 120409073885339) (lf 120409073885339)) (lf 123159329751184) (lf 3424537) (lf 9150639001836842729524)) (node (node (lf 15570698406) (lf 972891882009526342) (lf 15570698406) (lf 15570698406)) (lf 120410617757850) (lf 3309935) (lf 119861129461846)) (node (lf 169328347856932) (lf 135805726941383) (lf 10201464856) (lf 9150593984532266614870))) (node (node (node (lf 1433745) (lf 127556100014092) (lf 1433745) (lf 1433745)) (lf 99739700883462732043010058) (lf 2039929) (lf 9150593961442522431532)) (node (node (lf 6375858207) (lf 855780690787549232) (lf 6375858207) (lf 6375858207)) (lf 186922681647172) (lf 3391797) (lf 9150503894947532996662)) (node (lf 26941055131685) (lf 140202699579599) (lf 3473785) (lf 126458870415456)) (node (lf 9076626847213796245654) (lf 1630363545429098538) (lf 9372062965723380514840) (lf 1117015860944175200))) (node (node (node (lf 1286297) (lf 936831191234412566) (lf 1286297) (lf 1286297)) (lf 13960323274) (lf 17114718431) (lf 126455917625396)) (node (node (lf 10625473221738958618640) (lf 999907981276201030) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 122609976631495) (lf 3424597) (lf 119859250413626)) (node (lf 7449485359) (lf 123709622460577) (lf 981879282806915083) (lf 139653681234026)) (node (lf 104466155454634) (lf 69826438324303) (lf 10469900316) (lf 1144050653250650224))) (node (node (node (lf 100066162573463) (lf 127557845598234) (lf 100066162573463) (lf 100066162573463)) (lf 16040714443) (lf 3514795) (lf 9371900851529957670964)) (node (node (lf 1315079681447600162) (lf 972891881472655422) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 1008925627905638552) (lf 3490145) (lf 123158993305676)) (node (lf 1369121227842879504) (lf 1603336999258325028) (lf 16643981319) (lf 1117004865827897420)) (node (lf 105015911309487) (lf 974899) (lf 8633886968994110799916) (lf 114361557975048)))) (node (node (node (node (lf 319495) (lf 130857453862920) (lf 319495) (lf 319495)) (lf 15436726471) (lf 7986798647) (lf 136350985551916)) (node (node (lf 119859250954395) (lf 130856380121124) (lf 119859250954395) (lf 119859250954395)) (lf 6107603027) (lf 3244321) (lf 9150422830154240180278)) (node (node (lf 1400875) (lf 1071975471858434118) (lf 1400875) (lf 1400875)) (lf 69825498701915) (lf 3457393) (lf 128657222615126)) (node (lf 30239992635415) (lf 8781695141208057757862) (lf 918817894384107544) (lf 1144031961552912470))) (node (node (node (lf 1695919) (lf 15571025932) (lf 1695919) (lf 1695919)) (lf 119860593524939) (lf 3080313) (lf 7896026217641687826484)) (node (node (lf 14966595743) (lf 104465953226814) (lf 14966595743) (lf 14966595743)) (lf 12618104422856248672326) (lf 3211583) (lf 9150548930943806783542)) (node (lf 24741897609229) (lf 9371954918371161194654) (lf 3219847) (lf 139653010145376)) (node (lf 12416639129) (lf 129207851638955) (lf 9150395794262824747036) (lf 9371981942711529554020))) (node (node (node (lf 1745049) (lf 972886381230080022) (lf 1745049) (lf 1745049)) (lf 1695823) (lf 140204310388927) (lf 139650057355316)) (node (node (lf 123705863938201) (lf 122060287705182) (lf 123705863938201) (lf 123705863938201)) (lf 9076798002144061571222) (lf 3424599) (lf 128655343566906)) (node (lf 7449600047) (lf 1859683) (lf 12214255627) (lf 7896161338824648720460)) (node (lf 483381) (lf 131407411994799) (lf 8412679153700431380508) (lf 936831191234035720))) (node (node (node (lf 18143619768329) (lf 855785095008075808) (lf 18143619768329) (lf 18143619768329)) (lf 1712209) (lf 3227913) (lf 9371909858729212428340)) (node (node (lf 10846928735012479320070) (lf 127557845893182) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1794139) (lf 3457381) (lf 13691125836)) (node (lf 97318457409680) (lf 1876194) (lf 6641602569237720039448) (lf 9150566961834990714964)) (node (lf 140200551866527) (lf 2023651) (lf 8043600165833586163756) (lf 130854232637448)))) (node (node (node (node (lf 221195) (lf 118757993480204) (lf 221195) (lf 221195)) (lf 4765294601) (lf 16712130775) (lf 9150503889449974857772)) (node (node (lf 10805813403) (lf 891803990382641190) (lf 10805813403) (lf 10805813403)) (lf 5839151123) (lf 3162407) (lf 119858981978166)) (node (node (lf 90068884478223274941366282) (lf 999917878491463760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 105784551419033653416149022) (lf 3424627) (lf 123159932829786)) (node (lf 11437512784544503578662) (lf 136904835916005) (lf 9371909843336049639448) (lf 9150612001129799385178))) (node (node (node (lf 2214731785) (lf 855785094336987158) (lf 2214731785) (lf 2214731785)) (lf 128657491869899) (lf 136904835801273) (lf 102266661453876)) (node (node (lf 12819095703) (lf 108863999754308) (lf 12819095703) (lf 12819095703)) (lf 122610110882003) (lf 3408201) (lf 9371972910223507357750)) (node (lf 11812577450) (lf 193520556818512) (lf 3408255) (lf 136354743648356)) (node (lf 16711622837) (lf 1957999) (lf 112160655638556) (lf 1117018059967430756))) (node (node (node (lf 14295670941) (lf 1044957169407737878) (lf 14295670941) (lf 14295670941)) (lf 7449747535) (lf 2089209) (lf 918833287546896436)) (node (node (lf 1008894837821505680) (lf 891817184522174526) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 123709622509781) (lf 3440987) (lf 8412679170193105797178)) (node (lf 16040468655) (lf 7181459523) (lf 14630469639) (lf 9150539935839179931724)) (node (lf 434205) (lf 1144045712428351662) (lf 1116978477548830748) (lf 91264028819464))) (node (node (node (lf 10805780631) (lf 1071957877122252832) (lf 10805780631) (lf 10805780631)) (lf 7583965261) (lf 3244301) (lf 9150566944242804670516)) (node (node (lf 15503581351) (lf 118760812396612) (lf 15503581351) (lf 15503581351)) (lf 50033349713947) (lf 3424615) (lf 119860995244116)) (node (lf 3691405347) (lf 13208400242012121219110) (lf 102264782405656) (lf 9371981933915436531796)) (node (lf 1144019320927797406) (lf 1859763) (lf 9150404810258172526636) (lf 118760006991880)))) (node (node (node (node (lf 9887797112474236461066) (lf 111063023042572) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 1663051) (lf 17114783927) (lf 8265123224305089069100)) (node (node (lf 4228128799) (lf 7674737338654227218470) (lf 4228128799) (lf 4228128799)) (lf 119861130461395) (lf 3195179) (lf 128655075131446)) (node (node (lf 129205167055019) (lf 1071984268622544976) (lf 129205167055019) (lf 129205167055019)) (lf 140202699612375) (lf 3375481) (lf 14630649946)) (node (lf 105015777091735) (lf 136355080093924) (lf 9371954879332323426328) (lf 9372063002007264231514))) (node (node (node (lf 11879587985) (lf 999900282413105174) (lf 11879587985) (lf 11879587985)) (lf 44535388872717) (lf 1720444884563640414) (lf 117659824472116)) (node (node (lf 1318945) (lf 122058139484228) (lf 1318945) (lf 1318945)) (lf 122610110881943) (lf 3440973) (lf 9372062982216054931510)) (node (lf 1433647) (lf 15101321425) (lf 10200743943) (lf 136354877866086)) (node (lf 105015911276715) (lf 62129856929839) (lf 123155772080156) (lf 1144040757645934694))) (node (node (node (lf 30238247673875) (lf 118757591121946) (lf 30238247673875) (lf 30238247673875)) (lf 14966989007) (lf 3162371) (lf 8412670159695316156468)) (node (node (lf 2885984291) (lf 1071961172301348926) (lf 2885984291) (lf 2885984291)) (lf 123709622509721) (lf 3318163) (lf 9372062984415078187066)) (node (lf 12819226791) (lf 128658297356515) (lf 15435874315) (lf 9150593979034708475980)) (node (lf 69823216672815) (lf 1657386792661942320) (lf 7822230229749414133804) (lf 118759067353096))) (node (node (node (lf 1269787) (lf 999917875270238240) (lf 1269787) (lf 1269787)) (lf 123709085573325) (lf 3244303) (lf 1026919678603984948)) (node (node (lf 15637815463) (lf 15571025988) (lf 15637815463) (lf 15637815463)) (lf 1558295504352788506) (lf 3441003) (lf 128657088397396)) (node (lf 12550856883) (lf 131407277777095) (lf 123155503644696) (lf 1144030862041284692)) (node (lf 5704884293) (lf 8523817079) (lf 116559775957036) (lf 15569813512))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 127557308121096) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6912925767) (lf 8523800663) (lf 126455380754476)) (node (node (lf 120409073901723) (lf 104458168549412) (lf 120409073901723) (lf 120409073901723)) (lf 123159329734800) (lf 3490073) (lf 9371999930721760002100)) (node (node (lf 15570763942) (lf 1044949476047454278) (lf 15570763942) (lf 15570763942)) (lf 1826911) (lf 3375473) (lf 123159664394326)) (node (lf 12416622771) (lf 135805189808295) (lf 136349643374616) (lf 1026938370301657174))) (node (node (node (lf 1695889) (lf 14496071692) (lf 1695889) (lf 1695889)) (lf 120410416455883) (lf 25233924214) (lf 9150611975841031946284)) (node (node (lf 10805829787) (lf 118759067516976) (lf 10805829787) (lf 10805829787)) (lf 22817710148) (lf 3359031) (lf 9150539923744552026166)) (node (lf 3288703019) (lf 140202699579551) (lf 3506553) (lf 128657893703776)) (node (lf 9076653868811560468630) (lf 1630363545428901930) (lf 94568469331996) (lf 9372063005305799114848))) (node (node (node (lf 12147990681) (lf 118757322686486) (lf 12147990681) (lf 12147990681)) (lf 13960323274) (lf 17114718399) (lf 128654940913716)) (node (node (lf 87046200935750735069642768) (lf 127556637884486) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 118211661586583) (lf 3473749) (lf 123157785346106)) (node (lf 3154468903) (lf 15101272225) (lf 12080021511) (lf 16643981424)) (node (lf 104466155454618) (lf 110621361574202983892762670) (lf 136349911810076) (lf 14495612936))) (node (node (node (lf 117658348617879) (lf 118757993512992) (lf 117658348617879) (lf 117658348617879)) (lf 14966972615) (lf 3547567) (lf 8043744285419708792884)) (node (node (lf 10773348927599370608674) (lf 1044949475510583358) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1117012018962530456) (lf 3514795) (lf 125358016593996)) (node (lf 11216124826914795126800) (lf 15571132642) (lf 16643981323) (lf 9372062994310682837068)) (node (lf 105015911309471) (lf 811091) (lf 9150395803058917769260) (lf 14497021960)))) (node (node (node (node (lf 1677860873) (lf 118757322309644) (lf 1677860873) (lf 1677860873)) (lf 15436792007) (lf 7986667575) (lf 139649520484396)) (node (node (lf 1286173) (lf 118759605190694) (lf 1286173) (lf 1286173)) (lf 5704933395) (lf 3178789) (lf 112162400469046)) (node (node (lf 58827026571307) (lf 1071984267951456326) (lf 58827026571307) (lf 58827026571307)) (lf 69825498701911) (lf 3482023) (lf 14362214486)) (node (lf 34638307581975) (lf 9076843046387410583718) (lf 9150539907251877609496) (lf 9372062999808240975958))) (node (node (node (lf 113261375897744) (lf 118757322424342) (lf 113261375897744) (lf 113261375897744)) (lf 128656686547147) (lf 16712016089) (lf 8264961099116549947444)) (node (node (lf 10671579287) (lf 891817192172601406) (lf 10671579287) (lf 10671579287)) (lf 12618104422856248672278) (lf 3244351) (lf 9371909859828724056118)) (node (lf 3288703013) (lf 9371954918371161129118) (lf 3416479) (lf 126459138850916)) (node (lf 16711622839) (lf 130857656139978) (lf 100066027552796) (lf 1053967664647323748))) (node (node (node (lf 14295670937) (lf 1044949472826228758) (lf 14295670937) (lf 14295670937)) (lf 5436465227) (lf 140204310257855) (lf 7822338320538517733428)) (node (node (lf 123705863938193) (lf 15571026104) (lf 123705863938193) (lf 123705863938193)) (lf 9076770979996205891734) (lf 3490135) (lf 12483166266)) (node (lf 11879702699) (lf 6913040483) (lf 12482723851) (lf 8265096220299510841420)) (node (lf 483373) (lf 1144045712696983758) (lf 9150548916650155622428) (lf 127553415331848))) (node (node (node (lf 153933775577110) (lf 101165807730720) (lf 153933775577110) (lf 153933775577110)) (lf 7583965263) (lf 3293449) (lf 8265123228703135580212)) (node (node (lf 10847144907794593103878) (lf 1044957172092092478) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 52232909905995) (lf 3506533) (lf 136353133035596)) (node (lf 1466419) (lf 1900773) (lf 94568200896536) (lf 1026937270790029396)) (node (lf 1144019321196298414) (lf 2023635) (lf 8264961094718503436332) (lf 104458168549384)))) (node (node (node (node (lf 352267) (lf 15569551372) (lf 352267) (lf 352267)) (lf 5436399625) (lf 16712130743) (lf 9150539918246993887276)) (node (node (lf 10738704538) (lf 936839987327434790) (lf 10738704538) (lf 10738704538)) (lf 14430150867) (lf 3211559) (lf 123157516910646)) (node (node (lf 102816082665643) (lf 127557846040656) (lf 102816082665643) (lf 102816082665643)) (lf 123710025195735) (lf 3473779) (lf 125358956118106)) (node (lf 11437512784544503578646) (lf 15638257893) (lf 8265123213309972791320) (lf 1053962167089184858))) (node (node (node (lf 3288604689) (lf 101165136642070) (lf 3288604689) (lf 3288604689)) (lf 1679437) (lf 1121531562716496056) (lf 9150422829054728552500)) (node (node (lf 14966579351) (lf 111063023042628) (lf 14966579351) (lf 14966579351)) (lf 119311441748167) (lf 3490121) (lf 9371981917422762115126)) (node (lf 11812577450) (lf 193520556818464) (lf 3441023) (lf 139653278580836)) (node (lf 16711622809) (lf 62129856929895) (lf 116558702215196) (lf 1144039658134306916))) (node (node (node (lf 1745077) (lf 828759098794573850) (lf 1745077) (lf 1745077)) (lf 7449862223) (lf 2089185) (lf 9150503893848021368884)) (node (node (lf 1008894837821472912) (lf 936853181466968126) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 136903762043093) (lf 3473755) (lf 9150548933142830039098)) (node (lf 11745452199) (lf 15504023779) (lf 14630469643) (lf 9371900864724097204300)) (node (lf 368669) (lf 62129856716849) (lf 9372062967922403770396) (lf 891803990382395400))) (node (node (node (lf 12416393367) (lf 1044939577892519968) (lf 12416393367) (lf 12416393367)) (lf 62128917192781) (lf 3293453) (lf 9371927873127721943092)) (node (node (lf 15503646887) (lf 127556905418820) (lf 15503646887) (lf 15503646887)) (lf 1558297154224275530) (lf 3457383) (lf 123159530176596)) (node (lf 3691405331) (lf 13208400238163494748198) (lf 112160387203096) (lf 9150639019429028773972)) (node (lf 5033730115) (lf 1728691) (lf 102266124582956) (lf 127556100014088)))) (node (node (node (node (lf 9887797121270329483274) (lf 14497021964) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 58829979623499) (lf 16577781975) (lf 8412697176895033917484)) (node (node (lf 6375612447) (lf 972891879862042662) (lf 6375612447) (lf 6375612447)) (lf 186922681647172) (lf 3178801) (lf 12214730806)) (node (node (lf 128654538801323) (lf 1071978771601277022) (lf 128654538801323) (lf 128654538801323)) (lf 122610245099679) (lf 3408249) (lf 136354072559706)) (node (lf 101717107859607) (lf 1925227) (lf 9150611964845915668504) (lf 9150612004428334268512))) (node (node (node (lf 14027071633) (lf 127555698081814) (lf 14027071633) (lf 14027071633)) (lf 1495239061920104516) (lf 1720444884563640382) (lf 119858847760436)) (node (node (lf 53328528793625) (lf 15570763844) (lf 53328528793625) (lf 53328528793625)) (lf 135804250415303) (lf 3457357) (lf 112162668904506)) (node (lf 3288719403) (lf 123710025113761) (lf 10469212167) (lf 139653412798566)) (node (lf 105015911276699) (lf 69826572574823) (lf 125354795368476) (lf 9372063008604333998182))) (node (node (node (lf 30238650343447) (lf 127553684144154) (lf 30238650343447) (lf 30238650343447)) (lf 16040730831) (lf 3195139) (lf 8634031088580233429044)) (node (node (lf 2886000675) (lf 7674737351848366751806) (lf 2886000675) (lf 2886000675)) (lf 136903762043033) (lf 3375457) (lf 116561923440716)) (node (lf 16040583343) (lf 1876069) (lf 15704342535) (lf 8486529206778466173004)) (node (lf 69823216672799) (lf 202317723467824) (lf 7896017206044386557996) (lf 104465953177608))) (node (node (node (lf 85231410240267290920763402) (lf 127557845647392) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 123709085556881) (lf 3260687) (lf 9150611980239078457396)) (node (node (lf 15637880999) (lf 130856380121156) (lf 15637880999) (lf 15637880999)) (lf 122060489244874) (lf 3457387) (lf 14227996756)) (node (lf 102266796671155) (lf 135805324288199) (lf 125354526933016) (lf 8412697199984778100822)) (node (lf 6778626117) (lf 8121147495) (lf 117659287601196) (lf 118760543928328))))) (node (node (node (node (node (lf 73735) (lf 15571025928) (lf 73735) (lf 73735)) (lf 127008023109831) (lf 8523800631) (lf 128654404042796)) (node (node (lf 102265185861787) (lf 14496071716) (lf 102265185861787) (lf 102265185861787)) (lf 1728595) (lf 3277083) (lf 1144013269855240244)) (node (node (lf 127555698294950) (lf 999917877820375110) (lf 127555698294950) (lf 127555698294950)) (lf 53332690034775) (lf 3408241) (lf 125358687682646)) (node (lf 12349513906) (lf 9076870068535266394310) (lf 139648178307096) (lf 9150639020528540401750))) (node (node (node (lf 1433759) (lf 127556905418764) (lf 1433759) (lf 1433759)) (lf 129206509478091) (lf 25233924214) (lf 9150638997438796218412)) (node (node (lf 10805829783) (lf 972891880533131312) (lf 10805829783) (lf 10805829783)) (lf 14497259730) (lf 3424567) (lf 9371900852629469298742)) (node (lf 26941055131661) (lf 9371954918371161194702) (lf 3539321) (lf 15033303136)) (node (lf 12416639157) (lf 1630361895557480490) (lf 9150359765465805717532) (lf 8634112179761805312100))) (node (node (node (lf 14295474329) (lf 127553415708694) (lf 14295474329) (lf 14295474329)) (lf 1679562) (lf 17114587327) (lf 12080513076)) (node (node (lf 123705863954589) (lf 118761215950928) (lf 123705863954589) (lf 123705863954589)) (lf 9076798002144061571270) (lf 3490133) (lf 125356808634426)) (node (lf 4228243495) (lf 15101206689) (lf 12080021515) (lf 17046683760)) (node (lf 104466155389082) (lf 140203773485287) (lf 139648446742556) (lf 82467935666184))) (node (node (node (lf 117659959230615) (lf 972868789714862112) (lf 117659959230615) (lf 117659959230615)) (lf 16040714439) (lf 3383707) (lf 8412679166894570913844)) (node (node (lf 1368103) (lf 8781587032269226901566) (lf 1368103) (lf 1368103)) (lf 1117015867454570648) (lf 3391845) (lf 126457528238156)) (node (lf 11879702701) (lf 15571132642) (lf 17046683659) (lf 9150548947436481200212)) (node (lf 140200551866551) (lf 679987) (lf 100067101294636) (lf 122058139484168)))) (node (node (node (node (lf 1188963496839159814) (lf 765696601867108364) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 126458200178887) (lf 17114800375) (lf 8043699245025388494892)) (node (node (lf 18143888236557) (lf 855775193229410342) (lf 18143888236557) (lf 18143888236557)) (lf 6107619411) (lf 3195173) (lf 116560447045686)) (node (node (lf 58827831877675) (lf 972891882277961802) (lf 58827831877675) (lf 58827831877675)) (lf 53332690001951) (lf 3359091) (lf 136353804124246)) (node (lf 65424633159703) (lf 9076870068535266164902) (lf 8043744270026546003992) (lf 8412724223781565628506))) (node (node (node (lf 1140957193) (lf 1044926383081701398) (lf 1140957193) (lf 1140957193)) (lf 1053962173398221003) (lf 16712016057) (lf 8633895980591412068404)) (node (node (lf 12819095707) (lf 118760007991358) (lf 12819095707) (lf 12819095707)) (lf 12618104419007622332438) (lf 3277119) (lf 9150566945342316298294)) (node (lf 26941055082509) (lf 9371954918370892693662) (lf 3359103) (lf 128658162139236)) (node (lf 136901614297241) (lf 130857656139946) (lf 9150404801462079504412) (lf 9150639028225121796196))) (node (node (node (lf 1482909) (lf 999917874599149590) (lf 1482909) (lf 1482909)) (lf 5436465223) (lf 140203773386943) (lf 8265060178308352278580)) (node (node (lf 725166411895472272) (lf 130856380727406) (lf 725166411895472272) (lf 725166411895472272)) (lf 9076798002144061472918) (lf 3359067) (lf 136351925076026)) (node (lf 11879702695) (lf 7181475939) (lf 13690830855) (lf 8486457149184428113996)) (node (lf 483357) (lf 1144045712696983726) (lf 9150593952646429409308) (lf 127553683800072))) (node (node (node (lf 153933305790472) (lf 118759605141536) (lf 153933305790472) (lf 153933305790472)) (lf 62128917192783) (lf 3178765) (lf 8634058110177997701172)) (node (node (lf 10847144912192639614982) (lf 118760543928388) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 52232909905947) (lf 3359079) (lf 139651667968076)) (node (lf 3691421747) (lf 1892455) (lf 98966247473176) (lf 9150611997831264501844)) (node (lf 1144019321196298398) (lf 2023603) (lf 8412535047308448284716) (lf 891817184522125320)))) (node (node (node (node (lf 614411) (lf 127554757672972) (lf 614411) (lf 614411)) (lf 5436383241) (lf 17114783975) (lf 8043744281021662281772)) (node (node (lf 2214846491) (lf 118758396428326) (lf 2214846491) (lf 2214846491)) (lf 14698586323) (lf 3227943) (lf 125356540198966)) (node (node (lf 129204361732267) (lf 1044957173300052048) (lf 129204361732267) (lf 129204361732267)) (lf 123710025195727) (lf 3506547) (lf 126458467762266)) (node (lf 11437512780695877238806) (lf 16712016103) (lf 9371927857734559154200) (lf 9150639022727563657306))) (node (node (node (lf 5436088337) (lf 891813891356016662) (lf 5436088337) (lf 5436088337)) (lf 44535388921925) (lf 2089087) (lf 112162266251316)) (node (node (lf 14966841503) (lf 114361557975108) (lf 14966841503) (lf 14966841503)) (lf 119311441748119) (lf 3195211) (lf 9371999931821271629878)) (node (lf 1417386) (lf 193520556703776) (lf 3473791) (lf 128658296356966)) (node (lf 1116994424628740248) (lf 69826572574827) (lf 117658213859356) (lf 9150639029324633423974))) (node (node (node (lf 116560313417880) (lf 101165405077530) (lf 116560313417880) (lf 116560313417880)) (lf 14027448523) (lf 2040033) (lf 8043735278220454035508)) (node (node (lf 1008894837687255184) (lf 118760007041086) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 119311441764505) (lf 3490139) (lf 9150611983537613340730)) (node (lf 12819226795) (lf 15772459235) (lf 15301640199) (lf 9150548943038434689100)) (node (lf 1564735) (lf 202317723713616) (lf 6715425585324827770924) (lf 936839987327189000))) (node (node (node (lf 14563877015) (lf 118757993775136) (lf 14563877015) (lf 14563877015)) (lf 7584096337) (lf 3162383) (lf 9150593965840568942644)) (node (node (lf 126456052433063) (lf 118761215098948) (lf 126456052433063) (lf 126456052433063)) (lf 1558297154224275482) (lf 3359083) (lf 125358553464916)) (node (lf 12282405043) (lf 128108608643271) (lf 116558433779736) (lf 9371999948313946046548)) (node (lf 6778560579) (lf 135255098540210) (lf 9150422824656682041388) (lf 1071961172301299720)))) (node (node (node (node (lf 81605370723245044590002182) (lf 15570763788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 58829979639883) (lf 16577781943) (lf 981879284283686956)) (node (node (lf 2080595991) (lf 1044931881982099498) (lf 2080595991) (lf 2080595991)) (lf 22817710162) (lf 3211569) (lf 136351656640566)) (node (node (lf 128655344124075) (lf 130857454731374) (lf 128655344124075) (lf 128655344124075)) (lf 140202699612367) (lf 3424633) (lf 139652607492186)) (node (lf 9076653869361651925158) (lf 61030076801099) (lf 9150638986443679940632) (lf 1035951067114553440))) (node (node (node (lf 14027202705) (lf 1071957876451164182) (lf 14027202705) (lf 14027202705)) (lf 1495239061920055308) (lf 1720444884563509310) (lf 123157382692916)) (node (node (lf 53328528777241) (lf 936857586492899398) (lf 53328528777241) (lf 53328528777241)) (lf 119311441649815) (lf 3375445) (lf 116560715481146)) (node (lf 3288719399) (lf 15101321377) (lf 10469212171) (lf 15704391786)) (node (lf 105015911211163) (lf 69826438324327) (lf 126454307012636) (lf 1117021358502314090))) (node (node (node (lf 47832447000599) (lf 1044949473094664218) (lf 47832447000599) (lf 47832447000599)) (lf 13893198023) (lf 3318163) (lf 954862084565925940)) (node (node (lf 55528357404707) (lf 972886383914434622) (lf 55528357404707) (lf 55528357404707)) (lf 136903762026649) (lf 3408225) (lf 117661435084876)) (node (lf 1450033) (lf 195719848542276) (lf 15704342539) (lf 9150611993433217990732)) (node (lf 11732412989545260630046) (lf 974947) (lf 8043591158634331406380) (lf 12348588040))) (node (node (node (lf 102815008792731) (lf 127554757672996) (lf 102815008792731) (lf 102815008792731)) (lf 123159329751244) (lf 3293455) (lf 1035926877858742324)) (node (node (lf 15637881009) (lf 127558247759940) (lf 15637881009) (lf 15637881009)) (lf 122060489244826) (lf 3506539) (lf 136353669906516)) (node (lf 1482805) (lf 131407143526599) (lf 126454038577176) (lf 9150566962934502342742)) (node (lf 6778691653) (lf 8121147479) (lf 119858310889516) (lf 127556636950536))))) (node (node (node (node (node (lf 188423) (lf 127558247759880) (lf 188423) (lf 188423)) (lf 14362984647) (lf 7986798679) (lf 11543642156)) (node (node (lf 119857371906203) (lf 118761215098916) (lf 119857371906203) (lf 119857371906203)) (lf 5839167571) (lf 3178785) (lf 102266795671606)) (node (node (lf 15570763952) (lf 127557845958726) (lf 15570763952) (lf 15570763952)) (lf 53332690034767) (lf 3441009) (lf 126458199326806)) (node (lf 1499191) (lf 9076870068535266394278) (lf 8265060162915189489688) (lf 1117010363386036310))) (node (node (node (lf 1695903) (lf 118761215098892) (lf 1695903) (lf 1695903)) (lf 129207314784459) (lf 25233924214) (lf 100067638165556)) (node (node (lf 12819112095) (lf 127557845778480) (lf 12819112095) (lf 12819112095)) (lf 1761367) (lf 3522871) (lf 8486466144289054965814)) (node (lf 3020251173) (lf 8265145767599913156766) (lf 3187075) (lf 136354475212896)) (node (lf 136901614297269) (lf 131407411765419) (lf 98966515908636) (lf 1035953266137808996))) (node (node (node (lf 1482905) (lf 7674737329858134196246) (lf 1482905) (lf 1482905)) (lf 1704141) (lf 140204310388959) (lf 136351522422836)) (node (node (lf 88521223381137) (lf 127557308973136) (lf 88521223381137) (lf 88521223381137)) (lf 8191327264458147414166) (lf 3359063) (lf 126456320278586)) (node (lf 7449468967) (lf 1013431976446263456) (lf 12214255623) (lf 139654620758136)) (node (lf 102816283967642) (lf 131407411994831) (lf 9150503880653881835548) (lf 891795194289242120))) (node (node (node (lf 1253401) (lf 972874287273082912) (lf 1253401) (lf 1253401)) (lf 16040845519) (lf 3178761) (lf 9150548929844295155764)) (node (node (lf 56628540203047) (lf 999917877283504190) (lf 56628540203047) (lf 56628540203047)) (lf 1117015867454554264) (lf 3424613) (lf 128656551526476)) (node (lf 11879686289) (lf 15571132642) (lf 85772107743256) (lf 8265123246295321624660)) (node (lf 140200551866543) (lf 1666396739890462770) (lf 7822239236948668891180) (lf 15570763784)))) (node (node (node (node (lf 106507) (lf 909811792090447884) (lf 106507) (lf 106507)) (lf 5436399685) (lf 16712130791) (lf 8265060173910305767468)) (node (node (lf 2214830093) (lf 1044939578295173158) (lf 2214830093) (lf 2214830093)) (lf 5839151171) (lf 3227941) (lf 117659958689846)) (node (node (lf 90067113590792198824411146) (lf 1044949476315889738) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 69825364451415) (lf 3391859) (lf 139652339056726)) (node (lf 11437260579116744491030) (lf 9076870067985174806694) (lf 8265105198911463276568) (lf 9150593986731289870426))) (node (node (node (lf 3288473613) (lf 972874286601994262) (lf 3288473613) (lf 3288473613)) (lf 128657491853515) (lf 16711884985) (lf 9150404814656219037748)) (node (node (lf 14966579355) (lf 127556101013566) (lf 14966579355) (lf 14966579355)) (lf 12618104422856248573974) (lf 3309887) (lf 9150593966940080570422)) (node (lf 11812577450) (lf 1843297) (lf 3383707) (lf 15301738596)) (node (lf 12416622745) (lf 129207784521898) (lf 102265050841116) (lf 9371999957110039068772))) (node (node (node (lf 1745053) (lf 127557845565462) (lf 1745053) (lf 1745053)) (lf 6376005711) (lf 1148553160883421374) (lf 8412634130898297126964)) (node (node (lf 1008894837821505688) (lf 130857454469230) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9076798001593970114710) (lf 3391835) (lf 139650460008506)) (node (lf 12819243183) (lf 7181492323) (lf 14227767303) (lf 954875278705459276)) (node (lf 434221) (lf 1144045712696787118) (lf 9150611967044938924060) (lf 14495809544))) (node (node (node (lf 153933775577096) (lf 999900283084193824) (lf 153933775577096) (lf 153933775577096)) (lf 6510223437) (lf 3195149) (lf 981883682330198068)) (node (node (lf 10847144912193109417990) (lf 127556636950596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 52232909840411) (lf 3408231) (lf 117661971955796)) (node (lf 3959873587) (lf 13208400242012121219142) (lf 100065759117336) (lf 9150621005030519259220)) (node (lf 1144019321196232862) (lf 1859795) (lf 8633895976193365557292) (lf 936853181466918920)))) (node (node (node (node (lf 9887652997286160605194) (lf 127555160375308) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 180325276237892) (lf 17114783959) (lf 8412679162496524402732)) (node (node (lf 2214846487) (lf 127554489450534) (lf 2214846487) (lf 2214846487)) (lf 14698602707) (lf 3309863) (lf 126456051843126)) (node (node (lf 129205167038635) (lf 8781650092559614853200) (lf 129205167038635) (lf 129205167038635)) (lf 122610245099727) (lf 3252619) (lf 128657491050586)) (node (lf 11437512784544503480342) (lf 16712016101) (lf 1008889886931681304) (lf 1117012562409291866))) (node (node (node (lf 5436219409) (lf 118759605059606) (lf 5436219409) (lf 5436219409)) (lf 44535388921869) (lf 69826438225983) (lf 116560312827956)) (node (node (lf 8191210140627843104918) (lf 14497022020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 122610110881991) (lf 3391821) (lf 1116992771199991862)) (node (lf 1441965) (lf 123710025179297) (lf 3506559) (lf 15435956326)) (node (lf 1531963) (lf 62129856929871) (lf 119857237147676) (lf 1117019159479058534))) (node (node (node (lf 1237015) (lf 909828290133966874) (lf 1237015) (lf 1237015)) (lf 14027448519) (lf 17047683296) (lf 8265096207105371308084)) (node (node (lf 2617548835) (lf 127556100063294) (lf 2617548835) (lf 2617548835)) (lf 136904298930391) (lf 3277151) (lf 1116994970223247418)) (node (lf 16040452267) (lf 15772475619) (lf 15301640203) (lf 9150566957436944203852)) (node (lf 69823216705591) (lf 202317723713584) (lf 98967589650476) (lf 118758396182536))) (node (node (node (lf 14563942553) (lf 127554086797344) (lf 14563942553) (lf 14563942553)) (lf 62128917192721) (lf 3211535) (lf 8486529193584326639668)) (node (node (lf 12416589991) (lf 127557308121156) (lf 12416589991) (lf 12416589991)) (lf 1558297154224209946) (lf 3391851) (lf 126458065109076)) (node (lf 12550840499) (lf 128108608643239) (lf 119856968712216) (lf 1117009263874408532)) (node (lf 55531042021443) (lf 2023543) (lf 112161729380396) (lf 14496071688)))) (node (node (node (node (lf 1302673) (lf 104458168549388) (lf 1302673) (lf 1302673)) (lf 58829979607107) (lf 16577650871) (lf 9150566939844758159404)) (node (node (lf 4228112407) (lf 1044939578563608618) (lf 4228112407) (lf 4228112407)) (lf 186922681647172) (lf 3309873) (lf 139650191573046)) (node (lf 1417261) (lf 140202699612319) (lf 3449251) (lf 125359358771296)) (node (lf 9076653869361651925142) (lf 1630363545429098570) (lf 1116976278525575192) (lf 9150639026026098540640))) (node (node (node (lf 1812127763) (lf 891795194289618966) (lf 1812127763) (lf 1812127763)) (lf 13960323274) (lf 1720444884026638398) (lf 125356405981236)) (node (node (lf 53328528744465) (lf 118760544862278) (lf 53328528744465) (lf 53328528744465)) (lf 135804250415255) (lf 3391829) (lf 117660227125306)) (node (lf 4228259887) (lf 15101272273) (lf 11543085067) (lf 136355146301546)) (node (lf 102816351084699) (lf 61030076833839) (lf 128653330300956) (lf 9372063010803357253738))) (node (node (node (lf 84022336846697872777953286) (lf 999917874867585050) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 14966972619) (lf 3482023) (lf 9150539922645040398388)) (node (node (lf 55528894275619) (lf 1044943977952362558) (lf 55528894275619) (lf 55528894275619)) (lf 1117015867454570708) (lf 3440993) (lf 119860458373196)) (node (lf 62125695672337) (lf 195719848542244) (lf 917515) (lf 9150639015030982262860)) (node (lf 11732696719070832476190) (lf 974931) (lf 8412526040109193527340) (lf 108863999754248))) (node (node (node (lf 120407194837147) (lf 127555160375332) (lf 120407194837147) (lf 120407194837147)) (lf 114912791199888) (lf 3162391) (lf 9371981916323250487348)) (node (node (lf 12349472934) (lf 130857453862980) (lf 12349472934) (lf 12349472934)) (lf 122060489179290) (lf 3285391) (lf 139652204838996)) (node (lf 3557187621) (lf 127008828350631) (lf 128653061865496) (lf 1008923971792142422)) (node (lf 55531042086981) (lf 8121147447) (lf 123156845821996) (lf 127556905418760))))))
set_option maxRecDepth 524288 in
private def p17632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ea508c3e7141f131414d4a0d869a0d7a505c3ff130d282610d839e940f0a2414e4a058816257a4acc40b00ba0aac4ac829c9407086c1d2446387fe280a0c9c4630325280e0c98525884e118e2318524940313144ffc523125527f618482f493f713c429949f9866e0cb222cc00901ae11624fbc9d1046111e60a280a108f127d606b80e093e7100421d49f1807227be053802a93db00e44f5c0a9005527a645b82151189279e132820c8a5b14b428c4935926a10924f2c297136d0d861a6836092f30f5c24cc45f0a410f8628d8197897e0a720c7c18f07c2065a03dc09d007e01ea11bc155005504ee20e83f4821f04ec0b08499021d058e11b812d003625e40b149e3856e2786131820c93bf0e844eec1d5021207024edc4d50a6e134c27d83b5073e0f7421c446983de06ec23449d9850e0a724eac28713a9275e270853693ab261414e84c10a65274e1fc898693a30a5c17e49cf876a10ea4e6c15503e1272e14a82a493930d744e3c4e309f112e625c84c1054527161f88368938712fc272835d07c60a6a4e0c117038d0e8e1da83a2937f0d541d549bd844e0bea4ddc4bf061626e626e8330936f020417e49b58512259e4b384d09367146c21349b184ea0cd24d7c269066126b614a82fa9357005400983a29353032c062802a934f045c1d649a5822e07024d1c1770381268600a8013132d267e28e84f88897112c0e1499d9316266e26889998a3a109a4cbc34d0749265614482f89327105c227450f815200ec287499186ae0eaa493c3170a5f0a5c17d408581560212285c0230042142c1ab83ce8a570ad417d4073815601cc0304529852e0c4c17d4527814e034a1c0c37d07020fd228fc2570411145e14982a48a2b13c426882f28a270a24179451182ea0612286c33b01a502ce0598060891705440b44489891603821b1c35506c511a60f781f102f2071a061c45f0911030605880c0814b11a40614095811a0254052450b82b60f4224dc0b100c11136226815b03e1121e26583e68887056c22181f088db13841984017805e04b400b446b805e121c24d813d025a058200bc00f002d050e007846c82230024235400d82860442002c005001901ee008807a81d30024074401b801e006a076c00901d903be00480ee844300541104019801e0062280c273047513fe49385c089e3147c28844e78a3e13c2264c51f0991129628f84a48903147c24044e38a3e139a25bc52b096d123e28b848e88b3149c22c44e189c6138226ac4e309a9132e27184ca898b138c26244b389c612ca27dc50b09f513ce28584f28977142c25d44e98a1613a222dc52f08b513d629784f489db14bc27644d989b2140226bc4ff09ad000e2948002891b14a424643e78a2a0f9a244c51307cd116e28683e68007116c001445988b2000a052c031000a0292060c15b09110296060800c80e301c40528060928704fc01981608933250c24c44af80760a02195c32b065a0a5c18044ab89b212ba24ac4950a2e12aa30ac30b0c2903ae00480ea88f7072c2d7401d88f600724c7c03d04ae00aa4bec03d0a1f0964015446d88da006a277c36f00be13ba25ac5290969125e0a5802a8003062c000446b92fa03aa02fc52b0a1e0f9a000c00508d6136424b80e90002017a235c00508d60032256c4ff095911fe001801d08fe116a4c6c029050111b6236801c88ef11dc00e40c188d203024c5c28d060a0bd2087c013021d26260e486c8930f0a244ba446188c21312267c52b099d147628f851c88fb11f400e44bf8a5612fa4c2c403061610f2296c52f0a5a25b2244c25b00550666058819900c111d628b849488d3122428b8468868300ec1a080d288df14a423741118026002406d89850222124c294849888db11d4293846c88f311e400e498581b603aa00bc01702c225e623789438a52127224fc2550055117622e849e890b13fc242449192860582243c527092111fe294847688cf00cc060801d12f2121a02fc05f001a11fc2938466930700cc4bd4981928a0b3a4bfc53109ef14ac27b497d892e007422e847c92f7058400e849b12f3149c23a45098a6a0f5c22fc45f0a1124c6134823e83db0fe449841eb83da00940f544a784ea252a231c463094d25de13a833092eb0a744b9c4c5084e1186230852288cb11942964971817a0cca4b7c3fb084525b61fc843c894314ac250446588ca1464213496b880e080c154496987f2109a4b3c4c105392596202843c894714bc2514963866212fc29584dc92c30f940c9495f80ba064a288c51107cd130628f84c089071184241495d897a133629784cc92b70aa44acc4bd098f14bc2634957823607124aac1570235254e205805d0555054e0a9811a92a3089c11f494f88720f544a6c52d0a5e140a4a5c42306620a0e28e851f09bd09f613e802305052526143829a928f208c09688a2928b097411849438922149c24d494182ee061249fc25d041124f612e820692770fa41f782c88653103c21940d58f46105c3c040cf81aa007c06742cd84b20a02163c2cd07d60b1a192c329004e0c9249cc257040d24de212835f126b146c272c52b09c924ce10d82f89263109421d8519125f14bc296492d87fa109a495c3ff084d24a62e081cd0d95249e0e98606924b054c07a4923860a0a34179491f84de247a490c27104ea1d6248fc203042d) (ReplayFast.packedGroup 6 0xcb24acc30b12b11ace10383888d070fe41ff83fb0d6519b634183090cd92b364c5830515990bde10d826f05ed2d761a783b307412a3e1ff83fd0c5119ce3228b5d0c4d0bde1988a8f05ed198e3318673060a19a248bc3b5122e198e18583090cc52da626786430c6a24cc31d4b5f96822d7c03e8062864f008c1934b6787fe0ff43474b6592ae2d8e0108b6181a6024a56acad504892d7e0bc81e508322cbc0d14b5d87fe129a521c3b51485276e10d89da8d6b1ad42134b5b869e0ef44ef89f296b30ed41ea4b57935e08fa236c30b08da290a30ec1cf0c392d56185870096a70fcc0e04b5192f225a25a7c1d503592d3614982d305492d2e1dd83d49693009405a8956968f276c3034b45861e10e25a1c1cf0bfd06b620981790382070c0a9807d03590ca61ca8328968305e40f281c2967f042459ec17903ca070259dc39708652ce61018a48966f1344264895285530aa459ac4c909a11ad61fc83ff0d690c1e05f8307028225ea599c091010d2b461848ad0835b068c52e81ad00c52cc618783090f012cbe0a981c0965b071c0e1815502352cae13783309653073c3014b2782f228b2592c3f1038116a652685a89647106c1fa4a37806628da590c92f12c92ab6556896c92ff0ef457a897f13e52c7e0f881c0926b24d45144b1d83fa283e5158a0f09d52c6e143877c95db2bb457bc1d115ed2bb657685a696330ef42008438962f05b44354b1583fe270a578c0f315e10d7e1a689690a36139427b835f024e265a589c1cf0c112c460e785fc961f1924586c1cf0c152c2e0b581c695d32ba42754b0784062c1c2134b0989da1462583c52109e60dba582c34b07f624da54bc16d0812116a265c4e109961314201828706162a5a581c08105fa2c061f7836895ff05e420e81a095fb24fc1624afb8c12073c3234af9839e180257bc1cf0b4516960e785a495eb0d3c1de839e95e7073c2fc4af1883a2972577c1cf0c092bb60e985d695d7074431e4ae9898a0a8a573c25504552b960ff894895c7106c1c24ae184ba08aa56fc289050e1dea56ec255054a0a541184adb882e0fd256cc25505012b5e20d838e95ab08c412a824694e729cc2dd4ad3804e07c2568c30b0ef5138e27c84e314512b3e210845683df055405681ee959b133c4dc4acb83921b32564c28907c30f842144ac78c6e2b160e486bc8d830724360418182da060252dc34d14b60e92561c3dd08452ae60f28ab8958300ec0494abf89aa14dc21c4abd88360b1255dc34f07f621aa55cc419089d2ade26284ea956b10541c7465d8caa197432d4ab19562191a53ccaa114f214ca0cfc19f156702ac0434ab183a2170a54dca9b0c89197632e8660955f146c2144a9995321922556c1d500f2070a555c39706d50e464da8a1a871b0e441c64aa980f20754278816b03852a9e27b8aa58a0a0f52551c27507a92a8620083bb0871197632e89db0cad2a7e13a83da94d729ac3214a9d8e7a0eec39a4a9b83a2170254cc1d10b8919f61da83bd0cf9286e1448a1a952f0a6c154820f06612576144899512ba0a6a54ac1fd1527270c28d4a9183a216aa4f4c9e90fc52a3e26684da951b25cc1514a8b869a24da500ca0113b12a2601280d285070a0c214477187661dc2543c20306dd2a161da8220950725cc4ec4a8192d2108c1fe866894ff07f44a44a7d87260d9253dc3b503d929e628e896894ef0eec4f94a7583a216e2536c51b12d1271e4e3835e949f29b45274a73817a15ea538c63703a216ca369c1c90da529be0b3813694db07440e485ae94d707442df4a6982ae0f3a527c5a7039a18c2524c401149111e60048478948f0ff4527409784d2025a4fcca47120d276e1da89da93e3053c4f8424b815227e20f9c24b03e5113605a844c803700b400d4a6781020bfa532c08105fa0fcc0e34a6384e60cc2530c1c90a9524b60e7853e88c32764230892c94bf02042324a5d82f206724cdc99b1245296e4cf842694b305dc0e14a57882e0a5c18c82c494ab0c644e84a53839215b2528c6bd039a16ca527c287055929360e881d30bc5025e10980968a5b2014296890688cb0a5417e422187f211920f9c1f3046a08821e6c37904c90f2e1e58029079923be08b8130807f004401f809d08fd1f26144829a88cb119421c409791de08544814001813e0002002c09700620012052c20f0f91001603480a50009292e096801a81d3035c0744a4987760dba523c21111f114b61098912893b14b44b4448d891a1272522c081146921ae211845b0a310e361a98364800305140004389871a0fa41c44833906601a443548b5842222d2521c3f90871290611383aa946f035c51b47df90c61f7a458c34b06b9016602d805908fd218e1098215116120ae41587cf00d2218a437c06910dd10f621e846d88da14da51fc9c5030928f651189b89477101c243896a94730a1c4b58331098e136a4acc28712b128de09e8110946b05e40e14a3381ae051c075426584ca0822518c3c706ae0e12493c223124d28be27d84d2945b0a4c20f83f4945707f4514c34d06b9289e14b82fb127e0b3a512c1fb06b9276e18489db07c60f7c1cf897f0871276e18489db1435288e0fe89c29443089c1224a1f844a090a50ec247067e0a924e4c34d13920e7a50dc30905e528661d9834f073d285e2718506942b09c41ea4a13925e)) (q (ReplayFast.packedGroup 6 0x133c02f89fd02d601e45964477839e190a1e0cb4d15010d86028810b0cb60d841848a3d07810f761a683d7024604ac4e38b80878305dc37c83b507ba2a8a1b0c7170de207ce1da8b7a835b06cc219410b88a2196c38e8741161e014450786fe80f70bdc085872f02160bdc32d845100f601e439981ad00862b4430083c10e2506b63998ad10e0a06b4389410b80f601e432d810b008607cc1b0843f96fa19121b0c09d087e17ec2fe83610c0910fe04e826d0783073c31c864306c3100c4c583b5157d09b60e7863a83e70f04085c07b00f2196c21f810b0b1a17ec30381ad0bf9042e21f807b00f2196c136809d039e042c0f981ad0c7109b604e870b0e321604146898b09a21354264853712a626145a7869a83e7027408581ad16ea014437741ad88060a344c584d109aa132429b8985087207541da81ad0d32254c2bf410b813a154438087170aee154c201834d076a10e4298853709ca13dc2708b81073e0ccc1988127021602ec05f826d06c211dc25a81f2887f01ec03c84510cb61c74387874504ea2b3203dc43f00f6010c5b6443f8c42114432d807b090a129421f81d5038605ac04e81cf0bca17ec30385fd0c0a10142f5443f88a2196c03d8485087e12922c6c3090c2910fe5be8aef013a0d341da843f0a6214cc27b8b810212071c0b581cf0bca17ec2fe8405051a13c2252c6210086198c25281d5038605ac2c6863b0c86189c32286390bd70d34326828d13f512960218663094a190a2c6c403080a18a2252c34d0c76189c3228639080a25941da828d0a6213dc02f85eb1701121603d83c180862e0a0abc17716d101ee03d81d512ae00840128b6080f701ec5c2865b165a05e40b58b7d013a2bbc1da843f0a6612940e785e50bf615ac202895e82730c24185858c813b0c245aa407b970a2cb40bb84510cb60c9403d81d5038a255c0ab802100520a0448b864280f7196c2288b2d02ee198c5c2817900ca0c9404581b70c862e245c3884d11ce217c325800700f602740ad8011004200a409c84851236034c14083c110f2244401a801c9713013c1704b878c860c94012801f004e0a041e789178c8a09d448b4b85965a05dc5c1c451161d2e061a683a08cb711440408b810cb6279414b831704560c0232dc0810cb62daa5c0c08108a22e044f2831b165a05e45b1c64b00822d8a5c0c08108a2196c5c04b6b810226dc1808b4916d52e060408301136e088c5a4832c96ff07f43e44b7d839e181a51ec27514792dee13a8a2315492de6321863b0c7e18dc507c1fd0512283a585cb0b0de12cd659a82aa932b26545bbca2f073d2dd614489b505e92db617b8b6995f218fa5a3cb110c752cde577864296171a342ba86ef16070a341828b37131508ee138823a95e7101c50dc287142112760408b2c85ef127455582f6893b12744ffc0810c3d277e4ea870c939b086450c499d87fa267224ec49d009a114417b49bb94161a4a4dcc1d50212268a4cccb35124524c610c893092e705dc0d8818492c70ed45a8495580f227f2340c30907f22664268853313fa25b403c81d514b1187e0bb8b2c893b2b5430f849d009a18d230fc04f093a013430f467f9376252230fc63d0c76187c31b449d82fa1272338c9630f91127617b8451093919b6146830512a5127624e866d010219fa336cb43039e2c3457785fd15aa17dc10d8b468cd709cc1ec465d835610ca32bc1c7139a070a310c179165913b62768502893b0e5c17b43dd8a0a140c27b892f087210fc1ee89de85ef013c17b8081093a188432b845714aa18dc32e83030c8a18d413983310c7213740cbc287032d197604082fd0cb70fcc59646578c4218f2326c3b5080a10e2310c6211625192e0f889568c5b097c115462185ee0204027862114aa2bcc0e784610bf518ae0fc89488c430bdc581830316862c341fc81cf0c23129c303460f86062792306c26906060cc22f5c10916150bde24e85eb009e0bdc306860f0ca6197c33886190d01183e2f5849d009e0bdc30686110c7618d414481f90c1e1f2410d84c513fe18b230fc28903f209bc30787c9043612fc33689b88c2317ac02786368c1b193431586750cae192c33545eb85ee12745b685eb039e183430f86250c22186614486188c1f07e4137860e8c1b073c310860d0bd219561ff81f9151918860e785f70c960a242f7861983f209bc10d860f853608ec25d84c28bd7073c310860f0bd61864325c1f907fe25cc3e4439183f21f2217bc49d0722013c32e8b41167a01e44aa830305ee18f431d828916d2137419882750c890bde32586550cb60bdc32b465d8722127432e863d0c762dd426886490c8618d410d8a1a96eb13043e481f90c691976027864b0caa196c10d865c92ab255455c4b59851224ca4aec27316b10e4624e8391168201e45b681cf15de17dc2fe821b03f225725b9c1f90dbd19fe33f836482770d4c09d4391893a2db458681cf16862bbc2fb85fd04360e424fec28913f92dc618c89e4893b115c24e8b6f14aa2b525b7c08115a92db60278af295032bcc31b4495892a07724e2c309129d19fe1f88b2c893b2b540408b03093a19a622289c50385127656a8b0301022d24196822306020fcc0e383eb04c6099c1f78153071e0a14014895703aa0c0c5b686471502127428c867f0cd2131c4b54b6d962612745864b6b84be) (ReplayFast.packedGroup 6 0x73c022834d07fe06a4213851b09ee18440bc83ed07e60c0c17682eb073e0ec44c981e9037601844c0885683cf05dc0f385d70c92049c32241e782ee175c0bb863b02f205dc313834d02f205dc0b583ff1256146c27b805f0ce60d3418182ed05d60e7c4cb83b10246264c0f381bb09d6214a1f0c28b07ce0aac0bc83e1088a11642fc4445839e0f8614583e7055605e40bb844507c21762222c28b07ce05dc01f82ab02d609b41a68b0f07f218dc14481fd14210f9e0278476863f1114145817702f20aac18f83e709962a3c1a6816b04da18e4146886a899715a42ee43e787ce111618f82ab069a0a2c0bc8177168e073c2a943e7807e0c7c155834d051605e40bb816b0c6e2c3c1f08a8f04da0a2431c84cb07cd0c7e14583f316d60a2c23b83f3010226dc022831f088a2d921afc3b504ea253a155c07b16260a2c0bb858c85170a2c1af8b4285170a2c1af84a4851701441af872306be12940c282ab05160d7c2ed42ab85160aac2ea83f906be15043b345db834a26ec37945d587f202040e181c703aa04242f6428b86be01ec33a805105150d7e1af85eb0bc20aac1fc81cf130e013c2fc42ab809e0aaa2a9c5fb051a06a42f24127876a049a17ac2890a361464267892f155a0bd21afc35f0c86013c2f0835f055629b42a986368ad3176c2ea8305051a24ac28c84c712a601142b445ef827e00dc4bd45ed884e146c28c84f7125e265c4b6821906060bfa2f5c35f093a2d1a2f0c07b06be2c4c2c6c07b0c8d0d7e028828b05560d7c10f86810e2e15461fc85418b1a108a10fc3f90102070c0ea84270a36146425f892f053a087c4b6435f8df2150414582ab07f21bc418485f908460d7c2918219043613845ab86da8a830a2c155803f0df202044a081c702120fe42a08b49034a195a2a0c08105fe086452d42ab851600fc2a08b0f0dfe0aac2a8871c8bbf24ac2c6c51b0aa71394515455194161a7a2a0c03f161e00fc37f82ab0102071c084828b007e195c5a489b705fe0a1410c829d0986131427d8523132e1ad229bc16d080a13c223bc081007e0fcc0bc8b6b136e0c6c5b1428b80f62bec03d872705560a2a199c30906650aae0d28940851701ec01f82ab0d3a0a2c23b8a5900f21d1c38d89b513f911de14581d50e8e1c6c5038309164212f2145c1770102296432b81d5169227944ef8746843f0c0c14289b6843b0bdc38f403f843e00fc17b86f5051611dc17b821d0bda24ac28d84bf0a6e281c30d453796e2276430b428b843e0bdc01f86f50516073c31f428b85ee087434a83ff0516261c389428b96e209de5418704843b079420c821c843f00fc02cc2f700f61cc201fc059094a09dc10f803f00b20a2c4d1810914b201e45b884170e461c441448536851707945b889bb0e2109de02c86f2843f17ac02cc03f16e2087c02c82770516150420b8551082e18142fe84590512154a2a8c5dd0bc20a242a885d50aa72d0459e8079021214de29b8aae8aa30d341ff892b0a36017c0b581c3038201e408485368a830794244c3e108b318142fe85e5069a0a240d443e18bba282c2ea41f7876207da145c1cf043e00fc5b8805905ee2de213bc03f0b1a087a0fbc303132501662c6805916e22b242fe40dd8852148c241806a80b3163402c827715922dc438b81270762264c1818a3c80b301640f281d516e207dc06e85ee83ef2b240be85e90a820ffc4958a8b0a3224d425181f707c20f94145819108b2035c244405980b209de5b88ac90e3101660f28b7100b2079434c80dd87fe2a54211405983aa2b2409383b9076e154c2a8869107fe108c545851b0a42146406e812b097e270c22f84a312820f6c0d781f704ee15dc14e805912c1163603d873f16e20f76507871a843f087c540412787ba141427284f7141a049c5c044b389c62e0210fc2ab007e105c10f84b28a6f133c27b82f51702133618183b1089d12ce2fc868d07fe24ac290845f0df616340958a9e855701ec37e421f83ca08760d284b283530ffc58b403f899a129430e85370c2a133401f81e508322d7c0d484b2807f00fc0e785fb07fa177a01fc5d70a86190c3228a8f0c7218ec143830513362a2c211821d043e049c06e812b0a36148428c84cf09ee117c26382f517020f6c15583b904ee00fa30ec5370c2a13340408b410c3a073c2fd86050bca0ff4143834d162d18760408b410c862a3c31c834d050e108c28d805f02d6127230ac4cd00f62bea29bca81099b133429b861508c21c0a30ac4cd0bd701ec39345378de61336021853713fe01ec5af861f00f2133434e8691133a1a3a266c4cd07fe177a266c71b0b061c341828289081613322efc4270a3612fc4ec829d05121c0229bc0430a6d163654586f88a6f2d7c4ff861f00f22c2a275c1690072024a266c05d0999135e205816d07cd133659a82f4896b284c2814311803a135c18844b382f22cbc52e44a5968618f203dc4a500f62d0a252c07b12e618f2242c4b309d50f0630e866e80f70bdc03d872f05ee01ec1e08b6888ef2be42ef43c180f60bdc228865b00a21ccc38986f506c30c2413a81f383e60cc203dc07b12e610fa199c33303e71374085c4bf140d01ee085807b0cb607cc2fe8605069a2d342fc8485140e179425e8179099a255459641f386c211dc03d810b06c207cc1e0448585120c24202864d0a62))) (q (q (ReplayFast.packedGroup 6 0x282e1cc88ca929324f41c747bb807a0a023dac7b50f75205e0ff8ae9102d19ce4a48673042d27fe1a58a24913f0a341828a3a8b5f09cc1ed40318b5e17140eb85aa800300c4000400d911e003444f49a383a216c24b8c16502ce00aa4a3c9710e4523b615c808513a11e664d187328d570ffc1fc86aa8d73087420586b88a1b17543cc40a98152143245ec03d13f1092e131824a8c63047c318448b807a122a33ac2610ce9058e1498946805f00bc0b147f7939601523dbc7f70f6e23b23efc7df117925c62bf80bd0b7d256e0ff895a85070a0c4b8451d9656137426f84e50a3a2b0c51242f3866224c417949fd952610a24d6c31914ae2b844d6491f82ba09a41ed4485890a247a4fdc34b15ca2adc40b4979885e10b448e494d861610f2438c05d01b91fee5118aae835b0e5c0d6435d86ba29fa0cfc419168205e40f2819e8f8325e421247bf841e1efa21dc43b129a0f621aecab706b91efe1a5836e8f6f1fec48047b58f6a1edc1de87bc8f6b0ed41dd87b48f771eec3e083b30f7d197632e87da907b21c441e80690fd127e612d828093df0c6c03f49eb878a2642155c3b5055628a225ac4b507a90e7e1dd8766834f069c2884059843601641cf45f5839217d20b7c16f00bd277e18c89d3852e26f24e3c2b901551d3e0fe81fb0e9d1f0e03487c288f711ec2d145ff83a617fa4ddc3b517011e8e2ea87a2936f09cc1ea481783fe0d7240ac3df0539204e12f89ea824b049440b8813024220523fdc7f7042a1fea3b3c34b0ecd217e42f886c913b0ecc1ea487f843209120c9c1d702de01740c943af822e0eba43ec0a3166506761f883e90339056e0ad89ee825315bc2c281d70ae10496092889d025221fa092c12d024a21f24dac93f07550d561aa836893670dfc1c183f490030d5c1d3838684970adc12547f790021fdc10988f49003083c10888008c63264c0e5863093471a540eb86c485770aec15983f4933b17942f981d70c15266e2b681d10acd17662ec87468d6324ac3584831851a20c24c9c1cf039217ca4c2ca530ae120ce41987dc9303071c05681c092cf0a244b382f292e7084c10787f892db0a4c591496184e60cd2434c03704a520c610d8b7705e50e161f683f10709197643480691061104e209865c92bf0ff449a4591826e0d0601e824680ef091c1228add04aa08c41238a5f0102024c03b80a9068103b606b80ec892b0ec44d3401988de006209cc1390b221662077c14503161254077462182ba18824adc9c31365255610a88a292a7089c533432d815e0cb2114c2970451251e16882a492372524143895a922f0ed41d048cd834a144243cc3bb0802253a437c25704190f961f282ac90d712641ed485f8fc601a441b482f8fb201a44174857807a09fa429c01f004e09fa129c0d90242043a128c25304a20cc2426c35314f90f0e12983c29083001c0048194907f089c180483982ba0f6a3e2c3f307da0b223c7c27103f61d9e1ea8a1706b917be12780a10bdd1b3e1aa8a7c8d6b00dc127897a8c4313ec31046b3954e0e7a341c3190a5d1a0608c8113007d19d61d38a688ce712fc258466f86ae269a225c3ed07d6020422589b681cf039c1b84663907221bc3f2465b84320eaa328c3a70455192e10888f685eb0c2417a449989321092314c3f107d20682292c16d0a4a0652310cb810c3f0424098461d934e045c592461b805e292a30bc22305f518560128027079d18464fc88048bdb008454445d5966217543c740a7814e195a2f5c31313a10cb605a81c284b30964196445988b21aca2f0c14b02a20eb2055c0ab00c51776055806082ab055408e40b18342067405880628bb7098c10442bf919210dc46641e783ce2c6c3b4407f80fe0bf20c9c3f9032625a215ac2bf056a0fd22ecc6cd03ae1a722eac30b0ef9165636781c90c91164e0648346827304e42c9830f0b1d16462ca858d860a16422b4c6bd03ae1a3210ec3f90439034e011802701a501de03b809289d709bc27545538c4e075c318455184de1942275c1f911e9132e08b813489130a041234477876a253a22cc41b070d0b2e42087c5042620fa162c2cb01660b12222c6990afe017438443e7869a28921f0c21100d901ee027807a874b04241d243dd81020c021d2c21907490c7e010801f03e10a2e1a6839e83d31a0c211407b80f605dc0f48b3684db017441b41e9851601ec0bc817702d607a418f848904da0a240e7834d0c4e0ffc4354127829e07c203dc1e9093a0a2c03d81270e8a154439e4127824e1d0419eca9512d1049e093860b13a617f2093c127141e1c72145c6f900f617e437d81270dfd07a614581e902ee2bea18fc3f3007e02044db82f7867a024a176c3b3150d0bae18989e4851707a414542ab89ca2a92145c73f0dfa12741ee421f928e221210ec403080a1aa20f4c455007d079e144828d0ec9055e13d8279005501ee229803e80b328bc499403f80f6087403d82f702ae01ec17b8b6900a200fc02c807b05ee079c5b486f50e661a0438941e7807e016403d82f70dea087c399403f85ee01ec57c807b05ee18fc028803e80b3016403dc1e700f62d0a0f3c07b051605dc31e407b80f62bbc145807b02ee190a0ddc3b9130501ee18f82ab051605e40bb807b07ce0f8402281b503ce06ec58881cf161a0c245428606837705e40e785e51622) (ReplayFast.packedGroup 6 0x37403680df0132002c08880ff04d620e2047c05700aa015c576805708420db44268a6b0852146c27281a914a60f9c047899f05ca272c56a408f88521484426808e835310a428d84e50a3207445b385b50a7614f42dd85ab0ace0d34506816d000606a2047c64514a6114c1e48a9880af015c42680430656012c3558a51051e15041ef8b1c80af233402b808f037600fc4c983ff00ae023c0dd803f04ee014454485410c0906ee02b88df119a014c4dc83ff146e150449d4057811e233442680570e3e213434a892b0a461384290845f07fe1cb42aa8557023e1cbc13a83b7094e0f541ed8335013606ea02bc057011e2abc2728a230df20f9c47e86da80af014402b85710d562134147808f119a17cc364892b07fe146c290852309ee13844d0823d9252075e22f811f04ea0edc253862107b60cd404d83b9006602f429d897a811f015c02988cd109a023c34a872f07fe24ac28c892f08a61e0a047c8cd011e146c211896907fe0686229869e811f288c37c86fb08a6075a02bc08f009a08f40298177109a106c214851b0a4612fc24181a10e3e16ec2bd86f5053a0a1402b83f48343013411e84290a36148c24184e109ca014c51181a080af108414180bd00ad068637986f90b6615d4514806b817a068202bc30300d6015c434423d919a2134210808f00a61ff411e86950dea1954371423d8852146c25f8421011e213446680530ffa114c11e83df07f20ffc14e86a48ffb114c3fe4a4b8ace074c2b549b98b56074c2f245ff8bfe16e2481c5fb03a616d2364c687039a16aa2b8c567039a15c22f9c5b9039a1b0a047c04d011d068619a821500dd023e214851b097e2334426808f00a603ac0d089d90b661bcc3468575017a21c20d0ca230ddd023e04781a104ee17cc20e817501e6069405845f38be618164268a668be72d9c211851b132611ec1a680510be6072c35e81970d7d17ce2fc85fb120617ca13bc60503961b220d0c1a1011e292c42689b900f62d9c13b86f4949701444dcc84d011e237c52d84ff03422d9c21189b908a6171251bc5f903a616ca0d0c177083a03cc0d28a5d0342078c031493b909a296a47dc1fb126916c62d881d30bed237e30281d30b7d228e3b5895b14a11dae35d81cd0b611aae36481cd0b7d023e047818e83af1bfc0eb868c896f0f9c36d408f88a6014c426804d011d08f6212823d096e1d3c49a423d847a1cf225bc9b90dfe23cc376423d884a1cb4373895b1495023e46686ab084a146c11e8569011d08f63b58a230df5023e212852108be146c25b808f047a1b8c50a83b50e6508f621289b9126a07ec376408f8e5a15fc37384450b7e09c40fd823d011e0372434c2e712751ff620d817708ae2b5414b83130bd60fd42ee893b0fe70cfc1234569826e091c0ae87fc88ff260458f41f591be1fcc10888d6831f04d409b8165023905ce47a88a307a623ea003c033141a28a44d08a3703ea06440c7817102e6001c23f42918ad21bfa001c2910005075e1ff84230a42117c28d84f715160d3453d83b512c6245c0eb886894971be44dc86fe87cb01741f28a048f071e64525435196521902147ca690d8903ae38289d90de9000e251805d140a065406b814501d6124c0018351051e116a3b5c76b08c21e0a236c3b508d91ea61da87a8953f19040e885bc952b096c1e74a9381062a4c17f83f306592a4e04183008d4f0fec35349d18c0616f2042c29713a20bec0428ae1058d2a3e2eb807b16d1264e34381cb0bc918c601f85d7932618c42eb45c58b8a074c3054a898bf2072c35e46a787fa0ffc3534a87884e146c25081810d29164e18182690b2503c6078810494cf299c3004a85804605a2541c17916b529fe27b891694fb17f40e985b68a2f0b5428b40d18046009c0684a6d8c821b1e0e486c694d307342dd4a6783961b12301c1d30c05297e14982ce93df0a5c4f74385852a0fd2100c201070911ee23d81d3039a17ca0f0c1e103c600aa52dc5bb03a6180252cc1c90d7d295e36581c90c89294e52985ba947b28f43624a5383a218fa525c72d139e1cca51ec1c90c7d26e628c892f0a3613dc4dd89b9139d21a643483d4941f0c4c50743c9876a18821e3c3c7079200aa518c3c7146209744c8494992922642057c179015e070a51dcab3034512b625681de945f230c463820f1175252e05d891f817e25ea433c91f048d20be4178866846b08d44a54a2781022d0250bc981010d284e08489a382ba04ca310c45f0c420f5a47ec247048a04dc01e8ad891e72c54557485b91fa23cc177885a875f045c59283ae87530ea40e3497387e60f72195c1af1281099e133832a819b27442ee8a268147028c04880cc9127084444942ed869e0bb2481c28702dd016e02d80a108c50d760fe834b06b9200e1fd83b30f811ff6134886a8887045c4e081c507e205e405a8443134d192e14a8086812f025c401864b1205025e04b89730ff906b616d841103590ede1db826b07a908a612e82291279203e0078015101d1aae1fe86aa92df075c3654815897e2052090c4250a3613dc3e081210741094e1fd83b312de20b458287c10a42094c22f803707a909861d78261134d267e4d186348eb7114c172465184c219423a6c74d03fa1d6a4a8c01f004e0a02306c9510c1a26f2416c96f133e2d72004c007001220b2507c2970591)) (q (ReplayFast.packedGroup 6 0x36e02d806b0017002c313406b823e016c2b785470a921a6c21485210a32117c497806b034201b61da896314f6290c2f783d480d710a429184e10a42117c349869b0a92151c08f806d11fa1a2a02dc06b00b6237c03583ff00b616fc0e886430e7a000c06d80fe821b06ec1b540ff8846148c270872d01fe058c39189471361016e035873d0aba156c1ff84230a3224bc290845f0a3612fc00182a700b62cdc02b80510e6a1be40c0832f08a61d0454e8a7715422d2c5a881d903b600dc1278a070621016e026805a81ff1be44ad85690dcd016e035873d07fe108c290845f0c86016c396884d026e057443583d704ea2a7439184530e81016e03583ff0006016c37c898712b61c5c37389ef124e03664b8813680b701ac2bf800302c626240b68723023e1cf42ae855b07fe108c29184e10a42117c210845716e2129c13a871700b60f6c19a830707a901b65318273136e258404d83db04a2050448f406b80d60ffc211852108be13cc07f805700da0ffc23d84ff13a206dc44e8803076600dc06c406b80d603fc06dc0db06d5041636d821b0de103fe0368aed00da01ac426817e80db013403640f182ee0bac503871516b61c7206dc13701fa28fa03bc275113901b603583ff00da01dc21081b508461464497852108be13cc001843f0bae2c3c0db83b512c629ec52183d502ba0754181803701b20d441c9841b01e2233c4ab83cf0bba0414102815316a60b3a06cc34f105a0dc406d80d880ef114c06e806d87fe108c28c892f0a3613dc25f806b0006213409b815d009e01b403b810d0c8a1cdc3a281c901fe2c6430786ca821b04444b1873a81ff261c38c407787fe01b403b8b71151a281c14e8b7307c6037a03bca57022229b2036c6fb02221bda035c06b00ee01ac03686010e5e2a3c02b872b105a048c40140ef821a20b203bc06d14b501ae035806d000601dc02b872b02221cba03bc3ff0846146c27b84bf14a6281c51e8713053a279414b83dd07c6037c316406d8bbe01ae035806d00ae0ffc37a86f70846146c29084e509e6117c51480ef0df501ae036806b00ae014452d83ff0846146c272852109e6117c51481a913a101ae1ff84230a42117c279805702fa000c035872b01fe0b44229873307961cbc1dd8077111103fe1ff842300a2148c270871f01fe0cd413a872e80d7000c211851b02c6014427b89a10a461384290806b0be608f42b8406b8006015c0b18051036e01ac2be82530b0101ae211851b09ca28a4290845f09e601ac39280ef0e4101ae211851b09ca28a427b89a10a461384241852103ae01ac2e0406d80da2a3c576406d80da0ffc211851b09ee139437a834d01be12da136c3e7133d01b6027899b023e0ffc211806d133e15a454d410f84221f9a036c52309c2148422f851b09ca0f9c2ab85550e5e0edc50a8271076a0ee41ed873308a61c7c4a589608007043c214851b000601b20ddc0fd026d06261a680de829b053407a416187661882087cb670006108c28d84bf021e1a344ec868e821f000c2108b670846146c17184e5021e015c0da88cb072605840dd86ef14561c120b0c575145615ea087c00308422d9c211851b05c6148422f84f309ca043c377870714560d3c0b0817d0e1622741d9807706de084c3e741618c72073c13685fa821f000c5b384230a32131c29084f3021e15d42be8287069e2aec10183730312291a087c00316ce108c28c851b0a46120c263852109e612fc02e80e3050e291c1f0829e81c71bdc04786fa81b3048c0874077869e01dc41683b31006227406c8121006e058424680e284bb15b40e7856a830300fc13b40e78c7201fe0e885b480ef0d3c1df80e6800701dc00186a708461484279807f03021a3c047869a830301dc34c407f80ee000c34b407780ee060400186a704ba01441a8828308461484279807e850717ec0e7863880ff023c21f40778842000c35384230302097402881b50a32131c29084f3032a05b403b8abb050a09b40478203051a160438c805d055e0c0c17d807f127a018c41a426d82221c2a03bc0030d4e108c29084f303020974028819508be1cdc36380770dca09c41ed826b82ba04da12ec6a70846146426384a3084215fc22287090e6a080c1f282ad055e0a141f1828d06062c1c38b843705f601fc3a0893d00c61d6c42441e385ca06ee032826c832b18e4320808f0c8906060ca81810376000c35384230a4213cc3018903011e13fa0ddc18111be000c35384230a4213cc2de85b5011e17020d4c0ef09fd065646f818180a6000c535817f95362a7c088c82d1426200a07fca730e3d03be1d987bf11390396106825d10de08fa06ec63115d902be0f180ae81530ff435c403b807602a206bc011101d026604f80ee811f101c176406d8df2065c384400b839e1792001c84d01ba015c214852108be023c1b680ff16ce000c2bd87050d2a1cbc1db805d0aae10a429184830a32128c543817f10e22814292806d0132051406b800b0221000e5b3851b09ee139428c834d141a0f9c4d080e502fe037c02f868b0ae61b742a6800281ff18fc214851b09ee13941a683e701ca037c31a40e580f6175a06fc135074a091206ec84d00ae190c2148519094610840da836d16ce1cf4222872d0afe1a642ae816d032a05b4231814501ca10a429184830a42117c28d84a10302) (q (ReplayFast.packedGroup 6 0x9c425a41a98cba15c207fc311030a05dc07f818e827300a454240ff862206141f983ed07e205dc0298135026e04540b380ff0726033c42f812903d60fb41f981a9074a0b1402f8139144209f21d2c20b0bb61f120d4c1a905950e4e030895113d10b2e16587f081ff0b841c980ff074a0edc166851f059d0ede120893f00bd0e960d4824681ff0b9c13e805f01fe0e541e689b4872701844a882e107230af402f438b810e195a1b9c5dd0936070a1b7c7f10422237209cc3250272239a188c94108f50c362e981cd0db10bce19282f2860f0ecc3d442f3919217543d1850d060a1e2a176c2e714150b660fd81fd0e950b56144845a832b06543ec40018ff2235c43b889705060002165c8e1042a2352163c3750575084e17787fe83af084c0eb8211042a236a109c8d30fd6084c468423d847a1f2a157c41b06ae0aec1c542ad84fa094a14fc35712d90a0e43b87f900d2211204ac805109e21ec414886100d2025213bc80b0f862042136c1fd0cfd094e47c8913042a201211ec84b042a21120f4c46b1465075e3f6820f0fdd03fe13e80fe837706ec2cb82710b0d048649e89e7137d02961658121014a1f1a0ddc26f04ea16220d4c951117a127c4c841a192421d843bb84eb0f41065e43d880500d2213a0cac9551149054e3eb8895042a226a091c12302a5060612b87ba82ff0d3c1d984ee82a71f543e8820f0fa5048e091821504262242091c8931131048610a8211108d03fe46387e7042a22ea02fc7df00be22d43f040ef923a229c1e9891281c70c2c460405b80b622da042c1fd15d228aa03fc26f0ec101b62e881cd0dad017e431820f0fb9016e3f18211117d012e57488b0808709c4019c1f9040619ca003cb090849000e00380330096010c001404b800e00cc036404386561b22003c007008600cc001832b0d55010e003803314d5007613989b712c2298c1ed82510282026c23340078006011c00e8aed003a001c001804301ba0076003801d0006012c28b803300b6114c1ff84250a3224bc290845f0a3613dc16c8a9b15320ed432689cf0f8226ac1ea81db03b200dc134824f00be08fc4a287b680bf0cbc15382e9062214ec0e8854280b70ffc5388421084a146c27b84bf1536016c503805680b7115c34182191432213454f404b800e000c02d83ff14a6145c025405b800e000c022805b05b2114c1ff84250a4201fc2a0872f00be1cca03fc0ef0de9016e47e801c80af18ec0e885b680971504538404388a60b641ff8b0f087e017c212401d8096001c001801d05b20ffc021805700e60cac528876b084607e428d8521097e117c03f845300b61f2438e4073862601cc4a0808480e717ac294831315c201cc1634057808600741ff899f0846148422f8a9b00b6114c54c40438006010c00e804b000e0ffc001842505b2114c28d84bf09ee015c03f805f0dda1bfc1c8871c80ff1bec37483910e31017e28c892f0a42117c1da864d0b260f5202bc52906260a5c02b8ae11579015e175852914ae2734536404b803a114c001804500960ffc4cf8a991536126402d401d8006007402b83ff0846148422f851b097e00cc00e8007133e01fc02f8a7080ff267c06d826f0006108416a807f109a2a7c117827d113a243410d871880ff0b544d6845680f7072435d40338082000a00ec07b0066000c00e83ff00960cac451407b824600ce01983ff0846146c25f84e501c61504371805f83f20a8a019c003008a0ffc07f4007800e00cc0018057835e28fa019c07b000e21341ff84250a4213cc0ca807f03a2170404785bc800f001c382803314021bd2003c03300be01ec1ff84250a36001c02b81971205015e1ff834d126e1bec2fc81210766015a003c3ff084a1484019800708a61504077c6fb07921bfa019c03300bf03bc03d83ff084a146c529834d097e0ffc02f40ef8092000a003c007008e000a019c04b00050076195828e800f01ec0018067000e0ffc211852109e600744268194803b0ffc2118519094605b442084230a461384290845f03a229d42da853d01de1702003c07b02a60ffc211852309c21464251852108be13cc28d84f709ca169c31e86390a8a150c31f8645039a09d4253808f076e21ac1ea833508da0c3401983b9003a12b4003415387fe108c28c84a302da2104211852309c2148422f8aed03a229d40e78a530b6a14f42e0862104ea129c1db83b910d60cd4186898281ff108c28d84e504da294a02fc0ff02da074402f8a71050e16d2075ca17038d038e25b86f480f7000c03d80e307fe1094290845f0a3612fc02189d9151a18e438581f9039e1b7403585fa81c701141ff84250a4213cc377884d01c501ee001804500f60ffc212851b09ee12fc272804301d627641a68a2903fe1b7406f828280f7000c1ff84250a36139402284f70dea12dc0c4807b1511048e021800281ff18dc4ec863881e30c1417940ef876e09d425383d507b60cd418683b908cd015e02b86f681b72bac2dc405b876a2852001c05b00061a62035c867026d000e02d806b000626e2036ca910c4d000e02d800301b6015c07f806d08a607a428d8519097e13dc49780f101dd04462f38a070bd103be2f2869b0d2e03bc343406d81b603fc02b805b023e114c0f485210a32117c49785470a921a6c036869e81e30144078868c81ff016c035803f1325) (ReplayFast.packedGroup 6 0x14c04d842105ce094c0c086108137021c4668131124a040204cc04d0131025604a809a8133021c46680030996014c04a8098813710841cc4095919a0222043c8cd010e02261aa8002810f021c0ba8089030902360d28453000102260d2808780060004229804d13720ffc2ff8053084a148c2708a37011a25d44c382850c1a29f2039c1b1005100965968025010d01c62c180710b850096012811b130101b61df85828003009c0d8808900061d0c0268001004e06c404480030079000602680890006009c0d885c303a60224001802703621cfc0008739069e1d1c1da85630ac21a740bb860900da01cc298810914fd0006426800081130d54000407382ee11fc0b2813080db2d6c53b8aa109ee076c0ec8505113a1ad41eb403d8d9a07342e14035807a0e42014c5c303a61822004c1fb062100060268027036200041cc800900060f2c3da88090002009c0d8800900061ed41e5839911fe000c3da83cb04220854485851f123100260138183036200041db800901ee24941cc8133024a24940368029012e09fc0e0899d03e900a6104802901e9002601381b100020e6408083b7035e0224265811f073201b40398343067e014c1cc809713c607ac17183a504ca082415e8873029a08e4447882111c623ac1248009006a026c0a3814281130e64036807301120cfc04b40898112008c104408982d200a410440738c22094c12b885680db1fcc122893f0c210006026800080d30b8c3db400180a60002017c17706ae23bc4d3811702ce26041e3400d826e03dc4004001800207ac01381b1017a00bc1db800d067e23a2006c089023e009c0d881af076e00bc0348001030601cc0f580bd03ea0db4052837f06fa04040a68165023a01b418683b500190226000847a80e707ac05e80e1083607d41028357014a0fd414b82c10586022423d8345026e04d405b803d092d00060bb8027036206bc01783b700020254039833f08360dcc3088a0f040a08c405181c3010e091442940a3848a09fa039c027036206bc0178069000202540bb83b7014603dc0398582812b0b8c04a407391de0d5c1b9841b07ea0a5c1c588530fe60d141df4001804e06bc0bb81b100d200bc1db8253012e0294171820505660e044d983570202094c171817706e608f40398247068602cc000407384a6025c15b814f13e207c405689f7048202cc47f828300e5038617188e880d3014c034409592721842034c0270306000c1ab81b1005e0edc0d780a5012a075405e81c303820dcc0518117067e184449c8383141e21f4427880510f601a45254095804e06c40d7802f00060d5c0c183b701c202540f588e8812b000c1ab8027035e00bc0d883b70306038404a80a281c30cfc052409580060dcc1ab80a50c2226cc49c829707160d1404a80ad11d10296129809705760b8a051c183035e06c408080a302a202943088253131e122c08b8980814b0abc17140a386ae11644d38138813329441c9828e805f009c0d783b7005e06c407e80fb00a6060c171809903d602f4163833f03ad0266171818306e60b1c04c841b01460fbc167832d06260e2a051c41b07ea2b5c14b8615071502660c1837305c6106c1ab88ef07ea2b5c14b83b107161fcc4298123014a02640c589b88133171427f89b90b620634162402f804e06c40d783b701fa03ec029802e80e716742cf83b50b4100be0c1836d02fa00bc0f580bd06de0dd41bc837b07ea01cc04c80b31106236444688a103d2207a04cc1eb017a0dbc1ba837b07ea0264165827912720a5c1188244813307ac05e836f06ea0dec1fa8a21053204dc123834505860f22039c1eb017a0dbc0018171000607ac05e836f0466288414c8137048e0d1416180e0805f060c1b6817d036e0dcc08880a3016604b4017885304fe195c0438073068e225404c8842805f02cc0a981950f6e04f41bc8ae111ea22144118173005e23c2096c37311de0644429827f0cae021c114836f112a087c421818b0be1028e088824704d209ec1e683b9026e0dcc59680a3105609dc417812d0c4a184c0428622877316742cf859b0b420ee415543cd848e0dcc47783450793292c1dfc82b04ee20bc09686088773166c0fe858a8223000c4778111011909fe18f829104fd08a61bd8a0f127106461ab87b706f20dec1fa817184520eaa088c247068a08cc00183731442000c47780e188521464251851b097e292c4158277105e186c096847108e60444247845d07fe27d4070886502e2250c0c843b7804e06c422b41a1834202cc47a42cb83d602f416543a783fe171a1c8c5e102d10dbe1b788d4868f0b8c46a434195b2091215fc34102d10a460148ad2804f013401341a98df206a41da86fa84732084471823911ad011e010802307a1009e023802683531de43b88774829b1fd446c821511c902f63cc85d90ff60a42059c0b3017a1db207fc107029a040a05ec1f903fa1d72059c1fb03fa1d42046ca5b0b6223cc51b4071817a1c9a013c94103d603fc02981a908f628fc22a8027115a04a442f83a500630d141234027947e07ac2ee807100ca018405985eb003e009c1a3827f026a091456a83a7115a00c43cc82bf0dfe07f442c8823011a21d20d4c05301fe0d0c07f8455147e03fc0f5833f048e0e440d483a58f321764528839391e61daa1c8c39105c50c460fe86da858b))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc2328385014608741ac8135026e055407e8af0814704345a6821d02c60dac0c781370146115a11bc21d02f2063a118c9ed0125087600084cb009e293a0f4c1cf0c7902a610e80a90f150086010898c805f10740174025960607a4178802483af02040eb40198842104c0d58397003106d600081b4845300044c2421f83e629da0fbc203120107d61a78a088233117c25d84e9144a07ec1a480a4810704645a08b3d0106044c2c8802a83e70d2c1dd85310a6614d427284e708be22c4524820f07a9072e22881ca83e30eec5a841e9933219b20edc00103a215b2070c3bb01c213b41ea41d984061e12026c179009902ae05589c70a55075e4b981c682a30ed40a8400787f6001c1b84155837a05520a8c34d048e09a40a841cd9026143c12141cb8796233a0d7c081022e06ba0a5c027007d04760008ab0818f04d41aa8ad5026e052c063809306aa020408e41b187d20da2063c24703620324063814e836300c402d8246835f110c53241a5880a0c2423b41a188060ed45a2415382a616a20cec0b5046d06560018b3f105906460d58af081d304f4074410f83a216b207cc22712a60ce412140ed83921a22072c7bb026d02c60e885cc814f029c0e1405b81a612ba00fc01f0599006600c845105ca00b602d893913d10066072818701f2043c1b6832911160bcc05887f701160a9445b8881103602cc11987e301da00b400c8492821f03e4105805a81f30394172842b0205039607280f301f2043c0c6ca6f029d043e1058a2e81f303e409b40e5831a0394079818b021e2da20c6c0f308a20632072c0f303160b84072805a831b0b94505418b809e2bb20c2c25b07a102c61f580b0830709d451c4181861207ca0a6c14d159618ca0bac3051471011e023891282e7080c01e40a381f2028a0b8c33113ae2a820b4c3bb129d05961dd87ae82a729342d2415190fe1aca0a7c34104f905360e48646828f14244f9414381e6040a09cc28d0a2904c60fd848513fd02c61f980b0825b04b42f181cb0c6504b60e785f4824b05e44d2408f811e01da08dc93d0489023e276808e821f043c3a7811b03fa07ec16c87530e92048e13a830b10f1043e000810e81471064051411b86b607ec3a6407f924201fc3d0411582f207944d2410f894a2c3c21f835104ea0e7a080c67d0c85028e0f28a5c800b045407581010002028c19780030842048c0da8005018a0d1450f810e800b022c049886d0bba1f8c0028836822b1fcc051410f935225c408a8132820303ac02780010235028e000835b084203ac00181230202013c0da82ed08ae29bc05141018236013c0754027804e043c1f7810082470104075411b8852146c5118a80804f02040134119852a0c7430b4047808e27e2088c5dd0591043e11383dc8203089c520895301022a4c13340fb876219ba073c4d90785036e000808714a6036c000899e81b7000406d80fb01cd03fe187883081f7293c57681fb12be132c53540db81f6036c5768a4f01d6132c53580ff03ca2cf408481fb0a3a07dc25940ff94d62a641fc88fa81f7293c57684cb08a629ac54c83f9126a07fc0b18a7081eb07fc15040eb8002000c57684cb149d03861a58b3881530a9c05440ad80021912046c4031299021e426808681130c844b84087811a0d540568089031e0dac0f28087026d02361aa808d017b000406e40ad959e0236229808d06aa00040c785d6811b02b4046836b068a0d0c09b80fd13d10236046808906d6024c09a8137037a021e07e8086815b02240bc835500022c3c2148519125e146c27b8b3716b60d42052ca1504760ec432d4095800229c2046c08900020d545358a4f153e10a428d851909ee24bc0468b3d021220b454d408d94d62a645278a83153d021e1b4836b01f20672042c3b5119d01c6084882c80db0004527404d9476070a01ec1f91235007e00f8326805f0d5c4a4402588160092014c3b304361aca013c227107e0bfc1f7844114810096243866c800323340008451004e01340124027800200a452a8001007a00a40138177052e2b6c18c85dd08a6014c434402580e2009c0bb8001007a00a40438373004a00bc0298453109a0292012c02702ee03ac038803d010e00943678357053e114c1e28119030a021415d80cf011a0afc0364085956a03ec571403d8656009a014c04d000200f4038805308a600a44268087012a091409b824704461eea01ec071000210540138177010e014c14c83f506ae0d4c398873f010a1bf2013c03d08a2009a052cad5011901c64668070804f06c4013407180e211440004071919a01c2039c157048501c6026800100e2029401e817700e600a4056835915b60a5c56a40ad93be045c0754071809a0294000803d08a60cac0438070814b013401e8941065605dc1b9800108a6043419580cf00a6021c4a082e7014a01b201ec04d007901c60678071015902de461810f117502b61cc82e510f5029607e836a80e70134039408d84fa0b9c0d0407380e62504039808d004d02663b282030edd009e2888026812b0b7c13e81a0811b114401e4073835e01cc0d8808d00a60b9c156407381fa04dc039403d810e00f2039c04d00e500a6043802880e701cc043c087119a00040018095013229bc22980a393d60894244409b81ee04da04ac09b119a025407f409b812a23340008453035e) (ReplayFast.packedGroup 6 0x7e37987650ed20c1416f8099024209d4482801f120102360468417081a1c32058c34b152e12f414e408d811a103420a8739006e0d74060879b018e02c2060c40d082a1ce41ae80c106aa1e42060c40d082a1ce4182818281570d2c050c4d7098a276201bc40d0002197c32281b1006e2bea04ac3e907d6290422389bc806f103420a8739082e0004333867b13f6194c20c862f07ee00dc0618001081a105439c84170cce0fa404a84c313b1025622f816107aa1254321408d881a000457d40378c660a1c1a589fb02de194c282806a803b269422489a6800f1e3408586f2800b001c37b884d0df6023436d800500e21bf4214852108be146c27b810d000e1bdc37a8095003a1bcc4db83b1000218dc0e486bd015619bc37f86f9167a289c0848105132d007600086370df6001403886fd0852148422f81870a9e072456384530dfe02ac5a883d503da088409f8037049e028400e40ab821a001c37b86fb07620ed40a5408d8df601c437e84290a42117c035810c80e3001c37b80050df600041ca84510356104c07984550dfe1bcc13a88c7158e06440bc8aff03aa02343778125057a03041c44007821a1bec00383bb0dfe000431b83b30df204ec0024007800e001403886fd034e2b1a003c10d019a1bfc00386f50df602ac4f985310a6a13dc22f83550df20f5c0ae86fb0c3e2d72055c00502f207544d281c10df204241a783a109ee1414074813f015503a61eb86fa815700140c381b70df6033437f817903aa269437c834f038204241d084fb0a6a2a8405081dd095613dc282854f113a00dc127812a80e3033437f8005030e1bec2a7842903da14840ea845f015606dc0bc80e90bf226940e080710df103a653c80a103e22d2c09f815f049e007600e81dc819b114437e86fb0852148422f83d50df6114c13a86f2800f00140c386fb0696000431b812d0dfa10a458281cf0a42117c066800707ae0f5401b80e9027a1242066c0cd0dfe000431b86fb000a073c2fc83b30df204ee08a8ac4825b03340a9411987760d2c0c38429000e29e40f88b0503da148407484f308be11d45248b4b049a00dc09640cd8df60eec1a5854f000207cc10f86371542075405080cd08aa1bf4214800703e2073c290814508be04ec5a540cd800a0004379830914e22b1c52286f0800b03e437e84550df603e437e868d000a1bdc20486f304ea02ac06686ef02320c0c0b48152819b1bec3798275019a1bd407c86fd000a1bdc07081528233025437d86f304ea03e437e80050dee2794378811902a7114437f4119861221e2066c0f90dfa1a3400286f708121bec08c86ff06aa115437c86f3011e09d40b486ef034a0c0c0d68411019a1bc208cc0f908a21bf207cc003021a000407c40058df6213437a81530dfa1a341ff80050db6109429081190005054e22880010df611543798275109a1bd434686ff080a054c37c86fb0c6e073c2fc81c90d7a29c433781af0762271437841538d1a101437d8275069a0d7c1da81a50d660c0c18586f1043214bc377414b8cde1be207cc4cb158d00be0178aed029603e424e41418e6629ec396402f95da10a428d84bf028229140ea8a2701e6073c322864914f607b432183b1005d05062fb85f90c5617ea00ec4ab0255003e007801c8277003c35a412d801e11e2095c00f08f9049615a82bd0a160e2208fc2750aa104764b78744821b000454040fd88aa1c4207dc4510e39005622383aa80271034000812d0896054a008c10b048e13744d7400f81fa24b408f855f001e005400980fb0a36146427b892f023a15941d1855d021a04940ea81ed14ee004208ec0fb0a3613dc08f855f001e000408e8179022a15740ca89a10ab2155c580813a823f03f4496800f0006132c53040fb8852003a06bc30512460a3420382030551003e07e81d1001e14f2008c0fb0ab1003e2b18455001e14fc00081cf0a89003e08688fd002200540078819085a2092008c011099608ba008c10d010206bc049804101a6020406b80110026003c40681130256020406b862d023d04ae04080930446047c2878246823f020404982fd07e604dc4f881c2823b29842a2410d8a96072407ec0010a89039e075804f0013001400180090db61a341ff84270a42046437d4009800a00244fe40bf8d7e072405dc0010c7102ae0008ac6814702ac02780a3023e0004587833d1501028e0e780a30852148c270852108be000421a81d3023e03742a28543073603f431a8645136e007453185af12c2050412880bb017e04ac23e8b0501cd03f6000811f0bae10a429184e10a42117c002841903ca191405780c384d2091a057c3d5099a0cc2055c001023e2bb2051c00103d102261a780c300ed01b633c86650cb2010c327404d85260a941688b4d08ae013c03684cb08a20134001804f0239020e191808880a703ac558404d8a2e028c11b821d083e0a4c0268137031e2c9c1ac8053136608140d1816703c1014e10e80a3031e2c9c1ac8137026a044c026841f14be02bc4be809706ee03f4314404d843a063c11b8a2d009e014c051821d009a0d6409a8163169a087414982a50572020c0cf8456810711940aa8af0809b08dc51680a3043a107c0cd8199009a28d40e089cb01560af41ac83890ca2020c33a4053809e2d3410e810d00a62b5406d8ab0821b272c15c88ed083e)) (q (ReplayFast.packedGroup 6 0x148422f806b004d00de17d801e805f119400f402780020d6c01b84290a3612fc2eb802715da01b40038b0f150210fc08c8351005e2dfc00f402f82f20bac017402780da001c5878aed1502175c07380a3094a0374214817911e60bd400f80270bed01b6000818a80a727c409b404793ca007a021c8b911660bbc42a4029808e1c24029806d00521c141a6870b00e2010c36e406d88a21c3a023c06d00f500a61aa8047017e01c436e870b01121c0c139870900a60e34383834f00ee0ecc01485050d66007c27b8219074204240eb408988aa014a038c07100f717ec0e780ba80e301c438280c7008d01c6038870f000218e40e481cf0d7e17ec38584cb02a21c22038c45100a71c3404387050842014c05d406d899602fa029c70d00a61c24214834d0a36139427b81cf145217ec06f81fb0db9014e0e785fb09962962023c5b50002074431c403d88ae289c56a403781ce00f400080370e0a01345b440378d2a011c01b803d00a601142bd4053854e108403381b503c5011e0008b69007a1a5401b8003009a011438284530af61ccc0c984cb0d8900f60008421000e000c37a805316d228f40d7803d003e042c28d403d92d21ac200fc01f007a1c640368715008e1144217842b0e3a0eec1b181ca808f007c01e871900da1c54038871104ea114438e83bb02461c042088b3b08a210b4023897880e3115400f406d909a00f601e801f0e3209d407e403d8e321c4c0448701003e114438e803d00da0114038826d01f901b603d8715003e114403686910e0215dc02e871d003e01941ca84550e220c9404e885081131c4c00f808900e2007c0fe807b0e2a0e5445d842f11f102265a6801e80f7007c228871d01c20224046870080db01ec380801f0e3201b438a84550e22048c07d407b803e1c64036871508aa1c4413a807b08260e5c3898089011b2d34038407b803e06ac38c84550e2209d4036871505a601c40448713072e01ea044c01f01f601fe0fe839e80f7231c28f80b680db007c0d583950285015e14380a080870ed43c7401f8e36021c00f871b008610a428d84f709ca1c4c38b83e703121b7a00fcb11003d010e000863b039e17f426586c0807b000402b4037830e03aa00ac015077a0ecc3d9401d8f4a0c1c3d3401582ca1eaa008c3090021002608f863c800f001c0008a9b00120054003800114d6293c0ca8a9e801310840038008802b2134003800114a6001c00087fb14e100260008053002a2bb2003c087000e002401b801d0996000a01bc087000e0024019c0011479001e0198007022a000454080070066079408a8a2708a610a429184e10a42117c009800115921c4402183c0806700cc00084290a42117c2eb806b14ad00ce00080870065001e043800108a600f401b8a2703ca10a429184e10a42117c28d800700da1bec25f84e516fe28ac3c9406d8026288c02186f2800f0004229803d006e289c0f284290a461384290845f0a36004c003872f008709d40574037806e295a019ca3d158e23cc019403d88a602f201bc4290a42117c5638a3d11e601ac019c07b0c69007e000863a803b00045b44015822a293a009c4530026106407c84190026002420a84170002005400f801d00da19da00ec0130832002400f871f002610640048015003e0fdc213851b099e12fc20b8033003a1f22019c0130832002400f81d10392105c019877b0da2112c2e4403388c2004a00fc087002500763718705060a08d449140158832004c00180950012105c1fb8015084e146c29184cf09c206c456f801d01e21c1200ec419002600243894015802610640d880090e3d004e009840d07d20da439840138026007401b840d082a1ce420b80b1050e1c32009c01f002a004c04a840d082a1ce420b86f300661d9200fc40d0e85007600a8037081a1064087844b01d9004e20684150e72106420b80130d461aa435080430d6d004e00f803702da005420684150e7206c401e801300fe112c00e808903a22bcc1d385ce80ff0a1c0e480ab0da900f620686fc803b0fa41f6801c8067023c3b9401f806e0054206841703a2172c22586d2802b103420b83e9086a079c00f801501aa1d943be875503f2186414d8785098612ec22f80a50f0d005600f840d082a1ce420c83f7002a1a8c35786ad0d420c140b94015803e103420a873900fe005401981310ead00ce20684150e7200541a5807f011a00da00ac07f003e103420b81e7002a1da43a88305081a105439c896b0992137c5318776802b01fc00f840d082a1ce400a875704de00ca00ac40d0e62103401b807f060a05b400f8417082a1ce41fb8015113e0d3c3af81d90079005603f840d082a1ce420b82df0242005203fc037003e103420b81e7082a1ce41fb86f30eb202641a5834f0f361e7c16f812104fa01fc0fb409982da07e4508408986960d3c3d6401f803e103420b8037082a1ce420c83f70132079c04487810d5e1e7c101816d02fd02260f380c10d521e140b68088818309d4047877302ea1e5204cc7bd0f421adc3c38797069e02360b6889e803f103420a8739082e007c04682df02421e1c3cb87a1002b080c1f4830501ae086400a8904811b007c2068417006e105439c84190f421adc3c387b10f2e05b404c401f881a105c01b84150e72106404686f30eca1a8c3b4816d003e1db404cc34b113d) (ReplayFast.packedGroup 6 0x136c25f8481125e01bc0598005053a0a8c1ef8439029201cc4438827002e2292039c073000502ce001809d11c2234c039c431049601ca052c0010156019c02a80a3014a02be0c080048157000c000809d015306cc2b640a581020712051c00100d218f200ac01503fa06a2050c42b0005027600188c50856231a04cc06700a90256003820a812306ac001404b83fa012a047c303061200e2046c40108061c1a044c397000501360268100810f0c2405e408384ea05c203ec00308220c0c18482cf127e00da03dc45100050076073885b042a007203cc081038501de0018aab0e5d01b6036858d0b3101b6187806c80e7000c108842f120d01c604880ce80db0c242c7406b872a000a034c4550007027400180aa80c7018c3314059806600da029c21901d501460ff84b90a010136181830900d5010e49e823f0083046c13e403d8a0a140c27b892f0165000e00180988073020400f403191520844455402f8fb60854454401d90ba2454177890e800f2d3404c801d00a2001a00ecb4d0039009e16082b10f6d0076001809c80270fbc1f883a901ad000e009801d168200bc59e8109004e0ec455c845301020284001806d0606013c018402f803a004c036839b08a600f2009c013005e06f409a402f805e024c0298012805f024c00e84530082034a009c0a1000601b400e81350212044c09b8453002600e40178303009a010c01880808087007409a81370212044c0098039005e0c0c050800300da000403d80590106010a026c30300da0074000807b0142000c0268043010201660618230807304d40848113026e004c00e845300da0e6c1f68415038602bc0788080805f04d40848113026e004c00e802f089d004e00e815d0142000c036834d0736013c0098039089e0ec41d084f7011e14141eb403980722dbc049403980720732021c34d00e20224014816d0436102c09c4031811200140ff8104805f0284001806d069a04d408483b1074213dc282801d08a6025404789b70111009e00e84530142000c036834d074213f426a807901020254044898b16b2043200ec02f004e007409a4027805e020422b803102c602d422b803102c600bc040807d00f20284001802703820fcc0b583f102f202a450e804300ee09844b8813280870d3427884d112660222013c45702c600bc040807d00f202840018109022e01dc1a68069019a13f427d84d50a6a24cc04680270342021a018c02f010200c44d281c100ee044c07e80a100060d34017808100fa01e422b80a5016e01644ca8089043201ca018c02f010203f401781bf010201e4018804300db132c03b40438a0e134449980890266057404780b705f224c41ec4031814205dc03d81790006132c03b834d00da14dc038402f88ae0284001802f0086071451a81c30212045c0b58077069a00c406684f9098203140b180a2818b02a427880b5851a00a2051c0a5051202d2021c4570146010a05ac0f50111028e05a80930146032c19b833b0cae078413187b68087013c02140a382f206e4093812e8087115c01880a1014602840178003008605e40e389c1021201dc1a684e30199010e22b80930192032c062802f0cae0a440da83f10372056c1d680df008503361d08a0301d1031622b80c5012501a60898157048d00be22b80ed0126032406680db005e007c05e84cb15ce2b8403440cd88ae024c06680cb01f103360e281c302260fcc4d480cd003d03e622b80ed088603340ce80f900d903b6076845681f3075403b8081038e0fcc1f683f102f2035c00f821915c203ec226897f02b20e3c057402b817a00ac00f40b1822e268c2d740a18162115c42680a0816f023c1da806c814303e405884cb00ee031c05780a101120d3c03680ff016e00a40b1800481f7071c0e280b508d103e6058808101f20bdc22b402b817e030401540b188a6031c26580fb016203c603b808904d603c2086c005009a00a2082c21b011e029428984d3012a12ec28040fd8512029207dc0810cd203e60408b01003d03c607881f509ee1414047866b012903c61d9808e81b7020406d40ed810200c6018809281d702f401b40e9810e0ed401340e7900e084c3e640e1863e0a4414040df85d208b200fc2fd003d036e17f801e81af0c0400f40d5844e007a066c315003d030e18e801e81830c5c00f40bf8636007a040c081003d02f614b801e81770eec0a340b7869e10040fa821b051213e44ca8aa912fd011e1818309008d02ce48b89dd139d0276000809c81570004055409980020262058c84d015d000e00187308153000c05440af80061ce2055c0030299029600186fc8147000c05940a180061ed204ec00315f502660018ab0812b000c393408f80061d0a046c0030ea9022600186ea810f000c3b0407b8006191a03bc0030e7d01c6001869c80db000c3a3402780061d8a00ec1bd03dd000e0018001004e021c5294015802a0072019c295003d001e02685d68007013c04380710002009c52983f900ee261c00f806d000e009c01981af0102000c51a81d502821cba03bc0270de901c600380270e6501b6043806c8067009c019406d8002009c5b4406b93a6007a013c06b004e013c06d4027804e01ae214851b14460012013c06b00da04dc013406d848a091c12a8add067e1eea035c02700da05f4265806b14ad01b6056806b8852))) (q (q (ReplayFast.packedGroup 6 0x1b9a01ac4f5125e2a6c2df83b50c9a0c0c184805315ea0a2c2de884d14a500ce0e4817d0e4a1294361804502fa129427a81350212245c4dd834906ca1c7a00fc0ab0222007a00dc1ff0035001e0168035006e00540038019003a0194034893d006606ec062807b00d20074003805900da2442019c033000600740cb4037800e00d4034801d00861eda01ac019000e007401680650066000c03d806901c22544020804f054a0dbc1f9864b0cae065c0944033800601a400e802d019500c600c856e8057000401583bb0c8900ae0e7817d030e0ef41dd843507621cf4303802b14ad00be0ea873d0c0e187408e402b91de18744d38117024e0fc44c040038166000a013c0f700050036035800c8043045c0e2400d801a00760398002801b000c02a802b00020084034807b0032033406985ed048e01c4006801d079e009c1f880a7031d009e00180a901360e1a00ec52d01520d5c1d7817b07ea081c013801c801b000c054822b001a04d2016c055000500ae00180690056015402d402b8002244c034843f04ea1292012c2730d7500660488002802b000c3db80a5012d000e001801501e601ac0814003800600643f34003804a147c001809d042a00aa012c003004a0844015c0a11175009600180a11185006e1398670802b000c05080150006006c15e80b5004a25445174025802a000c00d80b700c1006e001801500ea019400a40198142000a00ac01501120daa00ac003005602dc0148069004a005400d8003005602dc046802f005a0064136872a805b0c2c0918203005a1cba017c72106ba1c7a016c1fd1235005600a8004805701a400a801b000a00ac390804b0e3d00ae00a800500d20094017801b005600c401987370e5e073c1a58607102e00b43744033886a000413a8083012900ae00086410c7e00ac322808303fa013413a8766805f01a400a82e10005005600a800300de001c012801b00d200a42be8581024615e200ac00300de001c00d8069002a034c106805f000601bc010c06900b500560018007004a10d400d8833002a027402f821513c608344f387e50fd20a4421b802e802b001c001801b10de01bc012843500d2254401080e1030a096400a883d086e018a016c06911f9009600d8025005200b403d873a805b001c0168004804b006c0018001004a00cc03d873b0c921ccc2c2816d069601bc00281fd15e500ce34b856f0d2a01bc1ae8004804b009403d869e804b006c034807b00020174153873b0e521924399816d0696009402b80050066080c01b8834803701ac034804900fa09d404e8001006a01a4024801b11fa00aa03ec01b015900ae000827d023e027200dc04900f601a4000801b1536295c21f869b02da00ac13e86e904de0272015c7450d36101439784cb0e7a0d34123802100fe07f40088a1b010200a4560802a80370124034800104ea027413e801b11fa2da200dc06900d6012413a809d04fa08cc03d80e1004207240e7800100fa182c2ca84cb152a20ec457881d119e027c0a481df095211bc00d87e680fb01a4035804904ea027401081cf03a201ec000807d0b46293c2658a95010a16fa03ec06900d6012413a809d000201f401ac0dd06ae00d4083407d80d202a40358275013a09f403d80e102a201f44c48a3101c901f613e802100d6132c54a807d00ff013c002407d83fa270c00884b100f2080410b404980f601a4000863d0e52072438f84a50e4a1b0c024827d0dc209c404e40498e4a0544022c4cb0e4500c6043807c802b00c43ed4003800601ec067809d00d2254403f8259018621bc00a88bf119201143dc82030f110116185870a802b000c067809d018601fc43780690f3a01143bf4003802a01a4000807f0006028c0248004814701fc01480cf013a030c43780a300f6000445f8203012901fe05180c3019e01ec000800700fe034404a800481a301fc061873680ff01a400380cf0146030c00280d100fe1cbc0fe88b681a30014051802d80f6034200ac0cf0146030c03d8001002a00b40038069000a025403f80d180961cca03fc007000a034403f871e81a302ac0b88303061202f457e80ea812b1cec39581fd05560d4453684cb0e69011610188be802b01a403d87450d36030c39b80cf013a03844a88725002a001c04a802904b2080c071401580f61d14061873701461cbc1a58405000219140b68015000a07f40e888ad1422170408e82890047020404940198e6e09d4390401581b601a400a8023029d005645b80db00f6011405180c3013a006411f893f044a005200cc045116e028c00c404581b601a4069804501a1036e03484af13d1033e3f18215116d033618f85268197034c2578252806f24f44f08036814702240d880a28193154c32440158796083c00a8908803b007405e40c58f6e0a94013c263004e081a00cc00503fa07e437140038032000a061c329000502de16d8002816b0b5c00140b3885a000a055c411000502a62078002814b10c400140a38866000a039c42f000501be16e800280ab06cc00140178006027400080a90006005c00080a3065e10d404e806700aa06ac05781eb063e02042938092802f000c04e81ab0006000400b8553013a238421888e2802f0004055806700aa028c057809d01160cbc21a80a50d0202040e1809307e602e4069808f003e0cd44f684dd09be) (ReplayFast.packedGroup 4 0x4a00dc069004e057400c8001001601ec00d80c90c7a007c0548357070e0ec432286490c4e101413a843a803f0004005864100160064000807b0036057406486450176192200dc4cb0027001c0008a8106d600045b481fd003a23e2005c0690036004c00f800b00321a6c0038019000a07245488687004a020401481d500f200841f983f10d32035c1b283b504321a540fe89c88053001c00289d5005202f4047827512ee10f440a84dc804b001c0028011030209cc345400b802605f400c800a803f004c00c86928027004c00dc06900f61d143948275161a06341238007000a01ec37681f911ed004e00984bd09b6001c00289d9005201a4033817d030e281c15181fd00ee007c18180c1017e25dc00d401f817a00aa00dc0d90949004e0348007000a05f40e7803312b200a400d8af7087e175c01f801f017a020400980d706ce086406a8b6900a217da00fc00706c2001200dc007000a00cc4ac8029039224bc202818702fa019c00d8a57003e00440128180803f02f400e801f0606030405f843912e20ec40c680ee8057007400f401b800e001401989590052073c0e8817d02da01ec2658035008e001c4978405000a259421c83b1003600ac0178737001a008c4b3839d05a9006e00380050c9a2a8439a800d109a1cb401180110036)) (q (ReplayFast.packedGroup 3 0x15ec002807b0b0a132c0a8857e800b0024005800d011615ec2b980690af2001c0028539162a1374282800e80232574058857e801b00242c0400b8012159c0ed800980d2001c03d800b0002006c0048099000218f400c80150192075432180670022003419980130d09005600380048027019c00c800103aa03240068643002218f413a80070c7a0cd405784dd02161982006c07901020fcc01c80d7012600ec12f800d04120052008c0b90c8a19240118007000a18f44ed80110c69002600c807b0026038412380070016000403d8009002e1922009c00b0002004c00f801d031a238200fc269048e002200dc01b026e) (q (ReplayFast.packedGroup 1 0x1c114800b080a0d941aa81d106920fc42bf8567007a01a40638579002215ca005c0090061001e004800104b90016004800104ba0024114800d0012) (ReplayFast.packedGroup 0 0x600b4002807b001200042b685850b02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17632 : (runProg 6 (evenMask 217) (s17632,get4 s17632 0) p17632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h66 h74 h84 h96 h100 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s17632 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6874 u44 44) u68 68),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1765,(R u57 Z3029 57),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨Z635,(R (R (R Z7527 u28 28) u44 44) u82 82),Z635,Z635⟩,(R (R Z2081 u100 100) u120 120),Z3434,Z5413⟩,⟨⟨(R u84 (R (R Z1019 u68 68) u82 82) 84),(R Z7823 u44 44),(R u84 (R (R Z1019 u68 68) u82 82) 84),(R u84 (R (R Z1019 u68 68) u82 82) 84)⟩,(R (R Z2346 u110 110) u125 125),Z3824,(R (R Z5617 u32 32) u96 96)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z2656,(R (R (R Z4835 u32 32) u96 96) u120 120),Z5800⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z7007 u52 52) u70 70),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1893,Z3071,Z5296⟩,⟨⟨(R u7 Z725 7),(R Z7697 u98 98),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z2161 u10 10) u46 46) u58 58),Z3564,Z5462⟩,⟨Z1077,Z2444,Z3862,(R (R Z5633 u32 32) u96 96)⟩,⟨Z1391,(R (R Z2741 u54 54) u61 61),Z4903,(R Z5850 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u66 Z477 66) 74),(R Z7267 u98 98),(R u74 (R u66 Z477 66) 74),(R u74 (R u66 Z477 66) 74)⟩,(R (R (R Z1973 u70 70) u98 98) u118 118),(R u128 Z3245 128),(R (R Z5347 u32 32) u96 96)⟩,⟨⟨(R Z779 u32 32),(R Z7751 u28 28),(R Z779 u32 32),(R Z779 u32 32)⟩,Z2226,Z3710,(R (R Z5513 u32 32) u96 96)⟩,⟨(R u7 Z1139 7),Z2498,Z4223,(R (R Z5649 u32 32) u96 96)⟩,⟨(R (R Z1495 u94 94) u125 125),Z2839,(R (R (R Z4988 u32 32) u96 96) u120 120),(R Z5872 u120 120)⟩⟩,⟨⟨⟨(R (R Z540 u67 67) u73 73),(R (R Z7393 u44 44) u52 52),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R u71 Z2019 71),Z3337,Z5381⟩,⟨⟨(R (R Z885 u2 2) u20 20),(R Z7787 u44 44),(R (R Z885 u2 2) u20 20),(R (R Z885 u2 2) u20 20)⟩,(R Z2290 u100 100),Z3762,(R (R Z5601 u32 32) u96 96)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z2585 u54 54) u58 58),(R (R Z4461 u32 32) u96 96),(R Z5750 u120 120)⟩,⟨Z1590,(R u57 Z2941 57),Z5204,(R (R Z6843 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z6883 u52 52) u68 68),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),(R u57 Z3033 57),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R Z7563 u44 44) u82 82),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,(R u57 Z2089 57),Z3471,Z5429⟩,⟨⟨Z1023,(R Z7829 u44 44),Z1023,Z1023⟩,Z2404,Z3829,(R (R Z5621 u32 32) u96 96)⟩,⟨Z1355,Z2662,(R Z4856 u120 120),(R Z5815 u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z7032 u44 44) u52 52) u70 70),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1919 u69 69) u97 97),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z5318⟩,⟨⟨(R u71 Z740 71),(R (R Z7733 u28 28) u98 98),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z2210 u44 44),Z3608,Z5479⟩,⟨Z1082,Z2450,Z3868,(R (R Z5637 u32 32) u96 96)⟩,⟨(R u84 Z1428 84),Z2764,Z4950,Z5856⟩⟩,⟨⟨⟨(R u74 (R u66 Z481 66) 74),(R Z7274 u44 44),(R u74 (R u66 Z481 66) 74),(R u74 (R u66 Z481 66) 74)⟩,Z1977,Z3255,(R (R Z5351 u32 32) u96 96)⟩,⟨⟨Z797,(R (R Z7763 u28 28) u44 44),Z797,Z797⟩,Z2238,Z3719,(R (R Z5517 u32 32) u96 96)⟩,⟨(R u7 Z1149 7),Z2507,(R (R Z4319 u32 32) u96 96),Z5708⟩,⟨(R u62 (R u30 Z1507 30) 62),Z2864,Z5023,(R Z6759 u68 68)⟩⟩,⟨⟨⟨Z551,(R Z7444 u28 28),Z551,Z551⟩,Z2030,Z3353,Z5389⟩,⟨⟨(R Z938 u20 20),(R (R Z7792 u44 44) u52 52),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2295,Z3780,(R (R (R Z5605 u32 32) u96 96) u120 120)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122),Z4768,Z5766⟩,⟨Z1595,(R u121 Z2955 121),Z5214,(R (R Z6847 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6942 u44 44) u70 70),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u36 Z1822 36),(R u121 Z3047 121),Z5266⟩,⟨⟨(R u74 Z679 74),(R Z7605 u98 98),(R u74 Z679 74),(R u74 Z679 74)⟩,(R u57 Z2099 57),Z3498,(R (R Z5435 u32 32) u96 96)⟩,⟨⟨Z1046,(R Z7843 u44 44),Z1046,Z1046⟩,Z2423,Z3837,(R (R Z5625 u32 32) u96 96)⟩,⟨(R Z1363 u28 28),Z2694,Z4875,Z5826⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7248 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1923 u69 69) u97 97),Z3117,(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),(R (R Z7741 u28 28) u98 98),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2216,Z3653,Z5498⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z2475 u44 44) u46 46) u64 64),Z3882,(R (R Z5641 u32 32) u96 96)⟩,⟨(R u84 Z1435 84),Z2825,(R (R Z4980 u32 32) u96 96),(R Z5860 u120 120)⟩⟩,⟨⟨⟨(R u74 Z485 74),(R Z7290 u52 52),(R u74 Z485 74),(R u74 Z485 74)⟩,(R u7 Z1987 7),(R u128 (R u126 Z3291 126) 128),(R Z5370 u120 120)⟩,⟨⟨(R Z808 u96 96),(R Z7769 u98 98),(R Z808 u96 96),(R Z808 u96 96)⟩,Z2269,Z3737,Z5553⟩,⟨(R u71 Z1165 71),(R u57 Z2524 57),(R (R Z4437 u32 32) u96 96),Z5715⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z2876 u120 120),(R Z5054 u120 120),(R (R Z6810 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u74 Z573 74),(R Z7452 u28 28),(R u74 Z573 74),(R u74 Z573 74)⟩,(R u36 Z2042 36),Z3375,Z5395⟩,⟨⟨(R u84 Z950 84),(R (R Z7804 u44 44) u98 98),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2313,Z3787,(R (R Z5609 u32 32) u96 96)⟩,⟨(R u57 Z1250 57),(R Z2635 u52 52),(R (R Z4813 u32 32) u96 96),Z5782⟩,⟨(R Z1604 u96 96),(R u121 Z2962 121),Z5220,(R (R Z6852 u44 44) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R Z269 u2 2),(R (R Z6995 u28 28) u70 70),(R Z269 u2 2),(R Z269 u2 2)⟩,Z1871,(R u121 Z3057 121),Z5285⟩,⟨⟨(R u7 Z713 7),Z7613,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z2131 u73 73) u97 97),Z3519,(R (R Z5439 u32 32) u96 96)⟩,⟨⟨Z1064,(R Z7848 u52 52),Z1064,Z1064⟩,Z2439,Z3858,(R (R (R Z5629 u32 32) u96 96) u120 120)⟩,⟨Z1373,(R (R Z2713 u100 100) u120 120),Z4888,Z5837⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z7254 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1937,(R (R Z3232 u61 61) u64 64),(R (R Z5343 u32 32) u96 96)⟩,⟨⟨Z758,(R (R Z7745 u28 28) u98 98),Z758,Z758⟩,Z2222,Z3674,Z5508⟩,⟨Z1129,(R u128 Z2488 128),(R (R Z3997 u32 32) u96 96),(R (R Z5645 u32 32) u96 96)⟩,⟨Z1484,Z2829,(R (R Z4984 u32 32) u96 96),(R Z5867 u120 120)⟩⟩,⟨⟨⟨Z496,(R (R Z7373 u44 44) u98 98),Z496,Z496⟩,(R u71 Z2012 71),Z3317,Z5376⟩,⟨⟨(R u1 Z817 1),(R Z7775 u98 98),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2275,Z3756,Z5586⟩,⟨(R u71 Z1172 71),(R (R Z2556 u81 81) u97 97),(R (R Z4451 u32 32) u96 96),Z5736⟩,⟨Z1571,(R (R Z2902 u54 54) u64 64),Z5198,(R (R Z6835 u44 44) u68 68)⟩⟩,⟨⟨⟨Z599,(R Z7483 u44 44),Z599,Z599⟩,Z2058,Z3385,(R Z5405 u120 120)⟩,⟨⟨(R u84 Z1003 84),(R (R (R Z7813 u44 44) u52 52) u98 98),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R (R Z2320 u46 46) u61 61),Z3805,(R (R Z5613 u32 32) u96 96)⟩,⟨(R u121 Z1274 121),Z2645,(R (R Z4831 u32 32) u96 96),(R Z5787 u120 120)⟩,⟨(R u36 Z1723 36),(R u57 Z3019 57),(R (R Z5237 u32 32) u96 96),(R (R (R Z6861 u52 52) u68 68) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z6876 u52 52) u68 68),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u36 Z1773 36),(R u57 Z3030 57),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨Z641,(R (R Z7531 u82 82) u98 98),Z641,Z641⟩,(R (R Z2082 u100 100) u120 120),Z3437,Z5414⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z7825 u52 52),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,Z2401,Z3826,(R (R Z5618 u32 32) u96 96)⟩,⟨(R u74 Z1317 74),Z2659,(R (R Z4836 u32 32) u96 96),(R Z5804 u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R Z7012 u44 44) u70 70) u98 98),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1899,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5301⟩,⟨⟨(R u71 Z733 71),(R (R Z7708 u44 44) u98 98),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),Z3572,Z5471⟩,⟨(R u30 Z1078 30),Z2446,Z3863,(R (R Z5634 u32 32) u96 96)⟩,⟨Z1393,(R (R Z2743 u54 54) u61 61),(R (R Z4924 u32 32) u96 96),Z5852⟩⟩,⟨⟨⟨(R u74 Z478 74),(R (R Z7268 u44 44) u98 98),(R u74 Z478 74),(R u74 Z478 74)⟩,(R (R (R Z1974 u70 70) u110 110) u118 118),(R u128 Z3246 128),(R (R Z5348 u32 32) u96 96)⟩,⟨⟨Z780,(R (R Z7752 u28 28) u52 52),Z780,Z780⟩,Z2230,Z3712,(R (R Z5514 u32 32) u96 96)⟩,⟨(R u7 Z1141 7),(R u128 Z2499 128),(R (R Z4261 u32 32) u96 96),(R (R (R Z5650 u32 32) u96 96) u120 120)⟩,⟨(R (R Z1496 u94 94) u125 125),Z2851,(R (R Z4989 u32 32) u96 96),(R (R (R Z6727 u44 44) u68 68) u70 70)⟩⟩,⟨⟨⟨(R (R Z541 u67 67) u73 73),(R (R Z7407 u44 44) u82 82),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R u71 Z2021 71),Z3339,Z5382⟩,⟨⟨(R Z886 u20 20),(R Z7789 u52 52),(R Z886 u20 20),(R Z886 u20 20)⟩,(R Z2292 u100 100),Z3763,(R (R Z5602 u32 32) u96 96)⟩,⟨(R Z1205 u20 20),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z4463 u32 32) u96 96),Z5752⟩,⟨Z1591,(R u57 Z2945 57),Z5206,(R (R (R Z6844 u28 28) u44 44) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),(R (R Z6913 u44 44) u70 70),(R u36 Z159 36),(R u36 Z159 36)⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),(R u57 Z3034 57),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨Z652,(R (R Z7593 u28 28) u44 44),Z652,Z652⟩,(R u57 Z2093 57),Z3488,(R (R Z5432 u32 32) u96 96)⟩,⟨⟨Z1027,(R Z7832 u52 52),Z1027,Z1027⟩,Z2407,Z3830,(R (R (R Z5622 u32 32) u96 96) u120 120)⟩,⟨Z1358,Z2663,Z4866,Z5816⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z7211 u44 44) u82 82),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1920 u69 69) u97 97),(R u128 Z3114 128),Z5320⟩,⟨⟨(R u71 Z742 71),(R Z7734 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2212 u44 44),Z3609,Z5480⟩,⟨(R u30 Z1087 30),Z2451,Z3875,(R (R Z5638 u32 32) u96 96)⟩,⟨(R u84 Z1429 84),(R (R Z2766 u118 118) u125 125),(R (R Z4953 u32 32) u96 96),(R Z5857 u120 120)⟩⟩,⟨⟨⟨(R u74 Z482 74),(R Z7285 u52 52),(R u74 Z482 74),(R u74 Z482 74)⟩,(R u7 Z1981 7),Z3256,Z5363⟩,⟨⟨Z799,(R (R (R Z7764 u28 28) u44 44) u52 52),Z799,Z799⟩,Z2239,Z3722,(R (R (R Z5518 u32 32) u96 96) u120 120)⟩,⟨(R u71 Z1158 71),(R u57 Z2509 57),(R (R Z4371 u32 32) u96 96),Z5710⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z2872 u120 120),Z5027,(R (R Z6762 u52 52) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z7445 u28 28) u98 98),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R u36 Z2036 36),Z3357,Z5390⟩,⟨⟨(R Z940 u20 20),(R Z7794 u52 52),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2306,Z3782,(R (R Z5606 u32 32) u96 96)⟩,⟨Z1235,(R (R (R (R Z2612 u82 82) u98 98) u118 118) u122 122),(R (R Z4771 u32 32) u96 96),(R Z5776 u120 120)⟩,⟨(R Z1601 u96 96),(R u121 Z2956 121),Z5215,(R (R Z6848 u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z6957 u52 52) u70 70) u82 82),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u36 Z1825 36),(R u121 Z3048 121),Z5275⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),(R Z7607 u98 98),(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,(R u121 Z2112 121),Z3500,(R (R Z5436 u32 32) u96 96)⟩,⟨⟨Z1051,(R (R Z7844 u44 44) u52 52),Z1051,Z1051⟩,Z2428,Z3839,(R (R Z5626 u32 32) u96 96)⟩,⟨(R Z1364 u28 28),(R u84 Z2696 84),Z4876,(R Z5832 u120 120)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7249 u28 28) u98 98),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1924,(R Z3121 u122 122),Z5338⟩,⟨⟨(R u71 Z749 71),(R (R Z7742 u28 28) u98 98),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2217,Z3658,Z5502⟩,⟨(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R (R Z2477 u44 44) u46 46) u64 64),Z3883,(R (R Z5642 u32 32) u96 96)⟩,⟨(R u84 Z1440 84),Z2826,(R (R Z4981 u32 32) u96 96),(R Z5861 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u66 Z486 66) 74),(R Z7343 u28 28),(R u74 (R u66 Z486 66) 74),(R u74 (R u66 Z486 66) 74)⟩,(R u7 Z1997 7),(R u128 (R u126 Z3293 126) 128),Z5371⟩,⟨⟨(R Z809 u96 96),(R Z7771 u98 98),(R Z809 u96 96),(R Z809 u96 96)⟩,Z2271,Z3738,Z5557⟩,⟨(R u71 Z1167 71),(R u121 Z2535 121),(R (R Z4439 u32 32) u96 96),Z5716⟩,⟨(R u62 (R u30 Z1520 30) 62),Z2888,Z5056,(R Z6811 u68 68)⟩⟩,⟨⟨⟨(R u74 Z575 74),(R Z7459 u52 52),(R u74 Z575 74),(R u74 Z575 74)⟩,Z2044,Z3378,Z5396⟩,⟨⟨(R u84 Z952 84),(R (R Z7806 u52 52) u98 98),(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z2316 u46 46) u61 61),Z3789,(R (R Z5610 u32 32) u96 96)⟩,⟨(R u57 Z1251 57),(R Z2637 u52 52),(R (R Z4827 u32 32) u96 96),Z5784⟩,⟨(R u1 Z1666 1),(R u121 Z2963 121),(R (R Z5222 u32 32) u96 96),(R (R Z6854 u52 52) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R Z270 u2 2),(R (R (R Z6997 u28 28) u44 44) u70 70),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1879,(R u121 Z3058 121),Z5286⟩,⟨⟨(R u7 Z714 7),(R Z7623 u44 44),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3545,(R (R (R Z5440 u32 32) u96 96) u120 120)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z7850 u44 44),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2440,Z3859,(R (R Z5630 u32 32) u96 96)⟩,⟨Z1375,Z2719,Z4892,Z5841⟩⟩,⟨⟨⟨(R u71 Z369 71),(R (R Z7255 u28 28) u52 52),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1945 u46 46) u54 54),(R (R Z3233 u61 61) u64 64),(R (R Z5344 u32 32) u96 96)⟩,⟨⟨Z765,(R (R (R Z7746 u28 28) u52 52) u98 98),Z765,Z765⟩,Z2223,Z3675,(R (R Z5510 u32 32) u96 96)⟩,⟨(R u7 Z1132 7),Z2489,(R (R Z4069 u32 32) u96 96),(R (R Z5646 u32 32) u96 96)⟩,⟨Z1485,Z2830,(R (R Z4985 u32 32) u96 96),Z5868⟩⟩,⟨⟨⟨Z499,(R (R Z7375 u52 52) u98 98),Z499,Z499⟩,(R u71 Z2013 71),Z3319,Z5378⟩,⟨⟨(R u1 Z823 1),Z7777,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2278,Z3758,(R (R Z5598 u32 32) u96 96)⟩,⟨(R u71 Z1175 71),Z2560,(R (R Z4453 u32 32) u96 96),Z5738⟩,⟨Z1572,(R (R (R Z2904 u52 52) u54 54) u64 64),Z5199,(R (R Z6839 u28 28) u68 68)⟩⟩,⟨⟨⟨Z620,(R (R Z7484 u44 44) u52 52),Z620,Z620⟩,Z2071,Z3386,Z5406⟩,⟨⟨(R u84 Z1005 84),(R (R Z7814 u44 44) u98 98),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R (R Z2342 u110 110) u125 125),Z3806,(R (R (R Z5614 u32 32) u96 96) u120 120)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2647,(R (R Z4832 u32 32) u96 96),Z5790⟩,⟨(R u36 Z1724 36),(R u57 Z3020 57),(R (R Z5238 u32 32) u96 96),(R (R Z6865 u44 44) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z6879 u44 44) u52 52) u68 68),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1808,(R u57 Z3031 57),(R (R Z5243 u32 32) u96 96)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R (R Z7542 u44 44) u82 82) u98 98),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z2083,Z3446,(R Z5416 u120 120)⟩,⟨⟨(R u84 (R Z1021 u68 68) 84),(R Z7827 u44 44),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,Z2402,Z3827,(R (R Z5619 u32 32) u96 96)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z2660,(R (R Z4837 u32 32) u96 96),Z5812⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z7025 u52 52) u70 70),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1900,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5308⟩,⟨⟨(R u71 Z736 71),(R Z7723 u44 44),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3575,Z5472⟩,⟨Z1079,Z2448,Z3864,(R (R (R Z5635 u32 32) u96 96) u120 120)⟩,⟨(R u84 Z1422 84),(R (R Z2744 u54 54) u61 61),Z4935,Z5853⟩⟩,⟨⟨⟨(R u74 Z479 74),(R (R Z7270 u52 52) u98 98),(R u74 Z479 74),(R u74 Z479 74)⟩,(R (R (R (R Z1975 u70 70) u98 98) u110 110) u118 118),(R u128 Z3247 128),(R (R (R Z5349 u32 32) u96 96) u120 120)⟩,⟨⟨Z788,(R (R Z7759 u28 28) u44 44),Z788,Z788⟩,Z2236,Z3713,(R (R Z5515 u32 32) u96 96)⟩,⟨(R u7 Z1146 7),(R u128 Z2500 128),(R (R Z4263 u32 32) u96 96),(R (R (R Z5651 u32 32) u96 96) u120 120)⟩,⟨(R (R Z1497 u94 94) u125 125),Z2862,(R (R Z4990 u32 32) u96 96),(R (R Z6756 u68 68) u98 98)⟩⟩,⟨⟨⟨(R (R Z543 u67 67) u73 73),(R Z7419 u44 44),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,(R u71 Z2022 71),Z3341,Z5384⟩,⟨⟨Z917,Z7790,Z917,Z917⟩,(R Z2293 u100 100),Z3776,(R (R Z5603 u32 32) u96 96)⟩,⟨(R u84 Z1209 84),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z4467 u32 32) u96 96),Z5759⟩,⟨Z1592,(R u57 Z2947 57),(R (R Z5209 u32 32) u96 96),(R (R Z6845 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u20 20),(R Z6920 u70 70),(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,(R (R Z1816 u67 67) u100 100),(R u121 Z3045 121),Z5260⟩,⟨⟨Z654,(R Z7597 u98 98),Z654,Z654⟩,(R u57 Z2095 57),Z3489,(R (R Z5433 u32 32) u96 96)⟩,⟨⟨Z1032,(R Z7833 u44 44),Z1032,Z1032⟩,Z2408,Z3833,(R (R Z5623 u32 32) u96 96)⟩,⟨Z1361,Z2664,Z4868,Z5817⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7225 u52 52),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1921 u69 69),(R u128 Z3115 128),Z5323⟩,⟨⟨(R u71 Z745 71),(R (R Z7737 u28 28) u44 44),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2213 u44 44),Z3610,Z5486⟩,⟨Z1088,Z2452,Z3880,(R (R Z5639 u32 32) u96 96)⟩,⟨Z1430,(R (R Z2767 u118 118) u125 125),Z4964,Z5858⟩⟩,⟨⟨⟨(R u74 (R u66 Z483 66) 74),(R Z7287 u44 44),(R u74 (R u66 Z483 66) 74),(R u74 (R u66 Z483 66) 74)⟩,(R u7 Z1984 7),Z3257,Z5366⟩,⟨⟨(R Z805 u96 96),(R (R Z7765 u28 28) u44 44),(R Z805 u96 96),(R Z805 u96 96)⟩,Z2240,Z3733,(R (R Z5519 u32 32) u96 96)⟩,⟨(R u71 Z1161 71),(R u57 Z2512 57),(R (R Z4425 u32 32) u96 96),Z5712⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z2873 u120 120),Z5040,(R (R Z6777 u52 52) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R Z7449 u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z2038,Z3372,Z5393⟩,⟨⟨(R Z941 u20 20),(R (R Z7799 u44 44) u98 98),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2308,Z3784,(R (R Z5607 u32 32) u96 96)⟩,⟨(R u57 Z1239 57),Z2613,(R (R Z4786 u32 32) u96 96),Z5777⟩,⟨(R Z1602 u96 96),(R u121 Z2957 121),Z5216,(R Z6849 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6980 u52 52) u70 70),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u36 Z1831 36),(R u121 Z3055 121),Z5277⟩,⟨⟨(R u7 Z707 7),(R (R Z7608 u44 44) u98 98),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z2115 121),Z3501,(R (R Z5437 u32 32) u96 96)⟩,⟨⟨Z1053,(R Z7846 u52 52),Z1053,Z1053⟩,Z2429,Z3840,(R (R Z5627 u32 32) u96 96)⟩,⟨(R Z1365 u28 28),(R u84 Z2701 84),Z4882,Z5833⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7250 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1925,Z3211,(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),(R (R Z7743 u28 28) u98 98),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2219,Z3663,Z5505⟩,⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R (R Z2480 u44 44) u46 46) u64 64),Z3884,(R (R Z5643 u32 32) u96 96)⟩,⟨(R Z1443 u96 96),Z2827,(R (R Z4982 u32 32) u96 96),Z5864⟩⟩,⟨⟨⟨(R u74 (R Z489 u73 73) 74),(R (R Z7354 u28 28) u98 98),(R u74 (R Z489 u73 73) 74),(R u74 (R Z489 u73 73) 74)⟩,(R u71 Z2007 71),(R u128 (R u126 Z3302 126) 128),Z5374⟩,⟨⟨(R Z810 u96 96),(R (R Z7772 u44 44) u98 98),(R Z810 u96 96),(R Z810 u96 96)⟩,Z2272,Z3739,Z5575⟩,⟨(R u71 Z1169 71),(R u121 Z2538 121),(R (R Z4445 u32 32) u96 96),Z5723⟩,⟨Z1553,(R (R (R Z2899 u52 52) u54 54) u64 64),Z5193,(R Z6813 u68 68)⟩⟩,⟨⟨⟨(R u74 Z576 74),(R (R Z7464 u44 44) u98 98),(R u74 Z576 74),(R u74 Z576 74)⟩,(R u36 Z2047 36),Z3382,Z5401⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R (R Z7808 u44 44) u98 98),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R (R Z2318 u46 46) u61 61),Z3801,(R (R Z5611 u32 32) u96 96)⟩,⟨(R u121 Z1265 121),Z2642,(R (R Z4828 u32 32) u96 96),Z5785⟩,⟨(R u36 Z1715 36),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5233,(R Z6855 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z317 7),(R (R (R Z6999 u28 28) u52 52) u70 70),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1885,(R u121 Z3059 121),(R Z5289 u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z7641 u52 52),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),Z3546,(R (R Z5441 u32 32) u96 96)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R (R Z7851 u44 44) u52 52),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2441,Z3860,(R (R Z5631 u32 32) u96 96)⟩,⟨Z1389,Z2731,Z4899,(R Z5844 u120 120)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z7256 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1950 u46 46) u54 54),(R (R Z3234 u61 61) u64 64),(R (R Z5345 u32 32) u96 96)⟩,⟨⟨Z771,(R Z7749 u28 28),Z771,Z771⟩,Z2224,Z3707,(R (R Z5511 u32 32) u96 96)⟩,⟨(R u7 Z1135 7),(R u128 Z2490 128),(R (R Z4071 u32 32) u96 96),(R (R (R Z5647 u32 32) u96 96) u120 120)⟩,⟨Z1487,Z2836,(R (R Z4986 u32 32) u96 96),(R Z5869 u120 120)⟩⟩,⟨⟨⟨Z503,(R Z7390 u52 52),Z503,Z503⟩,(R u71 Z2016 71),Z3326,(R Z5379 u120 120)⟩,⟨⟨Z871,(R Z7778 u44 44),Z871,Z871⟩,Z2284,Z3759,(R (R Z5599 u32 32) u96 96)⟩,⟨Z1182,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4455 u32 32) u96 96),Z5741⟩,⟨(R Z1574 u32 32),(R u57 Z2939 57),Z5200,(R (R (R Z6840 u28 28) u68 68) u98 98)⟩⟩,⟨⟨⟨Z628,(R (R Z7510 u52 52) u82 82),Z628,Z628⟩,(R (R Z2077 u100 100) u120 120),Z3388,(R Z5409 u120 120)⟩,⟨⟨(R u84 Z1014 84),(R (R Z7815 u52 52) u98 98),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R (R Z2344 u110 110) u125 125),Z3808,(R (R Z5615 u32 32) u96 96)⟩,⟨Z1288,Z2651,(R (R Z4833 u32 32) u96 96),Z5794⟩,⟨(R u36 Z1726 36),(R u57 Z3021 57),(R (R Z5239 u32 32) u96 96),(R (R Z6867 u52 52) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6881 u52 52) u68 68),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),(R u57 Z3032 57),(R (R (R Z5244 u32 32) u96 96) u120 120)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z7557 u44 44) u82 82),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u57 Z2086 57),Z3469,(R (R Z5418 u32 32) u96 96)⟩,⟨⟨(R u84 (R (R Z1022 u68 68) u82 82) 84),(R (R Z7828 u44 44) u52 52),(R u84 (R (R Z1022 u68 68) u82 82) 84),(R u84 (R (R Z1022 u68 68) u82 82) 84)⟩,Z2403,Z3828,(R (R Z5620 u32 32) u96 96)⟩,⟨Z1341,Z2661,Z4852,(R Z5814 u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z7027 u44 44) u70 70),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1905,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5314 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R Z7728 u44 44) u52 52),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2189,Z3579,Z5476⟩,⟨(R u30 Z1081 30),Z2449,Z3866,(R (R Z5636 u32 32) u96 96)⟩,⟨Z1424,Z2761,(R (R Z4939 u32 32) u96 96),(R Z5854 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u66 Z480 66) 74),Z7273,(R u74 (R u66 Z480 66) 74),(R u74 (R u66 Z480 66) 74)⟩,(R (R (R (R Z1976 u70 70) u98 98) u110 110) u118 118),Z3254,(R (R Z5350 u32 32) u96 96)⟩,⟨⟨Z795,(R (R Z7761 u28 28) u52 52),Z795,Z795⟩,Z2237,Z3716,(R (R Z5516 u32 32) u96 96)⟩,⟨(R u7 Z1148 7),(R Z2502 u110 110),(R (R Z4317 u32 32) u96 96),(R (R Z5652 u32 32) u96 96)⟩,⟨(R (R Z1498 u94 94) u125 125),Z2863,Z5010,(R Z6757 u68 68)⟩⟩,⟨⟨⟨Z546,(R Z7440 u44 44),Z546,Z546⟩,(R u71 Z2023 71),Z3351,Z5388⟩,⟨⟨Z935,(R Z7791 u44 44),Z935,Z935⟩,(R Z2294 u100 100),Z3778,(R (R Z5604 u32 32) u96 96)⟩,⟨(R u84 Z1220 84),(R (R (R Z2610 u82 82) u98 98) u122 122),(R (R Z4738 u32 32) u96 96),Z5761⟩,⟨Z1594,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5212,(R (R (R Z6846 u28 28) u52 52) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6926 u70 70),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u36 Z1819 36),(R u121 Z3046 121),Z5261⟩,⟨⟨(R u30 Z666 30),(R Z7603 u52 52),(R u30 Z666 30),(R u30 Z666 30)⟩,(R u57 Z2097 57),Z3491,(R (R Z5434 u32 32) u96 96)⟩,⟨⟨Z1044,(R Z7835 u52 52),Z1044,Z1044⟩,Z2413,Z3835,(R (R Z5624 u32 32) u96 96)⟩,⟨(R Z1362 u28 28),Z2665,Z4869,Z5821⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7244 u44 44),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1922 u69 69) u97 97),(R u128 Z3116 128),Z5325⟩,⟨⟨(R u71 Z746 71),(R (R Z7739 u28 28) u52 52),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2214 u44 44),Z3611,Z5492⟩,⟨(R (R (R Z1123 u70 70) u82 82) u94 94),Z2454,Z3881,(R (R (R Z5640 u32 32) u96 96) u120 120)⟩,⟨(R u84 Z1434 84),(R (R Z2770 u118 118) u125 125),(R (R Z4966 u32 32) u96 96),Z5859⟩⟩,⟨⟨⟨(R u74 (R u66 Z484 66) 74),(R (R Z7288 u44 44) u52 52),(R u74 (R u66 Z484 66) 74),(R u74 (R u66 Z484 66) 74)⟩,(R u7 Z1986 7),(R Z3263 u125 125),Z5367⟩,⟨⟨(R Z807 u96 96),(R (R Z7768 u28 28) u52 52),(R Z807 u96 96),(R Z807 u96 96)⟩,Z2241,Z3735,(R (R Z5520 u32 32) u96 96)⟩,⟨(R u71 Z1163 71),(R u57 Z2518 57),(R (R Z4429 u32 32) u96 96),(R Z5714 u120 120)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z2875 u120 120),Z5045,(R (R (R Z6802 u44 44) u68 68) u82 82)⟩⟩,⟨⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z7450 u28 28),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R u36 Z2041 36),Z3373,(R Z5394 u120 120)⟩,⟨⟨(R Z942 u20 20),(R (R Z7801 u52 52) u98 98),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2310,Z3786,(R (R Z5608 u32 32) u96 96)⟩,⟨(R u57 Z1248 57),(R Z2634 u52 52),(R (R Z4800 u32 32) u96 96),Z5781⟩,⟨(R Z1603 u96 96),(R u121 Z2961 121),Z5218,(R Z6851 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),(R (R Z6990 u52 52) u70 70),(R Z268 u2 2),(R Z268 u2 2)⟩,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z3056 121),Z5279⟩,⟨⟨(R u7 Z710 7),(R (R Z7610 u52 52) u98 98),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2121 121),Z3505,(R (R Z5438 u32 32) u96 96)⟩,⟨⟨Z1058,Z7847,Z1058,Z1058⟩,Z2438,Z3854,(R (R Z5628 u32 32) u96 96)⟩,⟨(R Z1366 u28 28),(R u84 Z2707 84),(R Z4886 u120 120),(R Z5835 u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z7253 u28 28) u44 44),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1928,Z3231,(R (R Z5342 u32 32) u96 96)⟩,⟨⟨Z754,(R (R (R Z7744 u28 28) u44 44) u98 98),Z754,Z754⟩,Z2220,Z3672,(R Z5506 u120 120)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),Z2487,Z3885,(R (R (R Z5644 u32 32) u96 96) u120 120)⟩,⟨Z1447,Z2828,(R (R Z4983 u32 32) u96 96),(R Z5866 u120 120)⟩⟩,⟨⟨⟨Z493,(R Z7356 u28 28),Z493,Z493⟩,(R u71 Z2010 71),(R u128 (R (R Z3315 u96 96) u120 120) 128),Z5375⟩,⟨⟨(R u1 Z814 1),(R (R Z7774 u52 52) u98 98),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2274,Z3754,(R Z5584 u120 120)⟩,⟨(R u71 Z1171 71),(R u121 Z2544 121),(R (R Z4447 u32 32) u96 96),Z5730⟩,⟨Z1566,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5195 u32 32) u96 96),(R (R Z6814 u44 44) u68 68)⟩⟩,⟨⟨⟨(R u74 Z585 74),(R (R Z7466 u52 52) u98 98),(R u74 Z585 74),(R u74 Z585 74)⟩,Z2050,Z3384,Z5403⟩,⟨⟨(R u84 Z1001 84),(R (R Z7810 u52 52) u98 98),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R Z2319 u46 46) u61 61),Z3803,(R (R Z5612 u32 32) u96 96)⟩,⟨(R u121 Z1268 121),Z2643,(R (R Z4830 u32 32) u96 96),(R Z5786 u120 120)⟩,⟨Z1720,Z3018,(R (R Z5236 u32 32) u96 96),(R (R (R Z6859 u44 44) u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z320 71),(R (R Z7001 u70 70) u98 98),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1888,(R u121 Z3060 121),Z5290⟩,⟨⟨(R u7 Z722 7),(R Z7658 u52 52),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z2160 u10 10) u44 44) u58 58),Z3550,(R (R Z5442 u32 32) u96 96)⟩,⟨Z1076,Z2443,Z3861,(R (R Z5632 u32 32) u96 96)⟩,⟨Z1390,(R (R Z2740 u54 54) u61 61),(R Z4901 u120 120),Z5848⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7265 u98 98),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R Z3235 u61 61) u64 64),(R (R Z5346 u32 32) u96 96)⟩,⟨⟨Z776,(R (R Z7750 u28 28) u44 44),Z776,Z776⟩,Z2225,Z3708,(R (R Z5512 u32 32) u96 96)⟩,⟨(R u7 Z1137 7),(R u128 Z2497 128),(R (R Z4203 u32 32) u96 96),(R (R Z5648 u32 32) u96 96)⟩,⟨Z1490,Z2838,(R (R Z4987 u32 32) u96 96),Z5871⟩⟩,⟨⟨⟨Z514,(R Z7392 u44 44),Z514,Z514⟩,(R u71 Z2018 71),Z3335,Z5380⟩,⟨⟨Z873,(R Z7780 u52 52),Z873,Z873⟩,(R Z2289 u100 100),Z3760,(R (R Z5600 u32 32) u96 96)⟩,⟨Z1198,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z4459 u32 32) u96 96) u120 120),Z5748⟩,⟨(R Z1577 u32 32),(R u57 Z2940 57),Z5202,(R (R Z6841 u28 28) u68 68)⟩⟩,⟨⟨⟨Z629,(R (R Z7520 u52 52) u82 82),Z629,Z629⟩,(R (R Z2079 u100 100) u120 120),Z3422,Z5411⟩,⟨⟨(R u84 (R (R Z1017 u68 68) u82 82) 84),(R (R Z7817 u52 52) u98 98),(R u84 (R (R Z1017 u68 68) u82 82) 84),(R u84 (R (R Z1017 u68 68) u82 82) 84)⟩,(R (R Z2345 u110 110) u125 125),Z3823,(R (R Z5616 u32 32) u96 96)⟩,⟨(R u30 Z1293 30),Z2655,(R (R Z4834 u32 32) u96 96),(R Z5799 u120 120)⟩,⟨Z1729,(R u57 Z3022 57),(R (R Z5240 u32 32) u96 96),(R (R Z6872 u52 52) u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17632 ok17632)
