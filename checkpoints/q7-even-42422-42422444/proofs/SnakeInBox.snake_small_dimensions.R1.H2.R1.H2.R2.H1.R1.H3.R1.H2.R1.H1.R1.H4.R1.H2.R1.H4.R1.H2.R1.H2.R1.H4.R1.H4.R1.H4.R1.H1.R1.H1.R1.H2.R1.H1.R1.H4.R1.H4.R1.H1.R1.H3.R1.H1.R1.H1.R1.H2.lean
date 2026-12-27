import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771235934236) (lf 57349) (lf 57349)) (node (lf 12215238823) (lf 963875879145439272) (lf 12215238823) (lf 12215238823)) (node (lf 129755929673868) (lf 9150666030031676768320) (lf 129755929673868) (lf 129755929673868)) (node (lf 13577312605488510992432) (lf 8781316788803793485836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1155085) (lf 7114014731) (lf 1155085) (lf 1155085)) (node (lf 909359) (lf 1080958476085575724) (lf 909359) (lf 909359)) (node (lf 9076798002144061571222) (lf 1026938369630568534) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056429) (lf 909828291610361904) (lf 2056429) (lf 2056429))) (node (node (lf 1252047976952643590) (lf 131948912394251) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1107986675685179542) (lf 8855301946572114755638) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123710025195735) (lf 1130488178260787212) (lf 123710025195735) (lf 123710025195735)) (lf 3244321)) (node (node (lf 720662262378037388) (lf 8043681221830785957916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940559313576148996) (lf 117654589980730) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738633) (lf 1071947978631921702) (lf 66527500738633) (lf 66527500738633)) (lf 3359067))) (node (node (node (lf 1204363) (lf 9329000488) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 963886874261880872) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 123158724919368) (lf 16040845519) (lf 16040845519)) (node (lf 13651122103079349665842) (lf 7453178241490100633620) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302667) (lf 1080969473014235200) (lf 1302667) (lf 1302667)) (node (lf 11216124835161333678124) (lf 9150485875051465343020) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14564384969) (lf 119853881802842) (lf 14564384969) (lf 14564384969)) (node (lf 1157561459784024256) (lf 1071978769453793374) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14563942551) (lf 1080949679992406044) (lf 14563942551) (lf 14563942551)) (node (lf 3959840795) (lf 9150539923744552026166) (lf 3959840795) (lf 3959840795)) (node (lf 9445746397716005191840) (lf 1130525562193559572) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309867)) (node (node (lf 19327877153) (lf 1008923974744850460) (lf 19327877153) (lf 19327877153)) (node (lf 125908377182341) (lf 7114375226) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084363) (lf 138003608961118) (lf 61030211084363) (lf 61030211084363)) (lf 3408231))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 1117012562409111592) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134419) (lf 963886875335639124) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 828750302701420570) (lf 991351) (lf 991351))) (node (node (lf 1812111379) (lf 116555346771975) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 9150566939844758159404) (lf 3959840803) (lf 3959840803)) (node (lf 51133398212635) (lf 1080989262411546724) (lf 51133398212635) (lf 51133398212635)) (lf 3178765)) (node (node (lf 972878684649324680) (lf 7822239228152575868956) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 450607) (lf 1026920777712959542) (lf 450607) (lf 450607)) (node (lf 107598382910851810972958756) (lf 765696606900404250) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3277119)) (node (node (lf 2886000675) (lf 8855464061865049227292) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 1008922877649125440) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194661) (lf 1130534363923857512) (lf 7584194661) (lf 7584194661)) (lf 3506547))) (node (node (node (lf 1188972292462395396) (lf 1116992771199516683) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 7896026213243641315372) (lf 130303739076749) (lf 130303739076749)) (node (lf 972894631594852500) (lf 8855464092651374805076) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1693419988264583256) (lf 6494019617145101828134) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1243039678052057092) (lf 131956428636171) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3691405351) (lf 963870381587251254) (lf 3691405351) (lf 3691405351)) (node (lf 6241869909) (lf 1130480481410842632) (lf 6241869909) (lf 6241869909)) (lf 3326229)) (node (node (lf 981871590588432522) (lf 85768752545820) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644342851) (lf 963880277192015930) (lf 6644342851) (lf 6644342851)) (node (lf 13208400238713586335782) (lf 1130531060557086752) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3211601)) (node (node (lf 125905692565637) (lf 100062403674152) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 8855419045659984740416) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960551) (lf 8560199052099731406856) (lf 7449960551) (lf 7449960551)) (lf 3506557)))) (node (node (node (node (lf 548869) (lf 3892641803) (lf 548869) (lf 548869)) (node (lf 57727112241189) (lf 105559961894952) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 8412670170690432434248) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 8560027917512914272268) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1206988890263601156) (lf 136347495383051) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11745452199) (lf 7896071249239915102252) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 1080981565830119510) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941725) (lf 8781532981377116962864) (lf 1941725) (lf 1941725))) (node (node (lf 12282159251) (lf 136348770959466) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 8043681236124437119030) (lf 16711622839) (lf 16711622839)) (node (lf 8265145767599913156766) (lf 1130496974353940492) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162407)) (node (node (lf 990879889489035404) (lf 900805694495195164) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907571876035) (lf 119853881704506) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642281) (lf 1130511270018580522) (lf 66528037642281) (lf 66528037642281)) (lf 3490139))) (node (node (node (lf 1597587) (lf 136347495235595) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 116555346772008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 184725470298184) (lf 1026930673049174088) (lf 184725470298184) (lf 184725470298184)) (node (lf 2023603) (lf 8781442893991406600212) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 981894679258415176) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 954857686116761644) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101272277) (lf 9150666044325327929434) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 8781695121958818873412) (lf 3227907) (lf 3227907))) (node (node (lf 10805747849) (lf 7084324429206577840156) (lf 10805747849) (lf 10805747849)) (node (lf 4094124077) (lf 9150548930943806783542) (lf 4094124077) (lf 4094124077)) (node (lf 6913040483) (lf 1130493676490096662) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 15100813471) (lf 1008926173768138780) (lf 15100813471) (lf 15100813471)) (node (lf 14430101705) (lf 136347495776314) (lf 14430101705) (lf 14430101705)) (node (lf 61030076801067) (lf 138004682702958) (lf 61030076801067) (lf 61030076801067)) (lf 3391851))) (node (node (node (lf 13221568645) (lf 963870385144250422) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 131956428636200) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 8412697198885266473044) (lf 51132995625029) (lf 51132995625029)) (node (lf 974951) (lf 828759098794573850) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 123159664746582) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 1117015864433901612) (lf 1466515) (lf 1466515)) (node (lf 50033349713947) (lf 136347495776358) (lf 50033349713947) (lf 50033349713947)) (lf 3293453)) (node (node (lf 50029725442067) (lf 8412535038512355262492) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362477601) (lf 1116992771199942710) (lf 4362477601) (lf 4362477601)) (node (lf 130307766132901) (lf 1130511268944838682) (lf 130307766132901) (lf 130307766132901)) (lf 3473729)) (node (node (lf 15235063971) (lf 864785690750451752) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 8855392024062220468288) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974509) (lf 828752500516749320) (lf 1974509) (lf 1974509)) (lf 3424633))) (node (node (node (lf 1188989886728839174) (lf 109960491499578) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1062944631225090188) (lf 819749697026965548) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775720983) (lf 1117009263874326612) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058410315186360) (lf 8781442903887011250214) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312403) (lf 125351439925259) (lf 10537312403) (lf 10537312403)) (node (lf 7986405415) (lf 100062403706934) (lf 7986405415) (lf 7986405415)) (node (lf 14832853205) (lf 1130491476527284232) (lf 14832853205) (lf 14832853205)) (lf 3277079)) (node (node (lf 33537319477275) (lf 7379562406379015110684) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235326147) (lf 109958008471610) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 1130500274499485732) (lf 66527500755045) (lf 66527500755045)) (lf 3342673)) (node (node (lf 56627600613411) (lf 105557411708968) (lf 56627600613411) (lf 56627600613411)) (node (lf 13893198019) (lf 123158188081216) (lf 13893198019) (lf 13893198019)) (node (lf 16108085454) (lf 5682263784414951669772) (lf 16108085454) (lf 16108085454)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 109960491499560) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 954873077803057192) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 1008923977697640520) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731804336) (lf 7231889365801174908940) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 11611119757) (lf 123158187737099) (lf 11611119757) (lf 11611119757)) (node (lf 1450033) (lf 864785693300752428) (lf 1450033) (lf 1450033)) (node (lf 1549304248486494280) (lf 1026943874973335642) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 909407) (lf 972885284000301124) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 819740897712603164) (lf 14429905047) (lf 14429905047)) (node (lf 1581241) (lf 8855337975369133785142) (lf 1581241) (lf 1581241)) (node (lf 1004422578034032798) (lf 1130534357749841932) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309863)) (node (node (lf 10671579287) (lf 8043735265026314502172) (lf 10671579287) (lf 10671579287)) (node (lf 14295834821) (lf 15033221178) (lf 14295834821) (lf 14295834821)) (node (lf 132506789388489) (lf 1130534359763107882) (lf 132506789388489) (lf 132506789388489)) (lf 3514795))) (node (node (node (lf 872488965) (lf 94561892663307) (lf 872488965) (lf 872488965)) (node (lf 95669055742090) (lf 123159664312360) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107603027) (lf 1080973869248725064) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 8560009908611962896406) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 109960491778120) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 8412679162496524402732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930377) (lf 1117018066946818148) (lf 136904298930377) (lf 136904298930377)) (lf 3482023)) (node (node (lf 14563844233) (lf 8412490002516081475612) (lf 14563844233) (lf 14563844233)) (node (lf 4094009373) (lf 981884781439172662) (lf 4094009373) (lf 4094009373)) (node (lf 6913024067) (lf 138001058545686) (lf 6913024067) (lf 6913024067)) (lf 3244337)) (node (node (lf 123708011454621) (lf 8855419025868775440412) (lf 123708011454621) (lf 123708011454621)) (node (lf 14362935490) (lf 1008916280579260480) (lf 14362935490) (lf 14362935490)) (node (lf 13355938164705535475754) (lf 1130525565817438282) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539307))) (node (node (node (lf 11074183301) (lf 123157517262902) (lf 11074183301) (lf 11074183301)) (node (lf 90673421184014633310388236) (lf 1117018059967332392) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 102762974726248130400632900) (lf 9150566961834990714964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 7969903251635556663322) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 123159933182042) (lf 12013756563) (lf 12013756563)) (node (lf 12013838485) (lf 1080958476085936172) (lf 12013838485) (lf 12013838485)) (node (lf 122610245066955) (lf 137999447662624) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 10404368996933625331722) (lf 9150404801462079504412) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 106115221553312) (lf 981890277923356730) (lf 106115221553312) (lf 106115221553312)) (node (lf 1044961022799544484) (lf 1130534358689366042) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3195205)) (node (node (lf 1351717) (lf 1026915279751708712) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 8412679173491640680512) (lf 15638143177) (lf 15638143177)) (node (lf 1941677) (lf 828759097586614280) (lf 1941677) (lf 1941677)) (lf 3539321))) (node (node (node (lf 106507) (lf 15032860679) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 864785690750566444) (lf 3288719399) (lf 3288719399)) (node (lf 14967054551) (lf 8412697199984778100822) (lf 14967054551) (lf 14967054551)) (node (lf 2056411) (lf 999900283486847014) (lf 2056411) (lf 2056411))) (node (node (lf 1220741) (lf 1117018059967332363) (lf 1220741) (lf 1220741)) (node (lf 101717107859607) (lf 7379562420672666271798) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843421) (lf 1130500272620437512) (lf 1843421) (lf 1843421)) (lf 3195163)) (node (node (lf 51129505521685) (lf 1008911880116764700) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161633475) (lf 963886874261880890) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 1130531060825522212) (lf 62129454243913) (lf 62129454243913)) (lf 3490133)) (node (node (lf 56628540203047) (lf 15032860712) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906463941) (lf 1026926275271098432) (lf 15906463941) (lf 15906463941)) (node (lf 131957436039342) (lf 6272559594774731063308) (lf 131957436039342) (lf 131957436039342)) (lf 85771235426332)))) (node (node (node (node (lf 1138821) (lf 125353654517800) (lf 1138821) (lf 1138821)) (node (lf 10920940892388331929636) (lf 109958008471592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966972619) (lf 1008926176720928840) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 828759097855049740) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 105562445234240) (lf 1187979) (lf 1187979)) (node (lf 62126769446957) (lf 1008916279237083180) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622509769) (lf 1117015867520909402) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249018049) (lf 999917876880851032) (lf 17249018049) (lf 17249018049))) (node (node (lf 10134659209) (lf 954848888546983964) (lf 10134659209) (lf 10134659209)) (node (lf 4094124083) (lf 1008922876978036790) (lf 4094124083) (lf 4094124083)) (node (lf 141302345490593) (lf 1130494775867523092) (lf 141302345490593) (lf 141302345490593)) (lf 3162411)) (node (node (lf 1318945) (lf 954848890023739420) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 125351171489850) (lf 125907571875973) (lf 125907571875973)) (node (lf 131957033566408) (lf 1130522265537675312) (lf 131957033566408) (lf 131957033566408)) (lf 3457381))) (node (node (node (lf 1409392645) (lf 94567328956460) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1026940568519524392) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 9150666034429723279432) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 8560081966206000955414) (lf 991349) (lf 991349))) (node (node (lf 11879587985) (lf 123159530528852) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564863632) (lf 1008926174841880620) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9150593986187843240136) (lf 136354475212906) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3227913)) (node (node (lf 14564139145) (lf 9150359765465805717532) (lf 14564139145) (lf 14564139145)) (node (lf 4362526767) (lf 123157516959798) (lf 4362526767) (lf 4362526767)) (node (lf 1876069) (lf 1130534358420930582) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 8265006124671624773776) (lf 123155772162076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973286981) (lf 8855337980866691924032) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1130534362850115672) (lf 1941613) (lf 1941613)) (lf 3457393))) (node (node (node (lf 73735) (lf 100064887095350) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 819749694074175532) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 1080987070099226708) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 8560054952304818077732) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509587) (lf 119853613269003) (lf 46731190509587) (lf 46731190509587)) (node (lf 101167016476820) (lf 9150666019036560490540) (lf 101167016476820) (lf 101167016476820)) (node (lf 9224371956933029609626) (lf 138001863581764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178773)) (node (node (lf 711654513434574986) (lf 963856087936090140) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027619828400288) (lf 105560230330426) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 61029808365607) (lf 1130500274231050272) (lf 61029808365607) (lf 61029808365607)) (lf 3162443)) (node (node (lf 125905692565667) (lf 900819985864507432) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595131529) (lf 1008926176184057920) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856929871) (lf 1044936277747367944) (lf 62129856929871) (lf 62129856929871)) (lf 3391869))) (node (node (node (lf 1155211) (lf 125353654517818) (lf 1155211) (lf 1155211)) (node (lf 385067) (lf 123156845510700) (lf 385067) (lf 385067)) (node (lf 14967038163) (lf 123159664443478) (lf 14967038163) (lf 14967038163)) (node (lf 892989) (lf 8560081977201117233194) (lf 892989) (lf 892989))) (node (node (lf 14295474325) (lf 131948912361483) (lf 14295474325) (lf 14295474325)) (node (lf 828762948696850582) (lf 1008911881861595190) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810589) (lf 1130531058946473992) (lf 1810589) (lf 1810589)) (lf 3375389)) (node (node (lf 88521223397525) (lf 8855301932278463594524) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 116555346772026) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273269289) (lf 101166210785318) (lf 57731273269289) (lf 57731273269289)) (lf 3211609)) (node (node (lf 88859811120685952352403462) (lf 131948912001064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832672909) (lf 1080969471202213952) (lf 14832672909) (lf 14832672909)) (node (lf 62129856913457) (lf 7453151215494289850380) (lf 62129856913457) (lf 62129856913457)) (lf 864776894657298439))))) (node (node (node (node (node (lf 90117) (lf 85771235967004) (lf 90117) (lf 90117)) (node (lf 100067236438178) (lf 981890277923356712) (lf 100067236438178) (lf 100067236438178)) (node (lf 129757137682572) (lf 7896161336625625464904) (lf 129757137682572) (lf 129757137682572)) (node (lf 132507192074417) (lf 6272586616372495335436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 24740957888517) (lf 9329000506) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879702699) (lf 1116987273641410604) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1026938369899003990) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 999900284157935664) (lf 2056413) (lf 2056413))) (node (node (lf 10256777044238822162438) (lf 131950724382826) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107986125593821334) (lf 9150449851752004452406) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025162959) (lf 1130491476795719692) (lf 123710025162959) (lf 123710025162959)) (lf 3277089)) (node (node (lf 990879889489084564) (lf 1008916278163341340) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940565910847266820) (lf 123159932780602) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 66527500738601) (lf 1130534359494672422) (lf 66527500738601) (lf 66527500738601)) (lf 3391835))) (node (node (node (lf 1335435) (lf 131948911853575) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 981901273039798312) (lf 58827026571307) (lf 58827026571307)) (node (lf 22549217352) (lf 123158724952136) (lf 22549217352) (lf 22549217352)) (node (lf 2056439) (lf 828750302298767380) (lf 2056439) (lf 2056439))) (node (node (lf 1433739) (lf 1116998268757737483) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678120) (lf 8043735273822407524396) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16711885015) (lf 1080983764853375066) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 1071984267011932264) (lf 3162371) (lf 3162371))) (node (node (lf 12416376969) (lf 1116978477548240924) (lf 12416376969) (lf 12416376969)) (node (lf 3959775259) (lf 8043744286519220420662) (lf 3959775259) (lf 3959775259)) (node (lf 1153045214564941984) (lf 1130534358286712852) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375405)) (node (node (lf 106113677910173) (lf 8412679153700431380508) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670170696942895236) (lf 131948912361530) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084331) (lf 127555697811560) (lf 61030211084331) (lf 61030211084331)) (lf 3424615))) (node (node (node (lf 9463472261) (lf 100064886734902) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 125359358771240) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 963886875604074580) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 828753601236353050) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 116555346771979) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 1026943871886327852) (lf 3959840787) (lf 3959840787)) (node (lf 52232909905995) (lf 1117018059967381604) (lf 52232909905995) (lf 52232909905995)) (lf 3195149)) (node (node (lf 972878685320429704) (lf 7896026204447548293148) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1432179869768663086) (lf 1080963973644075062) (lf 1432179869768663086) (lf 1432179869768663086)) (node (lf 107598678076771388835266596) (lf 1130496975293464602) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309887)) (node (node (lf 11208532131) (lf 1116978477548781596) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 8412670166292385923136) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 5460866824533992112136) (lf 7584194605) (lf 7584194605)) (lf 3252619))) (node (node (node (lf 1188989884648439812) (lf 1116992772475125814) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 792728653582860428) (lf 8043600165833586163756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990909030104334484) (lf 9150611997831264501844) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988130267224) (lf 828755801064947750) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10537312403) (lf 136354475212811) (lf 10537312403) (lf 10537312403)) (node (lf 3691405335) (lf 981884780365168694) (lf 3691405335) (lf 3691405335)) (node (lf 6241869853) (lf 1130484879457419272) (lf 6241869853) (lf 6241869853)) (lf 3162391)) (node (node (lf 1286173) (lf 85769020981276) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 981894675969933370) (lf 1614019) (lf 1614019)) (node (lf 13208400242012188368934) (lf 1130534359092019232) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3244369)) (node (node (lf 15369281669) (lf 100062672109608) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500754599946) (lf 9150566950839874437184) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61030076833871) (lf 8560262102494514708488) (lf 61030076833871) (lf 61030076833871)) (lf 3539325)))) (node (node (node (node (lf 155655) (lf 9328607272) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 105560230330408) (lf 26940786663433) (lf 26940786663433)) (node (lf 647243) (lf 954873079011115080) (lf 647243) (lf 647243)) (node (lf 9445818464107210014896) (lf 828753600296828940) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 95118293049477) (lf 136348770959418) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 8043645201829859950636) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 1080981565830152278) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754267504860) (lf 8560262124484747264048) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14429642899) (lf 1117024657037197323) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 1008916279908171830) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708973726) (lf 1130500272888872972) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211559)) (node (node (lf 10805829787) (lf 8855337961075482624028) (lf 10805829787) (lf 10805829787)) (node (lf 14295802051) (lf 1080983764853276730) (lf 14295802051) (lf 14295802051)) (node (lf 62129453998121) (lf 1130514568553513002) (lf 62129453998121) (lf 62129453998121)) (lf 3162463))) (node (node (node (lf 1597603) (lf 136348770959400) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 1080980466318344232) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 22549495880) (lf 8855464086054305038408) (lf 22549495880) (lf 22549495880)) (node (lf 2056419) (lf 1071957876316946452) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 123158724673543) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 8855392013067104190508) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762026697) (lf 125359358787684) (lf 136903762026697) (lf 136903762026697)) (node (lf 3285391) (lf 8781695125257353756746) (lf 3285391) (lf 3285391))) (node (node (lf 12416458901) (lf 7822194192156302082076) (lf 12416458901) (lf 12416458901)) (node (lf 4094124061) (lf 1008926175512969270) (lf 4094124061) (lf 4094124061)) (node (lf 7181475939) (lf 1130494776001740822) (lf 7181475939) (lf 7181475939)) (lf 3522861)) (node (node (lf 10805813393) (lf 8412697168098940895260) (lf 10805813393) (lf 10805813393)) (node (lf 14430101699) (lf 1117024657037197370) (lf 14430101699) (lf 14430101699)) (node (lf 61030076604459) (lf 1130514570298343492) (lf 61030076604459) (lf 61030076604459)) (lf 3441003))) (node (node (node (lf 10000375941) (lf 981884780365135883) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 136354475212840) (lf 59926672416805) (lf 59926672416805)) (node (lf 51133264076869) (lf 981901273845153876) (lf 51133264076869) (lf 51133264076869)) (node (lf 974935) (lf 1044936278955327514) (lf 974935) (lf 974935))) (node (node (lf 10403094675) (lf 1026938372113596502) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1026915280154820652) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955625000986) (lf 1117024657037197414) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326221)) (node (node (lf 50031738724379) (lf 819740900933943324) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187618913386528) (lf 900825483422728250) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 128108474179749) (lf 1130514567479771162) (lf 128108474179749) (lf 128108474179749)) (lf 3522881)) (node (node (lf 11476983971) (lf 900814488306286632) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 9150539929242110165056) (lf 14564270277) (lf 14564270277)) (node (lf 16175177901) (lf 828753600028393480) (lf 16175177901) (lf 16175177901)) (lf 3449251))) (node (node (node (lf 13490069641) (lf 116557561364538) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693858444) (lf 819749697295401004) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104422856315822162) (lf 1080980466318524500) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1153058410315055288) (lf 882806693175001126) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14295408787) (lf 125353654567012) (lf 14295408787) (lf 14295408787)) (node (lf 7986405399) (lf 100062672142390) (lf 7986405399) (lf 7986405399)) (node (lf 1810651) (lf 1130493675550572552) (lf 1810651) (lf 1810651)) (lf 3293463)) (node (node (lf 15944730714125) (lf 7822284264148849655836) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 109958276907066) (lf 1663171) (lf 1663171)) (node (lf 57731273498697) (lf 138001058660388) (lf 57731273498697) (lf 57731273498697)) (lf 3375445)) (node (node (lf 30239724216359) (lf 109955995090984) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698537163) (lf 1080987068757049408) (lf 14698537163) (lf 14698537163)) (node (lf 16108085422) (lf 5903624713299868942348) (lf 16108085422) (lf 16108085422)) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 119856096297000) (lf 548883) (lf 548883)) (node (lf 57727649128485) (lf 963880277192015912) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 8412679177889687191624) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011597586608) (lf 7453250294686092181516) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 6346382602072256233604) (lf 1026926274868150283) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622121) (lf 864785693569187884) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709622509781) (lf 123159932878938) (lf 123709622509781) (lf 123709622509781)) (node (lf 210014640652382) (lf 1044942878038360132) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118209782145171) (lf 85765799608348) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711688377) (lf 9150485880549023481910) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212065) (lf 1130485979774369812) (lf 123710025212065) (lf 123710025212065)) (lf 3408169)) (node (node (lf 14966579355) (lf 1008922875233206300) (lf 14966579355) (lf 14966579355)) (node (lf 15369576645) (lf 15033253946) (lf 15369576645) (lf 15369576645)) (node (lf 136904835899593) (lf 101166881873968) (lf 136904835899593) (lf 136904835899593)) (lf 3375461))) (node (node (node (lf 1409359877) (lf 94567328596012) (lf 1409359877) (lf 1409359877)) (node (lf 94569476931722) (lf 1026938369496236072) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 1117002666804559944) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 828753600967917590) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 1080973871060746312) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880044) (lf 963864885103083564) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101272265) (lf 15033253990) (lf 15101272265) (lf 15101272265)) (lf 3514795)) (node (node (lf 14564139157) (lf 774704904660156444) (lf 14564139157) (lf 14564139157)) (node (lf 4362559543) (lf 8855419040162426601526) (lf 4362559543) (lf 4362559543)) (node (lf 6913024035) (lf 1130514567211335702) (lf 6913024035) (lf 6913024035)) (lf 3260721)) (node (node (lf 12953329809) (lf 9150566931048665137180) (lf 12953329809) (lf 12953329809)) (node (lf 14362984648) (lf 8412616123096857378880) (lf 14362984648) (lf 14362984648)) (node (lf 13355938164705535279146) (lf 1130531063375659082) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 1026920777309929483) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 131948912361512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632852) (lf 1026943874570682452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 828753601639006240) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1026940568519524359) (lf 14161240211) (lf 14161240211)) (node (lf 12416491669) (lf 1116987273641771052) (lf 12416491669) (lf 12416491669)) (node (lf 122610245001371) (lf 137999716098084) (lf 122610245001371) (lf 122610245001371)) (lf 3260687)) (node (node (lf 10404369013426366930954) (lf 864776894657544220) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 140750441873584) (lf 123158187737146) (lf 140750441873584) (lf 140750441873584)) (node (lf 1062975421309026468) (lf 1130493677161185312) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227973)) (node (node (lf 55528357437477) (lf 1116987273641295912) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270217) (lf 963875880219361344) (lf 14564270217) (lf 14564270217)) (node (lf 1957999) (lf 882806691161735176) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 221195) (lf 15032860683) (lf 221195) (lf 221195)) (node (lf 401455) (lf 900814488306401324) (lf 401455) (lf 401455)) (node (lf 122610110881943) (lf 981902373625217110) (lf 122610110881943) (lf 122610110881943)) (node (lf 958557) (lf 1044936279760633894) (lf 958557) (lf 958557))) (node (node (lf 14295408773) (lf 1117018061242564708) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 138001058430984) (lf 15101304989) (lf 15101304989)) (lf 3244315)) (node (node (lf 51129505521677) (lf 8412580074508629049372) (lf 51129505521677) (lf 51129505521677)) (node (lf 1613893) (lf 981901273039798330) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 1130534359360454692) (lf 62129454243881) (lf 62129454243881)) (lf 3359063)) (node (node (lf 88858040197222780681601030) (lf 125351036928040) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624713357) (lf 8855464081656258527296) (lf 13624713357) (lf 13624713357)) (node (lf 16040706222) (lf 6493920523659648335884) (lf 16040706222) (lf 16040706222)) (lf 819740903416971292)))) (node (node (node (node (lf 1204357) (lf 6845431819) (lf 1204357) (lf 1204357)) (node (lf 10920940888539839889416) (lf 109958276907048) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16040714443) (lf 8412697192288196706376) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 8560081960708442816524) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 105560230330375) (lf 1302673) (lf 1302673)) (node (lf 62126769446953) (lf 8412616112101741101100) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930391) (lf 1026940568653824090) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248952545) (lf 1044953873154637912) (lf 17248952545) (lf 17248952545))) (node (node (lf 14563860629) (lf 981870486713860124) (lf 14563860629) (lf 14563860629)) (node (lf 4094124075) (lf 8412670160794827784246) (lf 4094124075) (lf 4094124075)) (node (lf 123709890961569) (lf 1130496974890811412) (lf 123709890961569) (lf 123709890961569)) (lf 3195179)) (node (node (lf 158333969637404) (lf 8855392004271011168284) (lf 158333969637404) (lf 158333969637404)) (node (lf 15369674949) (lf 125351439925306) (lf 15369674949) (lf 15369674949)) (node (lf 136355080077512) (lf 1130525564072607792) (lf 136355080077512) (lf 136355080077512)) (lf 3506533))) (node (node (node (lf 2483134469) (lf 94565113888779) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350187) (lf 119853613269032) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916691) (lf 8043744303011894837332) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 972878684648833046) (lf 958565) (lf 958565))) (node (node (lf 792721505079361672) (lf 1026937272601968724) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1466419) (lf 981879283612598316) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1117024664016584816) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 828750302433935496) (lf 819740897981153308) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 532535) (lf 123157516992566) (lf 532535) (lf 532535)) (node (lf 57731139018789) (lf 1130491477735243802) (lf 57731139018789) (lf 57731139018789)) (lf 3506491)) (node (node (lf 1335331) (lf 1080987066341130268) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 9150485886046581620800) (lf 7047028805) (lf 7047028805)) (node (lf 7584194667) (lf 1044957167193227358) (lf 7584194667) (lf 7584194667)) (lf 3482023))) (node (node (node (lf 188423) (lf 100064887128118) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 7084369473998944649260) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 1117015867118256212) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 828759099465662500) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509573) (lf 1080983766665396314) (lf 46731190509573) (lf 46731190509573)) (node (lf 11946721428) (lf 864791188308705334) (lf 11946721428) (lf 11946721428)) (node (lf 9224362949183415074970) (lf 138002266234954) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195157)) (node (node (lf 8043492070650799079562) (lf 981870486714007580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 1080969471201902650) (lf 1597507) (lf 1597507)) (node (lf 65428391780391) (lf 1130514567882424352) (lf 65428391780391) (lf 65428391780391)) (lf 3195211)) (node (node (lf 15369281699) (lf 954863182198259752) (lf 15369281699) (lf 15369281699)) (node (lf 1044953874296242312) (lf 8412697187890150195264) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129856929839) (lf 1071957875511640072) (lf 62129856929839) (lf 62129856929839)) (lf 3416479))) (node (node (node (lf 1269899) (lf 6845579275) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1026915279751823404) (lf 7449468971) (lf 7449468971)) (node (lf 16577716439) (lf 123159664476246) (lf 16577716439) (lf 16577716439)) (node (lf 761917) (lf 1044936280029069354) (lf 761917) (lf 761917))) (node (node (lf 14295408773) (lf 131950724382822) (lf 14295408773) (lf 14295408773)) (node (lf 1107986675685277862) (lf 8412580088802280210486) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1826911) (lf 1130534357481406472) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 88521223397517) (lf 9150449837458353291292) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734143692805) (lf 1117009263874179130) (lf 46734143692805) (lf 46734143692805)) (node (lf 66528037642341) (lf 138001058676774) (lf 66528037642341) (lf 66528037642341)) (lf 3227993)) (node (node (lf 100067236438178) (lf 136347495383080) (lf 100067236438178) (lf 100067236438178)) (node (lf 15906414733) (lf 1116998268758048832) (lf 15906414733) (lf 15906414733)) (node (lf 7584210993) (lf 7969660049559096819724) (lf 7584210993) (lf 7584210993)) (lf 864776894657298443))))) (node (node (node (node (node (lf 155653) (lf 1116978477548142603) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 123158187737128) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970471896088716) (lf 8043735289215570313288) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 141303419363505) (lf 828747003226963980) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9887652997285959254020) (lf 131948912001035) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702695) (lf 7379562415175108132908) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603593) (lf 8855464093750886432854) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105581) (lf 1044936280431722544) (lf 2105581) (lf 2105581))) (node (node (lf 1252047979033059334) (lf 136347495776263) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12953526455) (lf 7822320307239519846454) (lf 12953526455) (lf 12953526455)) (node (lf 123710025162911) (lf 1130493675819008012) (lf 123710025162911) (lf 123710025162911)) (lf 3326241)) (node (node (lf 990879889489084556) (lf 8412616103305648078876) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13490495683) (lf 1026940568519524410) (lf 13490495683) (lf 13490495683)) (node (lf 57731139051561) (lf 1130500274902138922) (lf 57731139051561) (lf 57731139051561)) (lf 3440987))) (node (node (node (lf 1597579) (lf 131948911853579) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 123159530078248) (lf 58827831877675) (lf 58827831877675)) (node (lf 184725470298184) (lf 1080987069293920328) (lf 184725470298184) (lf 184725470298184)) (node (lf 2023651) (lf 828753600833699860) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 1116998270033264704) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 1008922876306948140) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622493385) (lf 1080983764853407834) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 8560199085085080240196) (lf 3187075) (lf 3187075))) (node (node (lf 14563860617) (lf 6715389547731715719196) (lf 14563860617) (lf 14563860617)) (node (lf 11584825526706189451290) (lf 1008923976489680950) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1153045214564909216) (lf 1130488178931875862) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391789)) (node (node (lf 123705863954589) (lf 963856089278496796) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893181635) (lf 136347495743546) (lf 13893181635) (lf 13893181635)) (node (lf 59930564976683) (lf 138004280049768) (lf 59930564976683) (lf 59930564976683)) (lf 3457383))) (node (node (node (lf 10000343173) (lf 864791188308672523) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 15033221160) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698569875) (lf 8855401042256591503444) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 828755800259641370) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 116557561544788) (lf 3422773267) (lf 3422773267)) (node (lf 1499315) (lf 123156845903916) (lf 1499315) (lf 1499315)) (node (lf 52232909905947) (lf 9150666049822886068324) (lf 52232909905947) (lf 52232909905947)) (lf 3244301)) (node (node (lf 972878685320413320) (lf 8043600157037493141532) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1581121) (lf 1116992771199909942) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304034852) (lf 1130500273828397082) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3350935)) (node (node (lf 11476967587) (lf 9150666010240467468316) (lf 11476967587) (lf 11476967587)) (node (lf 5973286921) (lf 954868680964603968) (lf 5973286921) (lf 5973286921)) (node (lf 7315693613) (lf 6272523563778688778248) (lf 7315693613) (lf 7315693613)) (lf 3375481))) (node (node (node (lf 9740205152082650513412) (lf 105557411708939) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062946280693907620) (lf 1008906383632285740) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573102740) (lf 116555346919508) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 136905775456473) (lf 828759099599880230) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220755) (lf 136354475368568) (lf 1220755) (lf 1220755)) (node (lf 30239992635415) (lf 123157516599350) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 1130485978969063432) (lf 6241820701) (lf 6241820701)) (lf 3211543)) (node (node (lf 18143888236565) (lf 1080949679992553500) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 123158724673594) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 1130494776941264932) (lf 1908841) (lf 1908841)) (lf 3260753)) (node (node (lf 1026915284114751620) (lf 1080963973643681832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328513094792527882) (lf 1026943873228505152) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960527) (lf 8781695088973470040072) (lf 7449960527) (lf 7449960527)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 105557411561479) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 1080969471201902632) (lf 57727649128487) (lf 57727649128487)) (node (lf 778319) (lf 954873079279550536) (lf 778319) (lf 778319)) (node (lf 1085498367919587504) (lf 7453232280287582666764) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10537246853) (lf 900825487919087680) (lf 10537246853) (lf 10537246853)) (node (lf 16040452263) (lf 1008911881190506540) (lf 16040452263) (lf 16040452263)) (node (lf 1549287205854937160) (lf 1117010363385987158) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 974959) (lf 8781623053369664536624) (lf 974959) (lf 974959))) (node (node (lf 12282224791) (lf 1117024658312331376) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 8412616117599299239990) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008928926708908190) (lf 1130514566540247052) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227943)) (node (node (lf 10805829783) (lf 9150485866255372320796) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 1117012562409111610) (lf 15369543875) (lf 15369543875)) (node (lf 66527500509225) (lf 1130525563669954602) (lf 66527500509225) (lf 66527500509225)) (lf 3318163))) (node (node (node (lf 873787397950750852) (lf 819749693805658123) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884532267569981440010) (lf 1117009263874179112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 9150611991234194735176) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 8559982887014198624278) (lf 2056403) (lf 2056403))) (node (node (lf 927837191354318986) (lf 109958008471563) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 132503030833297) (lf 9150539918246993887276) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564368585) (lf 125359358820452) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 8781695132953935151192) (lf 3318163) (lf 3318163))) (node (node (lf 14563942549) (lf 8043555121041219354652) (lf 14563942549) (lf 14563942549)) (node (lf 4362575917) (lf 8412697182392592056374) (lf 4362575917) (lf 4362575917)) (node (lf 6778806307) (lf 1130496975025029142) (lf 6778806307) (lf 6778806307)) (lf 3178801)) (node (node (lf 12953329821) (lf 981870487519576092) (lf 12953329821) (lf 12953329821)) (node (lf 117661570236610) (lf 7822320312737077985344) (lf 117661570236610) (lf 117661570236610)) (node (lf 58830516477995) (lf 1130534361507938372) (lf 58830516477995) (lf 58830516477995)) (lf 3457387))) (node (node (node (lf 11074117765) (lf 981884783653765174) (lf 11074117765) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 125351171489832) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933972254741) (lf 981901274113589332) (lf 48933972254741) (lf 48933972254741)) (node (lf 974903) (lf 1071957876719599642) (lf 974903) (lf 974903))) (node (node (lf 14161191059) (lf 117654589980683) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8855464070661142249516) (lf 12282388627) (lf 12282388627)) (node (lf 12765561280206010400794) (lf 1117024657037197418) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162383)) (node (node (lf 50031738707987) (lf 819740901202378780) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288670369) (lf 954868679756480570) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062977070778040516) (lf 1130525562596212762) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3547567)) (node (node (lf 12013854883) (lf 981879282806915112) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 8043744292016778559552) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 828755799051681800) (lf 1941733) (lf 1941733)) (lf 3473785))) (node (node (node (lf 109960827576452) (lf 117657073008698) (lf 109960827576452) (lf 109960827576452)) (node (lf 1433647) (lf 8855256905078282829868) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713788950) (lf 1117009263874359380) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1121531562716496056) (lf 909828290939273254) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1286293) (lf 1080989262411497483) (lf 1286293) (lf 1286293)) (node (lf 101717107957927) (lf 1080963973643714614) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 1130494775062216712) (lf 14832853149) (lf 14832853149)) (lf 3326231)) (node (node (lf 33537051025429) (lf 7896071240443822080028) (lf 33537051025429) (lf 33537051025429)) (node (lf 1728707) (lf 1080973869248479290) (lf 1728707) (lf 1728707)) (node (lf 57731273498665) (lf 1130514568150859812) (lf 57731273498665) (lf 57731273498665)) (lf 3391829)) (node (node (lf 56628003282983) (lf 116553870164008) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698504387) (lf 1117015865776078912) (lf 14698504387) (lf 14698504387)) (node (lf 131957436039342) (lf 6051198665889813790732) (lf 131957436039342) (lf 131957436039342)) (lf 3473791)))) (node (node (node (node (lf 548899) (lf 15033524264) (lf 548899) (lf 548899)) (node (lf 57727112224777) (lf 123158724673576) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 963880278534307912) (lf 7449862223) (lf 7449862223)) (node (lf 958515) (lf 7969759128750899150860) (lf 958515) (lf 958515))) (node (node (lf 385035) (lf 1026926277485690944) (lf 385035) (lf 385035)) (node (lf 35737416605737) (lf 8855301941074556616748) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441764553) (lf 123159932911706) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249018097) (lf 1071964475802632260) (lf 17249018097) (lf 17249018097))) (node (node (lf 963870386419851410) (lf 864776894657396764) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2039993) (lf 7896161326730020814902) (lf 2039993) (lf 2039993)) (node (lf 141302345490649) (lf 1130488178797658132) (lf 141302345490649) (lf 141302345490649)) (lf 3424553)) (node (node (lf 14966579351) (lf 8412670146501176623132) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 131956428636218) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803273) (lf 138001058758704) (lf 136905372803273) (lf 136905372803273)) (lf 3391845))) (node (node (node (lf 2483101701) (lf 864785695783780396) (lf 2483101701) (lf 2483101701)) (node (lf 95668988559498) (lf 117654589980712) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430150867) (lf 1080973869248757832) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 8560054944608236683286) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 963886874261880839) (lf 10805715081) (lf 10805715081)) (node (lf 1080961229026328720) (lf 963864885371519020) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711950553) (lf 131956428636262) (lf 16711950553) (lf 16711950553)) (lf 3178761)) (node (node (lf 12416458889) (lf 774704904928591900) (lf 12416458889) (lf 12416458889)) (node (lf 4362559535) (lf 9150566945342316298294) (lf 4362559535) (lf 4362559535)) (node (lf 15369789635) (lf 1130525562327777302) (lf 15369789635) (lf 15369789635)) (lf 3309873)) (node (node (lf 15100813457) (lf 1026943870812586012) (lf 15100813457) (lf 15100813457)) (node (lf 14362984642) (lf 900825485436059712) (lf 14362984642) (lf 14362984642)) (node (lf 13355929156955920744490) (lf 1130534361910591562) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3408241))) (node (node (node (lf 13221798021) (lf 1026920779927552054) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 136347495743528) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726246480931749908) (lf 123159530225748) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130775) (lf 1071957877122252832) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 1026940568519524363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12349489316) (lf 1080958476085968940) (lf 12349489316) (lf 12349489316)) (node (lf 9224371956933029675210) (lf 138000118751274) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293455)) (node (node (lf 10404369013426299748362) (lf 900805692213379100) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 140750441873568) (lf 1026926274868150330) (lf 140750441873568) (lf 140750441873568)) (node (lf 1062977070777794724) (lf 1130494776672829472) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3260741)) (node (node (lf 10773096719422698307588) (lf 100059450884136) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638012041) (lf 963875880487796800) (lf 15638012041) (lf 15638012041)) (node (lf 62129856929895) (lf 909828288926007304) (lf 62129856929895) (lf 62129856929895)) (lf 3219847))) (node (node (node (lf 352267) (lf 15033524282) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 954857684640153644) (lf 7449485359) (lf 7449485359)) (node (lf 16577667287) (lf 8855419057754612645974) (lf 16577667287) (lf 16577667287)) (node (lf 958525) (lf 1071957877524906022) (lf 958525) (lf 958525))) (node (node (lf 1745045) (lf 7114375179) (lf 1745045) (lf 1745045)) (node (lf 135802102669463) (lf 7896071254737473241142) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810645) (lf 1130514566271811592) (lf 1810645) (lf 1810645)) (lf 3277083)) (node (node (lf 85837127663781805736280076) (lf 864776897207730204) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734143692867) (lf 123159530078266) (lf 46734143692867) (lf 46734143692867)) (node (lf 66527500755017) (lf 1130496976098770982) (lf 66527500755017) (lf 66527500755017)) (lf 3490135)) (node (node (lf 88859811084653856798556166) (lf 6845579304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832722061) (lf 9150611986836148224064) (lf 14832722061) (lf 14832722061)) (node (lf 1974385) (lf 828743704692031500) (lf 1974385) (lf 1974385)) (lf 85765799510027)))) (node (node (node (node (lf 1335429) (lf 9328967720) (lf 1335429) (lf 1335429)) (node (lf 10920940892388331929608) (lf 1080973869248479272) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1827023) (lf 981894677043822664) (lf 1827023) (lf 1827023)) (node (lf 811059) (lf 1071957875780075532) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 105560230330379) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681343016) (lf 900814490588217388) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101272279) (lf 1026940568922259546) (lf 15101272279) (lf 15101272279)) (node (lf 17248952513) (lf 1071975470918910040) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805764233) (lf 123155771621404) (lf 10805764233) (lf 10805764233)) (node (lf 4094124059) (lf 954863183406465078) (lf 4094124059) (lf 4094124059)) (node (lf 1153045214564942040) (lf 1130500273425743892) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244331)) (node (node (lf 19327623196) (lf 9150539909450900865052) (lf 19327623196) (lf 19327623196)) (node (lf 14295801989) (lf 1080989262411497530) (lf 14295801989) (lf 14295801989)) (node (lf 136355549880520) (lf 1130534360165761072) (lf 136355549880520) (lf 136355549880520)) (lf 3539301))) (node (node (node (lf 4630618117) (lf 1080958476085461003) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 119853881704488) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 1008923978502946900) (lf 14698602707) (lf 14698602707)) (node (lf 958549) (lf 1044936278686892054) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 116555078336519) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 981879283881033772) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189259) (lf 1080989262411513956) (lf 52233044189259) (lf 52233044189259)) (lf 3293449)) (node (node (lf 972865490509791368) (lf 7084369465202851627036) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3959873583) (lf 1080987068085960758) (lf 3959873583) (lf 3959873583)) (node (lf 107598678076773038304280644) (lf 1130493676758532122) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522875)) (node (node (lf 2617548835) (lf 1117015863360159772) (lf 2617548835) (lf 2617548835)) (node (lf 4899512329) (lf 7896161332227578953792) (lf 4899512329) (lf 4899512329)) (node (lf 7315742821) (lf 1130531064717836382) (lf 7315742821) (lf 7315742821)) (lf 3359091))) (node (node (node (lf 319495) (lf 1080963973643681803) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 7379517379178834346028) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573217476) (lf 1026937270118940756) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13872496543863466164312) (lf 8560081973902582349860) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1243008891726479364) (lf 1117012562409111563) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12349374612) (lf 900819985864540214) (lf 12349374612) (lf 12349374612)) (node (lf 9224371956382669815962) (lf 138003608412254) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227925)) (node (node (lf 981871590655615114) (lf 123155771768860) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033730115) (lf 1116998268757737530) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012188368994) (lf 1130522264463933472) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3244363)) (node (node (lf 11611185285) (lf 981884780365135912) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 981890278728876096) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 7969876220142187741192) (lf 7584211047) (lf 7584211047)) (lf 3441021))) (node (node (node (lf 1400971) (lf 9328967738) (lf 1400971) (lf 1400971)) (node (lf 385063) (lf 94564845568044) (lf 385063) (lf 385063)) (node (lf 14967038103) (lf 1080987070233444438) (lf 14967038103) (lf 14967038103)) (node (lf 1711431637323710524) (lf 1071957877793341482) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1237015) (lf 136347495743499) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277846) (lf 864791190858891318) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6376087639) (lf 1130484879725854732) (lf 6376087639) (lf 6376087639)) (lf 3178785)) (node (node (lf 86322065875085) (lf 7822320292945868685340) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021381) (lf 123159664312378) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129454227529) (lf 1130514568285077542) (lf 62129454227529) (lf 62129454227529)) (lf 3277145)) (node (node (lf 11678310562) (lf 900825483422728232) (lf 11678310562) (lf 11678310562)) (node (lf 129757137682628) (lf 1080969471202246720) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584194665) (lf 8191020978444014092300) (lf 7584194665) (lf 7584194665)) (lf 1026906486276390940))))) (node (node (node (node (node (lf 286725) (lf 100059182333963) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 1026926274868150312) (lf 22542605918217) (lf 22542605918217)) (node (lf 129757137633420) (lf 1008922878185996360) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507057856689) (lf 828750301761896460) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1206980094170578948) (lf 131950724382778) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040468655) (lf 7822284272944942678060) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 117654858547286) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105565) (lf 1071957878195994672) (lf 2105565) (lf 2105565))) (node (node (lf 10256777044238822162438) (lf 136347495776267) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515703) (lf 7896107283534492270646) (lf 1515703) (lf 1515703)) (node (lf 1008928926708973774) (lf 1130494775330652172) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178789)) (node (node (lf 990878240020267148) (lf 900805694226759708) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111478853827) (lf 119853613269050) (lf 117111478853827) (lf 117111478853827)) (node (lf 66528037642313) (lf 138001058709546) (lf 66528037642313) (lf 66528037642313)) (lf 3473755))) (node (node (node (lf 1335443) (lf 131950724382760) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 116555078336552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 22549495886) (lf 1117015866312949832) (lf 22549495886) (lf 22549495886)) (node (lf 2023635) (lf 828759098391920660) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 963880277192015879) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 8412670155297269645356) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930389) (lf 1117012562409242714) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 8560262135479863541828) (lf 3195139) (lf 3195139))) (node (node (lf 14564139159) (lf 774704901707366428) (lf 14564139159) (lf 14564139159)) (node (lf 4362575931) (lf 8855401025763917086774) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214430691488) (lf 1130491477466808342) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3440941)) (node (node (lf 12953329823) (lf 9150548916650155622428) (lf 12953329823) (lf 12953329823)) (node (lf 14430052547) (lf 131948912394298) (lf 14430052547) (lf 14430052547)) (node (lf 61030076801099) (lf 130854232694894) (lf 61030076801099) (lf 61030076801099)) (lf 3359083))) (node (node (node (lf 11074084997) (lf 954863185889493046) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 15033253928) (lf 33538393350181) (lf 33538393350181)) (node (lf 1744981) (lf 1008926177526235220) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 8560054946807259938842) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 1117009263874179083) (lf 5570256915) (lf 5570256915)) (node (lf 1466531) (lf 1080987067414872108) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 131948912394342) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 1269787) (lf 1008906382558543900) (lf 1269787) (lf 1269787)) (node (lf 4362575921) (lf 1080963973644107830) (lf 4362575921) (lf 4362575921)) (node (lf 128108474425509) (lf 138001058578458) (lf 128108474425509) (lf 128108474425509)) (lf 3440961)) (node (node (lf 12013838499) (lf 94561892663336) (lf 12013838499) (lf 12013838499)) (node (lf 7047028745) (lf 954868681233039424) (lf 7047028745) (lf 7047028745)) (node (lf 16175177957) (lf 7453178234893030866952) (lf 16175177957) (lf 16175177957)) (lf 3408249))) (node (node (node (lf 9740205152082650513412) (lf 105562444922938) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062946280693907596) (lf 8412535047308448284716) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 1080980466318491732) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186392) (lf 7453277330577507614758) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14295408787) (lf 125351171489803) (lf 14295408787) (lf 14295408787)) (node (lf 3691307031) (lf 1026920777309962294) (lf 3691307031) (lf 3691307031)) (node (lf 15101305051) (lf 1130488177992351752) (lf 15101305051) (lf 15101305051)) (lf 3227927)) (node (node (lf 18143888236557) (lf 1116978477548388380) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1026930672914726970) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 1130496975964553252) (lf 62129454243941) (lf 62129454243941)) (lf 3293521)) (node (node (lf 1368103) (lf 1116992771199516712) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 123158188048448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927759) (lf 5534689831825006821388) (lf 7449927759) (lf 7449927759)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 105562444922920) (lf 286731) (lf 286731)) (node (lf 57727112241161) (lf 1116998268757737512) (lf 57727112241161) (lf 57727112241161)) (node (lf 909391) (lf 8855392028460266979400) (lf 909391) (lf 909391)) (node (lf 1153054011731837104) (lf 828755799320117260) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11610988677) (lf 954868683447631936) (lf 11610988677) (lf 11610988677)) (node (lf 1071953480082866342) (lf 8412580083304722071596) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1549304248486510664) (lf 9150666042126304673878) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 974943) (lf 8781695110963702595632) (lf 974943) (lf 974943))) (node (node (lf 14429708439) (lf 774704900767809564) (lf 14429708439) (lf 14429708439)) (node (lf 16711622839) (lf 900819988146356278) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926440472734) (lf 1130525561656688652) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260711)) (node (node (lf 14966595743) (lf 7896161312436369653788) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 125359358771258) (lf 125908377182403) (lf 125908377182403)) (node (lf 136905372803301) (lf 1130531061228175402) (lf 136905372803301) (lf 136905372803301)) (lf 3342687))) (node (node (node (lf 1089541) (lf 819749699509993516) (lf 1089541) (lf 1089541)) (node (lf 783720904639398026) (lf 981902372551442472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 109958277152840) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 828750302432985110) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 109960491745352) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 1008923975818592300) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711885013) (lf 1080989269927788644) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 8781695136252470034526) (lf 3350935) (lf 3350935))) (node (node (lf 12416360585) (lf 1008900885000323100) (lf 12416360585) (lf 12416360585)) (node (lf 4362575901) (lf 981884781170737206) (lf 4362575901) (lf 4362575901)) (node (lf 7181492323) (lf 1130500273559961622) (lf 7181492323) (lf 7181492323)) (lf 3211569)) (node (node (lf 15100813469) (lf 981870487788011548) (lf 15100813469) (lf 15100813469)) (node (lf 13826064578) (lf 7896107289032050409536) (lf 13826064578) (lf 13826064578)) (node (lf 13355938164705535475786) (lf 1130522267282505802) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506539))) (node (node (node (lf 13221601413) (lf 123157516566539) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 1080989262411497512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132995510293) (lf 8855419056655101018196) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 7453367395972985421850) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 117657073172566) (lf 10403111059) (lf 10403111059)) (node (lf 12416606373) (lf 94565114363948) (lf 12416606373) (lf 12416606373)) (node (lf 12765570287405265141786) (lf 137997837049864) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211535)) (node (node (lf 10404224881745549475850) (lf 8855256896282189807644) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 141300197630113) (lf 963875879145439290) (lf 141300197630113) (lf 141300197630113)) (node (lf 1062977070778040484) (lf 1130531060154433562) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178821)) (node (node (lf 15235080355) (lf 123156845396008) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1008923977160769600) (lf 13490495625) (lf 13490495625)) (node (lf 15906676909) (lf 8560054936911655288840) (lf 15906676909) (lf 15906676909)) (lf 3506553))) (node (node (node (lf 1138699) (lf 119856096297018) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 9150404810258172526636) (lf 3288719403) (lf 3288719403)) (node (lf 14564384979) (lf 9150666041026793046100) (lf 14564384979) (lf 14564384979)) (node (lf 1153058409375531192) (lf 972878685722574886) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14295474325) (lf 1080989264223535204) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957911) (lf 1116992771199549494) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 1130496974085505032) (lf 15101305045) (lf 15101305045)) (lf 3162395)) (node (node (lf 18143888187405) (lf 8043645193033766928412) (lf 18143888187405) (lf 18143888187405)) (node (lf 1859779) (lf 1117002666804314170) (lf 1859779) (lf 1859779)) (node (lf 66528037642343) (lf 1130525563267301412) (lf 66528037642343) (lf 66528037642343)) (lf 3424597)) (node (node (lf 56628540153895) (lf 119852807700520) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982089117834) (lf 1026926275002662976) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957436039342) (lf 6124985642184786214924) (lf 131957436039342) (lf 131957436039342)) (lf 100064886702087)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036780555) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 1026930672914726952) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695947) (lf 8855401035659521736776) (lf 1695947) (lf 1695947)) (node (lf 974947) (lf 8560054939110678544396) (lf 974947) (lf 974947))) (node (node (lf 1216014783430606854) (lf 105559961894923) (lf 1216014783430606854) (lf 1216014783430606854)) (node (lf 62125695672361) (lf 9150449846254446313516) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384981) (lf 1080987070501879898) (lf 14564384981) (lf 14564384981)) (node (lf 17249018081) (lf 1044946176573243466) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805764245) (lf 900805692213231644) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 8043735279319965663286) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179297) (lf 1130491477332590612) (lf 123710025179297) (lf 123710025179297)) (lf 3457321)) (node (node (lf 999887088878043286) (lf 954848889755303964) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 117111478853765) (lf 136354475212858) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355549880548) (lf 1130514568956166192) (lf 136355549880548) (lf 136355549880548)) (lf 3424613))) (node (node (node (lf 4630585349) (lf 94564845453323) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 123159932780584) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 1117002666804592712) (lf 14698586323) (lf 14698586323)) (node (lf 1126035161941164210) (lf 828759098526138390) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11879456905) (lf 963886874261880843) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564880016) (lf 8855401020266358947884) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16711885001) (lf 131956428636266) (lf 16711885001) (lf 16711885001)) (lf 3211529)) (node (node (lf 14563942537) (lf 8855211860285916020764) (lf 14563942537) (lf 14563942537)) (node (lf 532539) (lf 1026943872557416502) (lf 532539) (lf 532539)) (node (lf 15369789603) (lf 1130531059885998102) (lf 15369789603) (lf 15369789603)) (lf 3359035)) (node (node (lf 15101075617) (lf 123155772129308) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 900825485704495168) (lf 1646665) (lf 1646665)) (node (lf 13355938164155175485482) (lf 1130525566756962392) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441009))) (node (node (node (lf 7231862348606289805445) (lf 100062403674123) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307602444) (lf 1117024657037197352) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400518164) (lf 123159530258516) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 828753601907441700) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 1026940571136852058) (lf 1220629) (lf 1220629)) (node (lf 12349489300) (lf 1116987273641803820) (lf 12349489300) (lf 12349489300)) (node (lf 9224371956933029675162) (lf 138000521404464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326223)) (node (node (lf 120407060603027) (lf 954848888547131420) (lf 120407060603027) (lf 120407060603027)) (node (lf 140750441808032) (lf 105559961894970) (lf 140750441808032) (lf 140750441808032)) (node (lf 61029942616103) (lf 1130496975696117792) (lf 61029942616103) (lf 61029942616103)) (lf 3342661)) (node (node (lf 11611185315) (lf 864791188308672552) (lf 11611185315) (lf 11611185315)) (node (lf 119310502109321) (lf 8855401031261475225664) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211051) (lf 972878683709308936) (lf 7584211051) (lf 7584211051)) (lf 3375485))) (node (node (node (lf 614411) (lf 125351036928011) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 981879282807029804) (lf 3154468903) (lf 3154468903)) (node (lf 14564384919) (lf 1026943874704900182) (lf 14564384919) (lf 14564384919)) (node (lf 893021) (lf 828759099868315690) (lf 893021) (lf 893021))) (node (node (lf 10537312389) (lf 9329000550) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 8043645207327418089526) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 1130525561388253192) (lf 14832803997) (lf 14832803997)) (lf 3293467)) (node (node (lf 85837127663780156267462668) (lf 864776897476165660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042021443) (lf 1026937269984591930) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500754985) (lf 1130500274633703462) (lf 66527500754985) (lf 66527500754985)) (lf 3178841)) (node (node (lf 88859811120685952419553286) (lf 7114014760) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15906463885) (lf 105560230641728) (lf 15906463885) (lf 15906463885)) (node (lf 7584211049) (lf 7231790286609372577804) (lf 7584211049) (lf 7584211049)) (lf 85771235573788)))) (node (node (node (node (lf 1597573) (lf 7113867275) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331913224) (lf 1117002666804314152) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1958095) (lf 1026943873765376072) (lf 1958095) (lf 1958095)) (node (lf 679987) (lf 828747003763834900) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 1080969471201902603) (lf 1695889) (lf 1695889)) (node (lf 11216124826914795126824) (lf 8855337969871575646252) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136903762043081) (lf 8855464095949909688410) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248821441) (lf 1044957171689521246) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416458903) (lf 1026906483658653724) (lf 12416458903) (lf 12416458903)) (node (lf 3959840811) (lf 8855392018564662329398) (lf 3959840811) (lf 3959840811)) (node (lf 1013431976714764448) (lf 1130514567077117972) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260715)) (node (node (lf 158333969637404) (lf 8043744272225569259548) (lf 158333969637404) (lf 158333969637404)) (node (lf 15369543813) (lf 1117018059967332410) (lf 15369543813) (lf 15369543813)) (node (lf 1117024664621449416) (lf 138002266783818) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359079))) (node (node (node (lf 4630683653) (lf 1116987273641295883) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 1080983764853276712) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134467) (lf 8412679184486756958292) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 1071957876451164182) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 116555078336523) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 8855419034664868462636) (lf 3691405331) (lf 3691405331)) (node (lf 52233044189211) (lf 1117018059967348836) (lf 52233044189211) (lf 52233044189211)) (lf 3326217)) (node (node (lf 972878685320429716) (lf 7379517370382741323804) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 483383) (lf 1117015865104990262) (lf 483383) (lf 483383)) (node (lf 107598678076773038304280612) (lf 1130494776270176282) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244351)) (node (node (lf 2885984291) (lf 1026906484061798428) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 8043735284817523802176) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742765) (lf 1130534363252768862) (lf 7315742765) (lf 7315742765)) (lf 3391859))) (node (node (node (lf 1122313) (lf 1080963975456096310) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 7822239236948668891180) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573217428) (lf 1026937270387376212) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1693419988264583272) (lf 1044936279626416164) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182981046450943836164) (lf 15033221131) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 954863182198292534) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 138004682154094) (lf 1810525) (lf 1810525)) (lf 3277077)) (node (node (lf 981870491076804746) (lf 1026906483658801180) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5570601027) (lf 954873077803057210) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798886) (lf 1130525562998865952) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178833)) (node (node (lf 15369347237) (lf 123157516566568) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 981890278997311552) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 8560172030501967134728) (lf 7584211023) (lf 7584211023)) (lf 3473789))) (node (node (node (lf 1663115) (lf 7114014727) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 94565114003500) (lf 7449468967) (lf 7449468967)) (node (lf 16577650839) (lf 1117015867252473942) (lf 16577650839) (lf 16577650839)) (node (lf 2105595) (lf 8560172049193664806954) (lf 2105595) (lf 2105595))) (node (node (lf 1252030384766599174) (lf 136348770959462) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9076626847213796245654) (lf 864791191127326774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576312102422495310) (lf 1130485979237498892) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3211553)) (node (node (lf 88521223348365) (lf 7896107269240841109532) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953868501719538221060) (lf 1026938369496236090) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129454227497) (lf 1130525563401519142) (lf 62129454227497) (lf 62129454227497)) (lf 3342681)) (node (node (lf 12215181474) (lf 954868679756480552) (lf 12215181474) (lf 12215181474)) (node (lf 120959836651660) (lf 1116998268758081600) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584161841) (lf 8559955859918876213260) (lf 7584161841) (lf 7584161841)) (lf 85768752300043))))))
set_option maxRecDepth 524288 in
private def p31784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f481b47478e8e0d2a830c07d04b208ca82fc973066e257a82ec059010a018c82dc6b90d89416606180fea0af0c8c113505580ea089a814d029012d408631c902082bb01ec3418671050a0ac404d80b302ba3d040658188a0a70cb414a834aa0a3406c81f83071eb218bc31182fc8e731f6c39c504f80b2066c07f904d9f4e1c02825c6830ce219fc2938506a0931da43a286caa08f1c84822c78d0d91410e69e90418166097c158503fa0360c1c6a3503d80f202cc12f8fcaa07706dc29347478f921d1a357c6af0ed140e60e882daa06f072c1448234a06b3d6405481930bde34d4819c6911a7140c614281faa05f197c815c67d0f8e1f6c3ec47178f761c5a80dd02b067e406a815d00b201e40ac0db8b3a9ea7025c7a98062a05b006c021818902bd40ae805900f0cfe4032814c7b30da5409e33f8129025e0d52812c11706a9406e441900b201e0c44338867f1a8e406c1aa46b38d661dc2811c2851e89407e34180a70136062c80f82b0a043190432f501f84be062280ec31105a91e0e3ed8782a037062c0d6815c8f931f2c3e450198daa025a3b6c7db0ed9405e07682d6a02b1274290500d86220d52805c345201a402a809c5fb174d404653f83371525403e5ac900d867e0cdc57f500b86762baa804c2a3200f17d42f4500580f608cc1188027014e3d02801c0cb02c140060c58f8e9fff15a47684ffd9f320d627acc1911eb13fee03d8671019605f40af4f9981623e6236dc6db0faa1ada7fccd430b56352a285c50b19cd3fde13782711ae93fd62088fde9fe708446b24ff1815e3f0a7a6c09b01423d327f7c2d319c5179e02e86d30e1e025c2f381f89fcb025c7be871a8e331f4c38c4d059fca34146844fed8ce23c2c6c54feb8f861c327f4c0ff1a593f9e102820b19d53f96124823d1acd3f8e38086b98f861ae27eac05d04163f527f0c67108263f7e7858d7c9fbb016c04b8fa1020d3f6e09a8cec8e6f1f9c39b4fd986ca101a7ebcbf70bba3e92397c71b0e5e0a7a682c2391a093f5601980609fa71f543614fd19eaa0a7a7e7c6711f593b56310867d1daa1ef27e6cfb51a1d3d8e29f86211ec61e4a7e5c04d01251b5e36b8fc29f931c2c7e3c7d50e353e7e7cf870c9f7301747dc4fb5883a3ed27e2c6cd0fa61b027e1c0790086024a7e0c5d717411b5e341811d0232060a357c0970d5e1b5a7dfc6d1012d3ef620c85109f7706ec11a4fb9838207d27dac6711f693ede01382349f6b11f42884fb38ce2104c7d8cf0b1b2d3d6603d8f589f5f1b9c07f4fad9e16352a7d5c061000a03fa150c2a1012d1cd620787348e5f1f543974fa99f42025a355c6ab012d3e9e3e186e69f4b2ff42f08bf89f47282c2eb8a0c9f431b9c7cfc7c30da11aae35586d28e6b09d404b85fb05431b5415086ad8d5a1cd27cec5ab1a653e6e03980751a853e6603c817f1e993e5e3e986e29f2b01847c9c0971ea73d4c35a46f58f661bd27c8c34503351aae35586e901fd3da67b487089f1f05ec7ba4f8d8fa61c227c5c7d50de13e261358f87838a08d27c2c6711e153e0e04b86a58d9a1a947c0c75f08453dfe04b86f11efb1f543674f7b8dfa06727bcc19b012e3dde7a986fc9eeb19c47b9c07b02b93d3e7a7816700f234427b8c09b05613dbe37487b30e1d3db607f80611ed71b8c7b4c7d30d693d9e37f8f658faa1b6a7b1c7e70f793bf603f8efc9ec304d467d47a98fb61ea27afc711012e1ab436a4f598ce23d627aec07b1eb13d6e0e081f29eb3033c0b04f57853a3d5604b872d1ea71f4c3664f518ce20a7439686a50d9a025c2058f489e9f058c0b281671a4634447a6c04b01253d2e33884111e933c2c6da4f479ae63d160e181fa8f731804358c6b10f713d0e341862d072a11727a0c6711e7f01ec0b04f3d883a144279dc62d0c460ebc1d8841d09013ce61c88f3789ea117279ac1cd039e18da359c6b30f9d0bfe08882fe9e6706ac0c44f318c9e11aa797c2c505ad3cb632b83090cd53cae32b8699061a19aa0e3c1c700593ca60e2804d03c93c9e18a82d69e4b10d424b8f2389ee03bc22f4f21862203d416b46618c72198278fc4eb0d153c7632a84a31e371a64189866a8edf1f2c3b747818fce1e0278cc0b905613c5e2ca86669e2b06c429347738fce1dca157c2af055202b2789c62b1db13c4627a85cd07360ff2787c54d0d121172786c63d090a10bc2284f0b80fe105c1b583ee9e131a5c3374f078f661ba2782c0a500593c0e31d8545039319f43cb87cb0fb9071e0e381c90c6d3c0620b83ae9dff105c1d64efd88320fba77dc6550a0d3be621080ac9def13c42014ef58c4a18c42404ef38d3219ba778c40b084d1e2e3e9878a9ddf13c42034eed896219ba775c5d10d153ba605381b89dcf02dc0364ee587b201b2771c7d30ebd3b860728edf83ae00b276ec2870be1142e67a84c719ed141e28580a90a0d3b6e0f181db00593b6627c868a9daf19f43c08ed58fce1f5a769c28b04613b4631c865f0a7e3b3e3e387958fb61e52766c67d0e521eec3ef4ecb8ba23b26278868a8fcb1f9c3f24ec78c4e3b1634b830f096a19aa761cc59090e31f2760c6390c8e198275fc32f06622a5275ec979065a24da75dc439087600b275cc5d90bb6025a75bc1cb0512080a75acbcf09122ec2759cb2509122c2a758c2990b86093a32ec6390cb9) (ReplayFast.packedGroup 6 0x416437487b30e3e01cc04d80a7038209dc1588d61846e415a19ac09b014e016419a807320b21b8c37487d30f661ad4369870f0e3e35841058207041e1bcc83a82b1056e410411b8d671ae2070413b86030452025c0fc85e31ae51bce05480a71ad209dc04b8fb30be63672111c34503320574341818504460cd40398683033205740c28059066a416437187d30d6a3584103820b0dce1f0c37980c302c6029c0a78faf1ad208848324faf814e41d482090811acd358605480a700b23db4030827104ee09fc01a8d6920ea40d219ac15d014e0cd47b6827104ee351483a8d42866b0574053820b040e410c6a2422382ba058c07e80590ce234fc03980c320b21ba437387b30f861b4c379814f02a23f7c039862f0c460c0c805833507be025a0aec0a9014e0284338818b1ac240cc84e815d1aaa429c8558d75200a08d411b80270056057c1f781631afa01dc11183491aee424c83a87b31a0e1b1c0424223a14e066c827870320ce1ecc68c86c71ff60214683415da0c642d4111840d02b9088e03a80771fd9057684e903300b2057485b80970da2088c3e180051f5d42de83180a9014e0a0481ac5f31b21088e819818b20c6355c84e809b014e028402c86710d9a1b443e987c30d821bf437380ff206a02f41a2834902be36140b182b1044608dc042415da13a40cc02c815d000a42da0aed09d2066028402c867102ba057c05e90b781fe1ba43d986d3216d05760ae827902c6062c02c80970d9a088c3e990b90dfa08f40ce8d5882bb058c02c815d216e088e84e90330316016436686d10fa61f0c37e86e701fe02fc0ce8222a10b0c1c17e42239a063fec68b415d82c6418c0a3905103160164341867f0102062485c82370446090c04b86cd0fa61bf40ae908505a60d5285cc059010a1b0c3ea86cf216f09e404b50b5a0c64274819818b0326026c05380a100b219c46af8d8d00ea09e485a80970d9a1b443e987c30d821bf4373903501fe0d141a480bd000a02fc6cd815f1a420ac40b18ffb046e021468750b5832619c4859d0af21633c2c6d850af8152029c20985f31b7d427684e819305be35846bf90631b1a051c82880a9014e028433881fb00563eec1f78dbf215b16ac6d8509d9ac2062c05480a701420164338909d1aaa3fd485390ab1aea401411a8237004e00ac0e2815f07de35940b18d7d00ee42b43ea86c3010a341c83a8d77069209cc1088f56a15b1b3c37f80970672066a855cd61028e414405480a71f0a35f42d590a98be6360a853c0310066341c7fd8d189feb19c47fa50a585023642851c349054542868318d67213f029c7a2509d85be423a7a3c2df014e3d1a847c0a70401420e0e181fca0673d640c98d3520663eee05480a70be535860c98f590152029c6b08d350be640ca7c8c0a701423d6c0f98fbb1a5935866b08f91028e41440c581930152029c02c908f0416081c6ac8d6921061ecc849508f9f2209f47b64fab814e02847ad81f31f76355a7b6c0591f561e3438881f30022001c7b64d619f22064c05380a100b2358413e908f1f561e343888f5b03e63eec6c64fab80b21af43758faaa11f358413e8f910152029c02c908f0f661b4c38781f3001e025c2f99097882a3d2a847cf912126423a7cfcf9f03ed423e0c580a9014e1a44843c5f31ac53586053809b210e0adc103820f1f22051c82881930152016484790830f66358484b8691208235ba6b0c18b212635843018d62a13719c484cc33715c5425e103820f028e414405380a90326026c84382b7211e028434186710d0216ac3488fd91b6142567858d5aa1271c0c37480a100b219c407f80bd02be058c0ce508fa11e41846c690931b1d423e6b78d710d22180c6b95087840e083c0c980a9014e0d14843908f1ace35bc80282ab0bde1a446b9508f832641846c68d8f211e424e301908ca11f418405480a70bde42363488d90a117355c8308d52a10f3e440a390510316064c05480a700b2420c3d986e90e0640d46af8d610d2241c46b150358142016433880ff033602f48434f9185ce3e427bbc0971eee06827eccfd907dd3e460c58f5900b219fc693827d1f220d5c80f820b069240d419f8864a06b3d640c58d270692064c69a908b014e025c36687d30e5a0a8c2fa90349f233d647c88cff0062064c69a908b04fa062c6938059014e423404b86cd0fa61bf4360809b014219c4847815f02c6066c0428345212308dc158508f9eb2062c69380cb1a2605bc0434f919eb2064c69a908b04fa0164053908d012e1b343e986fd0d6a3fec689803300c2081c6948f912079423603a80711a5a41d467f508b8ce21044844cf0b1a65421e0b1815ea03f0b9c6974f9182c6062c7ac8d291a4e3e4480f50858136029c34082691aa63e44158508384ee070403a86d30e1e025c0fc85e30be63d2c6df5081818601d419182e7029e41647d386f2a0ff402c5ac4f7d802e025c7be86a69f0f1e343904d699ad2361403e8f868e871d0c1a183230d22353c8398d508e871d0c3c686d5012e10547a5907d850e17ca83cd0791aa141860e29060a0f70fbc6b65079864636423a9c7c30ea541de136907504f235d283ac07904b608c2839c28720e3180c2f7506f9f8a025a836c7d520d71b3c04b4ee3812e10a477186cca0d30a1c3045067818202fc69f8f591a5541961918d84a0c7)) (q (ReplayFast.packedGroup 6 0x36340e0815d1a9a01cc02c8671012e1b3c3ea871b045a34de2d590b09a3305746a680730152029c05080590ce208d401581c507de35bc6d88207006a104c04b86cd0fa61ad47ef42e985d20b8476a47338b562e222f1cf5f03e906960d280a9014e34640d282230d2234d2111c1a502ba18bc31181950606349469582230416081c1078d2f1a5234dc8308d2d0646178c69c873303de17845754733834a06546958223041634bc0ae8d25040e34a48308d2d06462e840ca81a51a56088c1058d2f041e34dc2f18d39040e34a48308d2d0ce216ac84445e38152029c8384223834a065469580a9014e088c2f18d188d93102c04b45e38d920574692807304fa01642f187110f1a1b54384c40f012d178e13e833b03e5088e0d281951a561b240ae8d2500e609f40c7862f0c460c0c05480a700b219c411181f50bc617cc6978d391e1634cc20980970d9a1b3c3e987d50d821c6c3998d2d064616ac11645e38d92057469280730cfe0a441ab900f1f7634e42f18ff48d93029c05081bb038208d4696422380b206940ca815d1a4a34ac0c7822300e609f43178623060602a4053867f0e221c243c687d30daa1cb4364901f06ae0a8c80785f51d7217bc69c46c9832a06940ae8d2500e634ac13e80590e221e3436a80970e1a1f0c38e86c90152029c3998d2d03820c8c11685e51a3317cc69c473382ba06546928073031e349c05380a1046241d411b8d7119fd088e039827d0152029c05086711f221c44386878d0f861b5439f809706860c8c696823500560fbc2058d32834b18bc31180fd04461ccc6b0830305ce09f40d28f6c8e8719c420990948bcf08dc11841a585ce09f40ae80a900b2082c103820f034a34ec7e58d471a8a34f41a69061108a1d0c6a141a5840e082c173827d0152029c03981a51ab2422c0e0832306861d043d985e7210d0696103820b05ce029c68c83231ad235ac1a68d65029624f40d28af89ad7361c8308d6a9feb09fc02c80970d9a1b443e987c30e5a1c3415181f50bea17547eb4fdf875e0edc0324faf8fb636f63df86209ac30d14399822301fa0574317862305ce0c0c7d78fcb1ac236f44ea4faba08a1c424eac33713a936f6039827d0136029c02c820b040e083c6cd8d6f1b7a0ac415b90610c0608dc6c68dbf03820c8c2078fe5044d358603982e704fa026c0538059031e416437487b30e1e1c7c7d5820b040e356484582b1038235827ecc237044d3f3e3e186e720b13f2e6a6818f1a753ebe17380fd02ba13ec0cb83371a3306a45724733844603f40ae86710c5e188c69f8d55031e0c0c6bf87331a322cc2570c33b15c12cc619d909a8e67088c6aa818f1afe3fd405380fd0c5e188c181815d1a7e01cc05480a100b219c43998d830bde17d45988d75046a08c4015823707de35f42638d65055635dc13982a09acb19c46a7caf7067e2d42598c2231aaa063c6bf815d1a7e19c41918b3116a234662638fde9663029c1118d5504f202a43998d830bde17d40c78d7f1fea068c5988d77069a35ea598c15d1a7e01cc04d80a100b20a8411b823d0472341c7e58d648e67088c6aa818f0d2235fa19ac059040e00d403042238e6634647d782230332029c05080590cfe09f47b68207041e2cc41188d4f0186416482786e702c6059c3e183350e7e0d5c1a183231a1240f46b34d4f82ba029c0508231013641446a28d4f1a860ad43018fce96633464399827d1eda081c7d780fd0c5e188c181822302ba02a40538b3120a2351469e90611a860cd415585ef1f9f35442d58fce966309f47b68207033202a405380590ce219fc03980c320b2413c37486e70f661f0c19a86d30e7e0d5c1558097068617bc191814b20662cc42ec8b329a331ccc0ae8223014e016469f80c320b23f6482786e71a0e058c0b287c31a321cfc7a68ff71aea09e481ac32306851cce0ae8223014e0b9c69f80731fb2341c399816302ca34647a682371fee35d413c8323206a40f46b281bf044e1c6c3ea86ff034140d668c8d7b0d020b4c1324ff7846e016483a825d1aee35941398211006a0a7403086b90e611cce7ec8d0702ba34fc11180a70142066c3798703067a0c8c3d98d750e6608d41189075038a08dc6bb8d6504220a727ecc15d1a7e01cc11180a70142059c0cd86f30e060c8c3d98d750d8e08c411b803101091bce0618073029e1bc43ea86ff0339088e19d834502ba026c053805904460cd469f807320b21b8c37487d30f661b0435a86d30de6025c7ec8d65006a01841088d77056241dc11b90431a0d3f6604d80a100b23f64030802f0062341c81e80931aee09747fb4fd982ba34fc03983450136029c1498d77207a0ac468382371ae300c482146f38152029c7f090a8866b0574054809b014e028434186710d020cd47d786f31a8a41446b88d3d20c2350c13b8f6d041e0adc6a786031aa23f647fc4d7182ba02a405382071eda09fc2f98d508de73ebc19a805900e6416437186e90fa61ecc35a86d31ae2342c3798031040e01827d7c20b04e23db26b8c05920b21ba43d986e30fa61ad436083350152029c7d78d711eda018413f80350be640ca6b8c09b014e081c10782b1056e08dc833903504fe40cc3018d8f20c235c2833c073014e02840dd8007046a3424821c167010940d603980a9014e17cc2f390339b2241846b94faf80b2) (ReplayFast.packedGroup 6 0x168c14584c71fd9346611e8d189ae3106c2f94d37800a018a379c32320e20a2c2d1c41f0be5069604b8207006a05a636886b900c9057666f8db4829302a4053867102923c2c2f98ff6829305740d290631f3602a40538059029205a40c6818f1a263d3404b86cf0faa1bc438d875b0be619c4785906720b20bae7ec8d3882d305240ae81a520c63e6c05480a700b219c47a781951a263eec1758f0b02d2168c37887d50d9e025c7a3832317121bcc2f28d628b470c8c0a94169814e02a40d28d1302ba418c7cd805902d2168c04b42eb9f7605243388d371ae20c8c5c485e505d535c669b8fbb014e02a40d28f4f1a2606540a4815d20c63e6c04d80590ce2025c36787d50de21c6c3ad8d711e1641667ce8fd981860c8c0aa4fcf8012018a7cecd331d720f9a69bcfbb014e02a40d28f4f1a26065483181691a6d3d3e0d28f4f014e02a46894f4f9f7606947a6814902ba418c7cd8059012e1b3c3ea871b0de23e6c7a781530646419a7a7c09b20ce35c4338832317123c2c34890ac9ae3358c7a78323046e05540088226829305740d290631f3602a405380590ce205240c78d1320e23d3404b86cf0faa1bc438d875b1f763c2c115814d19bf1a446d845a99a6a131c699422b9b7e131c7a44149834a02a40538671045606540a48d1319be35c478585f306463d1c37985a89e8f34e42098d329ae3418c2f981689a27418c2f98fca99bf0524115819502ba06948318f9b0152029c02c8671012e1b3c3ea86f10e363c2c2f985a319be053c00880c3045a3e7469c4cdf8456052419185a38da21f0c37386cd0fa61bf40d290631f9e355a0a4c1491f76168a2d4cd711ac5168e20782eb88163d220b4cfed082636420a4c1a520c63eec7e5822b032a3eec0ae81a520c63e6c02c8671012e1b3436786d10fa61f543e186fd0de21c6c3ad86e71a6e3c2c0a48d631ab6053675c8f4682930524271814b02c606540a6815d034a418c7cd805902d205940b38d13208a416421982df0342337c80585a30b5216ac66d82ea99bf0b7c66f8f49201616b42d282ea9a27344c67f903d1fb134de0ae81a520c63e6c02c80970da21f0c37380a71a5a416416f8200845706947a6906320e205747cd80590ce20c8c13c809704561b3c3ea86f10e363eec0a78011045a41dc69b8dbe9e9b02a405386710be6425c859422b82c60694831907104f20c8c0ae8f9b00b219c404b86cf0faa1c6c7dd90771b7e357c785816502ce36c46908d0f0b563d3411b822aa0ef131c3488f498ce23d22838cfed098e3632833cd6b1b21413e6ab81651a353f666968cff1a523d340df8fd8a08b0164080504384020ac416f834506853fde0d2906302ba3fd68288ff91aa10f9e2d583e69fbf0c8418e8ed49f9f05740d290631a8601640ca8d2d20b21bcc199819a9f9709e48524fb388ce3d2e06181009ac31ae43b1414d829a35847d98fbb1b393d1e2d583e49d7309e41918013002a05541f0822c9ac305740d290631f3605346c2827900b2025c36887c30dce05740a68d45034a418c6c2832300b21a047dd8d9d1ac235643488d9b032a34bc06180ff0de60b7c0b1816502ce3474685909f04ca3d326b0c18f0bbf1a446cd414d9f76177c0d2906304e605340ae867f1d7235c46b08d3b1aae0d5c1918fcf16b135c62098d709ac3063c0a681a520c609cc2ef8eb902ba3e6c02c80970d9a1b4c3e987b30e5a1d043488fcb1b1a0c8c1a182df213e35846b74eb982ba06948318f9b00b2358c6c89079031e36fc7a580970d9a1b4c3e987b30e5a1d041a18f471ac3084411c829c8bbf06948318273029a05747cd80590ce2177c6a88d6320f206340c78d391b7e030c7a580970d9e1f543788d6102a9177e02c815d034a053483182730bbe3ae47e7c5ab0ce21a447d1818f21293e8e33890b09ae319c43a184151ae10bae17582e31da93e461c685528bbf3e6c81f85df1d73355c0c78d6b8d2236322efc67106461a442ef8d6b0e361f5436780970e8635c60c790b09ad708ac14a89f68bbf104c04b86cf0faa1c6c3ad822d002a0f920a6c3491ad6069405480a70bde19fc0cc8357029a35c4831827302ba1a042ef8d511b22346413281c3034a418c0ae90791aa2029c02c81fb1b520b7c17883431a723f3c39f45df82ba06948318f9b0152029c05080590ce2177c7ab82111d7207ec850900f0056070c2d5907a9d7305740d290631f3601642ef80970da61ecc3a086cd0fa61bf433882df0686175c81f8bdf0296066a6b8c297053227a414b82990152029c2f7815d034a418c7d19078829b19fc0cc81a50152029c6b585ef06ae418c0ae86711ae20d245f08b5b17fa08946c88d430d2205340a5833f1b1a06548278d2c9ae3069483180a9014e35ac2f782730cfe06641ab815d00b20d247cd82a116b62ff42f290789ad719fc3408fbb0c1d35a636680969a330d241918a70834b02a405385f303491c1e33884111f59088e1918b82834b06940eac28104fa360a0d2c1a5031a088c0ae80a70142016468c8d831aa2358c6df8f4b00e6025c36687d30e0e35a46c88235046206ec0e282371ae6081c01a81d49ad305746a8807300b23d2c04b86cf0faa1c6c378809b0ce20c8c0e08227046e3d3c0a98d61898e3d2268cc22302ba19c43488d7f1a9a34646c683231ac2104c8584d619a32))) (q (q (ReplayFast.packedGroup 6 0x1cb435a80151aea082c0328005000e17a40aa81f30bea0ccc1514d138ce241946ce8b890bae2e2a38fc671194a178465141a5834a344c204840f08161c7a689cfb3034a0a1403980591a26025c36887c30dce41347ec828520c600540a486710e6614447a5832310de41627a5c46700b211f47a58d2c8e6719c46c68dbf1e160c8c3998db0a09b0694831807300b241347e580971f6606941429063002a051c0a48671213a02e4056886f0d2241e284ec4fb0d22427283ac07900fe100a826c1a5050a3ecc2f94ff7a09a06827f6c67117053ece0d29063083e3f2c0398059012e0054338909f0d223ecc1918b890bc22e1a7d9c41d1b193e7e7cf80969f3b09dc7ad4eb99d720f8a66fc7d50eb506960d28409081e102c83e8f48834b069400a80730292016434186710cfe337c288850d08ce41f40ea80970d9e1b443ea87c30de21c6c3ad86e720ea3d347858fb508e20b847ce85271fee02e469ac07d050602b266fc41d034b0694175c671081a102c85841a5834a41f40ea86711e1601cc02c80970d9e1f543ad80151f660f147f68d3519be01cc00a86cf0faa1bc484e82eb024236e27f6c3b706b60eba7d9c6cf0faa1bc436687d30d6a005403980591f663fb41918d379a6e05527f6c6711e1634d636787d50eb600540398d351fd9413e02c80970d9a1f4c35a8065000e178a0d2c409002a01cc02c8671083e075404b86cf0faa1d6c785909f034a34d266fc3e719bd34d634883e31b61069602c8015083e102403981d5012e427c0a486cf0faa1bc485081a5078a0edc1ad8d351b6f119c1d84d3588120b843488d351b6e11dc090904ea13f1b3c3ea871b0de201cc7a48fed1d72427a850cd7f0d22360a0d2c6711e161b3c3ea875b1f66069484fc6cf0faa1d6c204801500e60f8c7a441a5881202ac052801500e61a440d28db107ce36327d9c6cd0fa61ad47d9509d8cfe1a0c29180150ce2088c7f6509b8496100a827c62f0c46413c08a812705f5413e05580a500e6009c05e80c9046a05540a88323209d425604b8fa10201424e82c908b80f2100a844c671210f01fc1f74fc19f8217745d34fc19f822e8a840c2e720ef16ac5754f6d850a02b20a6c6f10e361d6c0a64f3b881e1c7e7ec8f48802b19c47858014853b0ef42114015853a0c8c00a8073029201643388f3b0812144423390771f6a34cc06181010dd21ecc38f8f6d1fb2103c6da4f6d9a66102413c8d7d03820b9c1168f6d0bca082c6da907d1b2d41de2058f3aa0670d245ac4f3b853a09e400a80730292016433880970d9e1b443ea87c30de21c6c3ad86e7206605347da841d1e7634ca819c29d04f201cc02c80970da21f0c3738015029219c420e851108ce41d47ec8f4d20660b847da8d32a0eb19c40a4841d0a22119c02c8f4b1f9d40ce3388015029210742888467053a09e40398059012e1b443e186e70d9a1f4c3af8f4d05c23f3c2f485f51de13f3e7da8d3885c301cc1704fb380b23f3a0a6c07302993e163f48692853b3e14819840f20660a0400a80730292016433880970da21f0c373829d20c63ed420e8f3b1a590a7681980151fee41d400a828100e6016404b86d10f861b9c14e8f4d829201643388fb5083a34ac79dcfb30a210a7603e828100b2025c36887c30dce1b343e9872d029219c4317862320ee02ac28884671f6a11c4181907b04163cec1198237053a0a7c2eb900a9e771b443e1870d0d9a1f4c35a8059005606ec0e281f305ce3cec69483b71e9941ee02c901f020a34ba83bc07d02921a0c338867f0d0208c411a81c504d61074288850d015a11c40588526a0eb01f400a81490506416634186710cfe1074288850d015a11c405c85269fef0a0403981490ce235d47da841d1fee34b2819c0151e9e36d42058d9100fa40dc6c181d500e605243388fb5083a34e47fbc51101860b9c2338fdc9fdb1b343e986b51b2201f481b8d83066a40ca7a7c4211e9e3f6614685f29e9f052421082e90ab23ed41a38d751b0a34b466ec20b0ab70b9c7b6455984e609f46bb44c58ce21084288846700e63ed41a38d7505c234b21a3c28b0be50ba6210907c85c3030c1738fdc802b19c4785801484970a0c83a4015898a36c417484c51b7e104c03980590502025c36787d50de21c6c3ad801520c605346c6401585d213146df841300e6016414080970d9e1f5438d8d7f002a36342d58323038208b200ac4c51afe0ba46df841300e601641408097098213247a78d9b0416092c20980970d9e1f543ad85d70bba0f9400a85e2849701f414080970da21f0c38686cd0fa61cb466e82a31fa20d1c11b8233037607142f181f31ade156c2ac82e104963b527a7c07d0d9a1f4c36084c500e60a0c83a82311a1e08dc3794f4d806a019266dc3650166101a262cf8509891bce0188088898b0ba426384bf8d2236d2174c6711e1612fc6d884c109923374379807300b2102c2d180ab04da0a1c146828b1b3635fc6c6820b0382025c36786d10bd21f543e185f50e361c347e8822d1eb608fc11d85ad05d1069602c9037046a35fc0e2827d034a35ba25fc5a3051a0a1c13680ab097e131426386f300e619c47a68f0b19b505a60b4809699b7016466d8d971afa10340e0820b012e178c36686cf0da21f4c3ea87c30bd21cb438d870d0bea0a7c11681f30b7e08ec29782e89e9b) (ReplayFast.packedGroup 6 0xedc23382df03ed005603280c520c63ae4338807b0292058406580bd0052009c7ac8fcb00b201dc364801520a2418c3df80590d9a1b443e987c30d6a1b9c08185ab1a363fa401982df00c604041db846703ef07ec05583ac82071b443e186e70d9a1f4c35a80591a4600cc0318101076e36da062c10300ca075411f8f5903ee1b8c06241f780ca0754081823f00f63d64338814902c2009c05e85e919ba102c802823700ee19c403d814902c202f47ba81631eb2016404b86cd0da21f4c3e186c10d6a1b9c7a48d0503ee429c0428d0700c209747f941f780ee016404b86d10f861c3436687d30e5a1b0411b801520a2082c14f85d50bc607dc00381bd05ce0224694825d19fd341602c8d2f1b1235da66ec67100f605240b080cb017a00a47ba81631eb23d2c6d68fa0847f00546a88eb91a8a352c69f80770826082c03e801520a2016404b86cd0da21f4c3e186b50e1a337469282e71f3e07cc2ea81bb047d3376105801519ba03247ea8d1499bb01f400a8059066a018469e802f006e071401683631a91336e1a4819a8f7f36f469c470f9b2e36142d58d9c8bd302ac11a87be80cb107c7ec8103083e019403d8f59029219c40b085f3051602f42ac80590e1e144423385e91aea34ac6be807502021ba43d986d30d9117a620f867102921c3c28884670a1a040c032807b1eb23dd40b085f3051602f4014801b004e1564341867f0d0217a466d820b08e20ebc30985270b223e3c0d8826703ca34144e48337138d336e6cb901f1a5e01dc2058fdc96630b9c083470f8206107c032807b1eb205243388161005217a4311867f0d0218b41d783b509020f4430940658ab200540a486711a8a352c69f820b00ca144423e855b1a49019600a83471a8601dc6a28d4d0e0e0192261c4c3097a3b52371cd7d19ba34ca1f7c27904e63612081c5a302921a0c33886811a26040c831828516623ae403f83ef19b63db2081c6711e16168c0ea8d13002a41440a480590ce2359403d8f591eea05845988163005202f406582831f4614442338dad1b7216ac6be8d331a3e070423882e7006636bc08186e30dd21f4c3d986d90e1e037c0fc844d0aae36ac1d783cd1b6536e67a58d8a9b5b19c40a4851100b234e46918d911b060b9c01984711e9236e437186e90fa61ecc36c870f01be3d6c226820f1b5a0ebc1e68dc09f470a0c7d08f4f1e9719c403d814902c202f47ac801520a2016403b84130b5635d47a58d2c9f4319c403d814902c202f47ac80591b2236fc7a48075212e3ea27a6c6d3012d359600a81491aa23ae403e828320b23592598c6830ce22cc275cc0151fe9344e05580a50b4605243388f4d20c63f2c6898eb89e9f1a447d14f4d8b46075405580a5029219c475c8f5902c2009c05e82351e161efa7a5c2e70d551efe204801520a201643df8075012e1b443e186e71e9216ac6be8d891a653d2602c8d391b12360a3dfc4090156029402c87bf1aea34b403b82e7012e3e847f44eb9881202ac052801520a201643388d511e163fe46a59061049608c403b8d3d1a0208dc04b80351f8a02226dec5ab1a59362617380fe9acb1a446a645a3850e168a69bc6830d0241d2689c16119b3009c0fe4cd384f209f46ba4b3180f63dd40b080cb015a02cc05c81888f7f00540a486711a96362c7db81608f43362c8308d6c8eb7047c18145df86922d422a0cb311ac90bae2048346847f08cc11b8fd080cb016404b86d10f861c3436687d30e5a082c7ad833b2011005600a81490ce218bc31180650812103c20582eb1e923cec7858fb51afa3d3c1818d33034b0c8c1738ae2818b19c47d84065834a19fc34080c50c1e0054039814900b219c411f85df00ca418c7e580970da21f0c37385410bf61a445c5873306463d2c2884541818a01948318fcb00e6016400a80970d9e1f543ad871b0de21502032c0c503aa01cc02c80970da21f0c37386cd0fa61cb411f81a50cfe1a0430780150ce201942fd869117160cdc151820b1e9a35fa032c0c503aa01cc02c80970d9a1f4c35a823f0bbe3d246c1820b0f4201941db83c5077a36e46d68363075a119c23b82e11a711e860398059012e1b3c3ea875b002a00241f145df818a1e848318fcb00e6016404b86cf0faa1d6c38d86f120c6031400a841d0bbd1e86062823f03aa031420e80ab014a1e8411a8231037608dc850807300b2025c36887c30e1a00541058f5703e60b7c59847a180e6016404b86cf0faa1d6c38d86f1018a00542efc7330d2215067a48eb91b2108fe0d2867f0d020314307801500e601646ce8d13050201f481b80971aee1b443e186e7047e177c0a486710a2211f4233907a847f069420e85de818b0314063c41f1fb103166de85d3034a005403980590ce219fc3408273012e1b3436787d30faa1ad4378871b209a184c2b28d8906462e2469b8155077a004406380c5044e08fc11c8b870a5e19242ae879f0f421f9c3ed87930f7e15043108b8519a6152c66c4d899b7a09cc20f83471f660edc1de83af06c63622826c41f0bd136f62e981a5002a01cc02c86710cfe1a0466b8f0b083e0d1c6cb8fd91b0a41942ac8b89012e16b42f48b870d9e184c32487d50aca157437887a102aa1f6c06380c51b791c7e2fd871e9a6f005403980591a6d3ece0398059012e1b443e1870d0d9e1f5437886cd0fa6)) (q (ReplayFast.packedGroup 6 0x188c26241978cfe041c1ab8103051e0bac0cb831f029a01e4057841d01591bc62fd8fa4863f005467d8cef19d216ac1919032832f041c33f8357063e0c841138559032e08fc6bf42eb8c5e188c38790651b3a2d64348900b1b363ed4181410382060baa36fc6df19e9040e081828b0dc50bae3408107020601f41458231046a071413582eb01621cca175c103051601f411a81c5046208dc083855900e61bc46be8d971ada356c02e820506920bac7ab46f1820e040c14586e30d0201f41458231046a071413582370ab201cc00a82eb0de2108405680af0e4233c2378c67f06ae156403986f10e4202bc399c41f01591c8600a8ced19d23f9c02e83491ead1bc634186710cfe366c263852317b20cdc5c141039f76040a371c0a90be50c7e33f810706ae0572081c107002a040c67a831f0dbf04d46cf431f9b160c8c6cb86830ce219fc1ab8d5b06920c7c36bc67116a21a0c33f8db109fa2d3c80a8b528dab04d46d045df8cfe04d41a9419f833e25dc4b7870307be40a2286c62f0c46366c262c4c70b521504091830286431a0c3408267030a0c8419184c50a1a131c6af8d191a1d14363388b5114ee0d2411e8d02898b19c46ac8d0b1b36059c263895a864319c46c28d091aae36340b38349098e25ba113c0150ce233bc6788ce90a160c8c2ef4103820e040c1138321026a35ea190c2271aea0c8c0838d770d0619c433f83571aaa0d245a884c7063e35fa113c10702061564039867100ba0c8436b84210a1a0534262832303821b7c11b82270e421e3436a86c88dbf02d40d78fc2898b156420584c48daf01742ac814d0dbe0c8c0e086d7081602d403980970d9e1f54378871b044e08dc7e18f9902c63484060814e8dbf363436bc4c7026a16a631786230cfe0bec1a985408643041c08185590d0619c433f8357029a065c18fc42103ef1434288849d0a4d065e057805d00e6057419181c10d921b3c3ea86f10e36089c11b8fc3032e058c0a9814f018616a20cbc0af0dad057633f86830a4619c46c28d571b1a0d24086c4c717b1040e2ac8073002a33b46778cf100ba102c19181c1012e1b3c36987d50f661bc438d8741044e08dc11e823919c233ac03c804d02063e640588ce3012603040b1814e82070c8c00a86830ce219fc6748103069210842868511206a149c173847319c9041e08380a1014e04346a58d3f00ee017413e8fbb1fea3544830824b0462104c69e8d01046e00ec0a4410d820e029c05080150c5e188c68d81d5021a33d46be8db502ba0c0c69982e7032e362c11a83211b66155c3d081f6832f35f402e8db500e60c8c0e08aeb0bca17847af81f882bb043400a86df19e904360ae8107032e18bc311810d0606346c0ea831e8d1f16ac83f431f863e026c33f8681029a010c18e86091a260c8c66e867f0d0218243418d831a7237041738ae915da0ff42b883cf15b9065e3178623021a0c0c68d8107032e057483383230d1e19c45758ae3045716ac115410d820e06540c68d1b03aa026c05380a10cfe1a04174810d0dc608d4091832106aa182415b46e380e61ccc191823f0dc636fa68dcfbb020d1e866c587a1046208241558d1593aa275a689c18f0136005434186710cfe33bc6ba8d2d0086102c17084670a0e01b4597c4b30a4d1cce33f86830a4619c48388b2b067e2e0a081c67f0d06148c00a81028e2308242f146eb8ce22ba4597814b12951a361919076863f00546778323063d17a61ec83fc864302dc00e831d87aa01b218dc321063a1a3476a42e9802a33ec0d2c69119ed041e083815d849605363408683080505268378088820f3e6c0a481a51fea0c6c31786230606334c3388323029a35f46998db500ba070406182e715d61a442f08db103f21074288871108ce1e343758106829b0c8c31786230606334c33882e902ba05345c487bf0b560b9c6c1414d85d219c42f4850d0a22119c23887331b0634ac7f0814d00b6030c3ea86e502011cce19186830cfe0b9c3df8d3120162d641a6852682bb18bc3118303083a0574347c5e90e661504348834d1b5117a626385a905ce35fa174c3230ce22b8c57583df098e1efc2d58d8305d236fa261c93b0676254a18fc01519da33948408cfa863706947fa814919a619c46c58d751a5a36442098d6b05d31074288846705c1069600a8287034a339c05b841f05d1088e347831b063e130a0d2c28702921a0c34085e9083e424c14386830d02069405b8222834b18bc3118303002a19c46768ce50a1606922f4c287002a1a0c3408cef016e107c111d08b015905260a485a31fea17a408e81490b46334c7da8ff51f36088c7a78d0586461b8e20985ab10fe1b8a111cfb504561a0c33f8523044533762d58fc08dbf048c6cf415d82ba19fc34185230812334c36f8d7f1b7e0174371d06d02991b7e26382238ce2088a2f4c0150ce233d467d83230b562e247da850a85d334dc056423f864619fc3418523098e3fb20fbc5f7168505260a48fb520cd052600a8cef023a0a1c00a8cef016e350c6c586830ce219fc20f82e9015a148c6c684c711a1040e2858fec818b10847ec40658f661b7a00ac6711e16019406290631d7219c403d814902c2032c05e8029004e3d647e58059002a34cc68f8d8b006601d4081809708123cea081c0590d9a1b443e987c30d6a1b9c031810101fe) (q (ReplayFast.packedGroup 6 0xc0c08180b70d0619fc3408107032e0d5415882691ff6010c09f822780da06961eb83fc832f040c317812f05b5041e0628f590c5e188c1818103016e0a1c669810700ea051c80d867f008e3b9c1db819706aa0adc2fa8d9f034715040ae83df1dc5065e14386830d020c44820840282bb016c02e8d2a820f3d646c58d751a5a01dc02e82e70816025c36887c30dce03fc05e86e31e81040e0a3901b00f6005467a85a319f616ac6778283046a009c7a0819303490316062810320c6031c7fa40c582ba041c081862f0c4603140cb8135023a0bf40d182271b51068e146862f0c4607da0cbc107018a065c2ef40c582ba0c8c0cb81070206418c00a86710d0233c414781a3018a27bc5a8829514ee0994150c1c3047d031600a80c50a15068e081823f003a068a147c01519e233d433f868119f6183c17441a3a0c605340588079002a33c43388681051a08fc0e18ceb04ca08e40498a7703463be4285423f851a07f2113c4c51b3d065e0818107032e0574113862f0c46047409a82fd04630a14100422786460a1400a8cf519f60a3c2d5818f110641620fbc2fd040105760818107002a418c67781351b0d041e33f810706ae040c831815d1b2e356c6c5834906462d6436b80c51b6a17845ab419f838607920aec103020e19fc1ab822720c608c4150815d0d061a040cf806d079e0ff20cfc6830ce219fc04d809f03ed05760ae823f0646366c6af8349033d0a863418681098108c6081828d020e19fc1ab822720c61a0c3408fd9013e108419080430bd608ac3094227a0c600546788227018a0c7a115c5e900d9041e08382a10462005467a8103045636d48318d8b1f960a147cd82eb081e025c1a1831a8463016c1188d32863702dc14286cf0da61f543d9871b0e82415c18d90908983010c02484048543040c8318f9b020e08ac15080b70cfe1a041758609083a0c741ea84bf803e0eba1a1c1bb03f90c6e19180b7050a0aac82142eb816e0a1433f82b706aa0c2c10042a1a0c63f2c00a8cfb1a0a33ba115c103050a041c21085f2820f040c0838db1018e12fa083c103050a418c7cd819720c6420c205867f0d06148c7e58107045636fc6c683230b5606fc43f8fe5045908ae11f908c832f031c08141078ce2359c6b78323098e2e0a081c1070206351c00a813519cd041e0818d4b020e15646a2867f06ae34ec1a48197045635443788d44846306547da422b9a7e102c03b822b00ba025c36987b30e821b343e9872d0692428c15082370462350c03e8ed2846340fc112834303de2d5a115c421200d065e08381031a7e15646a28d3b1a9601dc02e8d4d0e0e025c36687d30dfa0d240d08d3a821b011c0364103802a043436f8103020e04342ac8073032e08ac1188d7b00ba17ec36486cd0fa61d7c7784231821a00547ed8073020e1564081810d0cfe1a043078197082608c411584c1026a005431786230bf6047c1818ce505ce0b8619b8aec845708ac6ca4231820e040c0868231031e0b840cb862f0c460bac18d82fb1b0e1316191868e863719fc340860f0636065e0cb8da885c319fc2ac8073068a0d4c0cb841305c208ac260c13500fa0054676805d012e17ec39a86cd046e1f4c119872d038a3f9c15142e18cfe0d4c0cb86810c1e0b8418dc13505d3005467783230b56404a170c67f0d02183c38790651f8108c60868231002a1b7a118c231021a041c00a82e10daa33da170c62f0c46131c2d4875b0a810a3e00a81a4846319fc0838353021a040c09a82e88457005409a8cf0832f00547b0410d8206041c2ac80730c5e188c33f8357032e0284053810d1afa365c6da8d5b00ba0d2425f8db1032a0c0c699900f05ce2b6c19185e50bae362c2f382a0821b065c05380a10cfe041c1ab81030c5e188c0868195060608ac11884c504ba0b846aa8cd11ab2358c6938d5305ce08144ea828e85c308dc3178623060615042ac807305c20d2480783df06361324695805b09811326807805d0983175c150431b9b0635cc02e82051ead0b863178623060635dc66b8d9d203e0a3c80580910bc21baa147c5410982132418d900e845718bc31183030cfe0d5c2ac822b051e35546ab8d631a4e0b9c346428f8a82130426480730692403c1ef87bf00b6025c36987b30e820a3c2d585a70b4233546ba82e705c22b6c3258fde851f360c6c882e7206908ae387906520fd043633f810706ae0054086850d19e1067e3388b5104562d620cbc1070206156403981971afa365c6da8d5b00ba0d240d087030f661b4c38441978cfe041c1ab81030ab201cc3418671032e0a3c086819f0e3e35546b181f700ba1d0c03e80ab046208dc12e85fb1aa608147e8431b8b4e168418d8ada8e3f15641a4871f1b061bc633f86810c1e1bc238fc34900e6017438f84131eed1c7e02e834900e619c438f851108ce068438087c30dce3f3c0618b308e3f017403e80ab046208dc12e8f51040a35ca0cfc4fb0ab21a0c3388185098a02ac2888467033e35546b1874305c23ed4693419f80e60d2438f8d0702ce1fe40cf471f80e601740cf81671a22104c1708fcd19fd067e338819e821b041c081867f06ae1a0c340860f0a4604346b18d5f098e1c7a086c67f0d02183c1a486f10ce204346df428f8cfe0d5c00a86830ce233c41478d9b083a07da262c07d0d023e24118428f8c5e) (ReplayFast.packedGroup 6 0xda61b183a286cf0da41b386368de317ec20784248ddf1a54337430187aa043217cc2f90c520c020a4c0710291178e02e85e28dd70dac78046e981e23b82373c07520ad1b8e20684288dbf09cc85143e780ee0f9a36ec07120b91b5e03886f280c30164030406780b2019a031c05900c501a602c80688a8718ec2a1414f80e6053a0f9c05d03e502260388088845301d4114415180e605420aac07302a90216038808487cb01dc1f2415380e6054a0fcc05d03f107d602e81f48203016c080410580b604121f1c07707c5021e038808688af18f422b44558c7a1152229c63d08a508b603a822c8cbf18e432f46638c72198a228c63d08a11b5675f8ebc8da70cb475845458c76151229ec63b0a7914fe31d853e8da31f2c3d146cf8f961c52366c7cb0f2d13763ed84dc8d931f6c39240178f86005a361c7c30ef51aa63e186dc8d4f1f4c6b444c18fa61302352c7d30eb11a8e3a6874a8d431d3439e468f8e9a1caa346c7910f1119f63c887748c431e443b845eb8f221bea2f4c7bb0f59179e3dd87a48bbf1eec3cc44c98fce13222d6c7e70f4d16a63f3879e8b4f1d143c745a58e8a1dfa2d1c7450ed116863a287568ab31ecc3be45418f661c0a262c7d5098914863ea87508a1b1f8c33e450b8fc219f226ec7d90cf9136e3eb867c89b31f7c33e44d78fba19f226ac7c10c4113263de8620802f1aa400b44c58d4e005a260c6a3002d0fbe02e8f9c87bf030c07fc05b01fd0f6634a8f16846b01f411a422f80fa08ba119c07d04650f5e33884d6868719c426c43218ce2136a18fc67109a9024e03c809282b701ec0ad415980f605620afc07b02bd0c6e33884dc85d70f7404b42e986d63bfa147c0471dcd005600a8cfa8497005467a422b802a33b2113c01519d5088e00a8ce083f7005467c41f78d421a2a0eac7bb0e51069634f8ec88347174413241978caa199a0b0c69f1d9505762e883fc829b063c288410384fa017481a8f5b0e1a1f0c39f40c795c60cdc57b40c58fa61bba04bc0c5032e025c08380c5051e025c7ac86830d02031c04d806d029a3fec0d2813e818f031414780971eb201ec34186710d023dd40b080cb031204fc0578226812f040c0628015012e04d467a807703163dd40bc81631f1e3d6400a8cf119ca3384671827300b600e406380850d861f5436786c8818f005411b823d200a33ba04bc67f02060d5c0628f59002a1a0c311862d012e33d46cb8d5b1a6604bc1a481391b5e031c0c98db10a4212042348bce818f36bc7ac8d331a3e02fc02d8d5b1eea058c0cd87010f861b9c080846708d2412c6d840978206057483183ef0cfe0d5c0628097025e04e40ea805b018e029c0c981fb0346345c6ae8d5f017e11a411141a38c463d6431684810cfe1a0c29081f70692068a0fdc411215d068e02d807700f619c40d1815f02c63de20fbcd991b3611a45e7833716f9068e02d8027017a07ec16f81f701fd031e062810320c60fbc0ea805b00f619c40b080bd0816031c0d1822383ee04020d1cd5d08ce11a48258d5e818f03147ba81630206418c1f781d500b601dc06383491ef1031e062805b0206418c1f781471a3a031c387901b05be068c0fbc6e90f661b4c12541d580ee040c83183ef0cfe0d5c0628f591a4e34bc1a481d503ee031c7a341d5a0c6226c06387be812f01dc7ac801519e23394674805b0692075467180bf012e064c67b84111eed025e00a8f5919ca016c03b86711eea058c0cd87010e061f0c3d986e70da6040404b8467081210442888cf683ab00546778cf1199e19c43408ffb019633841338f41047a4044545819314e216942d6822319ed05760628f5902ba040c00a81d519ea35f46cb8d5b1a6604bc17383491a3e3fdc0d141d5818a3d643178623060619fc08183570a8215640a3901b02ba01dc1ef81f703aa026c115809683ab03140818f590c5e188c181867f06ae15040a3901b07be0754147806d076e3d640ae85590d4a092a115cf5902ba01ec3388f7502c2058c05e822a849701dc364422b8d9a1b443e987c30dfa1b9c07f82e71aee336c6aa41f79eb2349c69783491eed07562a0814720360f7c03b85591eb2057400a8ced19e2339467482e70692025c4eb86d11fce1f0c3738fef034702fc07f410382060a140628f590c5e188c0fb8103060e08c2081c0c50206065e0c58f8f0299041e00a8cf2820703147ac862f0c460c0c081828f020e075405b8147203601ec341867100da0edc0d1824b050608d4013815f0312409c09782b70bea065c6cf41a3818a3d6431786230606040c08381d5028e406c33f82e906aa08ac175867f0d0218240d142eb816e0c74147c04505d5068e05b8f590d020ae41348ffb008604fc03684b7034508ae08180b70d0619fc3408047045601ec33882b7051e029c80142eb80f61a0c338902c85d3040c097862f05d20b6a0d1c15d00860bac0d18d7d1b1636d46b68db3038201d420785570e21068e0ae80770f7e102c18d85ab1a4602fc0d1431b9aea36446b38d8f05ce155c1048f9e85d702dc036862b0d020f642a9859685d319fc0818683025e02dc340804706220a3c115c22b0c110a3e34182b70572029c12f81891ee9068e0ae80770f7e102c04b86d10f861b9c07f82e71aea16ac6c141078d061a0484d8106832f01dc0d14107850e03147ac862f0c46))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c12987230b5a349a42bc8ad1a721e1431386231a6e1a2c22e8d01117e17a431e8cf709b11e163c2861f11fa0dcc42b88370ba233d445f845b0736239c46f86970d16333e30f88fd0c4623d433385bd0a56333c2b2853d19f71b343d54cf590ae20dc2e888ad11be1dbe69c861f11fa1a5c3b788d90ce21a2a3b7c07300ee1dbc3f348578f0a215c45f8d3719f633d269bc5bf11e934ce34a868a99eb34e430f88fd11be33d434b836507e2147420c90890d152336786866b0caa233267ac373115a187c47e8cd119ea12146994cf5915a1e1406b8d3911be18f403b8daf19ee335c22b4cd18c3e33b447e48578736215c66888e699db1a5c46f4cd18b8a2cc439185ad19e92cc62e2807100ea2cc242bc33119d91e1646f88ad10ae22fc69c861f11fa01cc03b86970f0a1f9c46c867119a21a2a67cc6330aa5335e310850a99a322b442b88bf1a7201dc03987850fce23643388cf70c7a16e42e88cd1106e17a466b84d899ef19dc67c85c919a2173447c88f50f56239c29586cd0afa0de429e489b8d2e1a2a3c2c61f11fa1a5c42b88bf1a721dbc46c86710f0e17a444d878511f1226e30f88fd0d2e226a3b7c7870bd2187c47e876f06e60de44738d0119ee1e163c385e900ee01d4693476f89c21e143b7861f1a6e23f269cc4f111bd34de7868d33919a1954698c3150cd533de47c858f0a9a1894333485789ea117c313861f11fa237c34b8ec70cd6215c18b8cf68e6f13a421b845e8c3f34c43e390210c3e1cdc4734d318c3e239c3d488f51a5f16f46674d0f8eda1e5429e861b08a1133e0398077085a10dc21a88d9119a13f4267461f80ee01d468787c70f52237c30f869b1a5323e4693c8f50b6716ec2d9461f8c3e343c3e3878311be335469387a91a021a2a693c07300ee19c469488d90736349a696c43708c5340603b80750b72171c6804d2b83be0b6a694c07300ee18b4338846311b2349e3f388be9a4b16442a64d238122101a690c31105b9347e32c82fc9a1f343c46f4d1d872a119268dc69f0a39346634d85269a2f13642f485b49a2710d422f4d0f8c3e13c467284831a1e22b424588bf1a230e6c2324d0f99ca120c2e684f10c3e01bc1c983fd08ca22fc24388cd1a1e15948104d0f87b615342aa804707520e9c29b9087005a14040858ef49a0f0b1416c4d038b5a1c8a39bc5831035187e30f8737117e13943ff887b90f6237a39bc73711b210dc30f84df0c82340c32f86610906117479c839b115a16044734d038c3e1cdc46c867109be19dc3e387a919a2340c3454d058736154a681c61f0f52237c33b807700ea1a6c680cd0111f133d666788f48e6f187c27184e11a05187e06b807300e2341433c861f02ee341a37cc65902220bf230fc6f90e6e341433c807300ea33d446c80770f02187c2664d059a0a03b4685cceb0ffd341667a88d901ae18e4039807700e2136c28587810bd61f9c0bb8d0299f70cc46834cf599ea34142e488f899eb33ec46f84e70ce2035c67a868b0d3e225c1978d0781da1ffa67ac6390a1617ac039807119e9341667d863900ee01d468284db0b5a3402682c68519f6237c273864100ee01d447a85d70b661eac2f487c90fda1a4c27d8d050af6239c2e78cd7106d341632e84830a39340e3ff80f9117d340647a85b38bae16ca67ac1770ffe21ee67a887a99f733ec46f4cff8d361a2a67dc5b909ce19c467cc87b066e1fe444b4cf78676225a67ac33f10ae0cdc44b830519e71a7c0d8835499e30e547874cef8a6e00b2676c0ef0ffd33ae195887a99d31dbc229461f8c3e339e192887a99cb19043304ce38d3a1a2a670c5370a6a00b266ec5ad09b5336e21b831e8fcf13843f34cd7865221ea44dc68b0b72226a66ac07300ee137c27384ef11b21f9c45f4cd3a0561972117c1c5045d33462e688f511ce333e03b807510fd2cc612a81d31035275e3e487aa93ab1f24330489b80ee01d42e388e711ea21fe29585b48ff31a7c34547e7886213323f1c07708261a9a3f0c4eb06411f7e1b183cb07591f7684383651ddd1f6e7cb86c08fb300dc10b83c100cd1f5e27981888fab064406781588fa7174420245258966147e29286870a3d1f2e042874d8e9a06723e1c0d102b11f067798f0903711efe05b87bd80923b923ddc2e701fd1ece21e84e70a020c7a3d6c0cb031605e40ac47a783ca0b1c16b474386c611f43a140d382b23dcc069831e8e1308e40df87088f4b00a41da47a3897614423d0c079030d1e7e1b7836d0c6d1e6627883fc8f2f3da40fa434f869e1a2a19ac1bd066a3da40f94791858a0b523c7c2b50f1b1a741aa4789883a0ed23bfc3cd075d1df620686a68ef700c41de873e8c0b1724302868a8e7b1cf43724775850e180c15a473f8e7e018a3b8c6c1010d1da62e4868a8eb7103c35347598b923b6224ac495086a3ce23abc0c902291d460ce80870e9b3f4c37f474b8d521b123a2cd6108451d0e20e83ac8e831b14043473f8d6e1cf67e980868e6b17d42cc472f89ea117a395c3a30b9a3bda394c1011ede07e2130c2610d151c9639b84da8e430f14034471f8d4e3dea38dc44d01bd1c561b183b48e231ae4033470f883e1c361b183ae8a1b1a8c286470984de1cbc11447078b821372381c363079a0e8a2a1c1c90a851bee1c985cd1e26153226ac46b0cfa1352379c6b900d1) (ReplayFast.packedGroup 6 0x21ac6a0886e8143020c4198843062200640118699058219d4050866910fa0c6c43e8833014a028c04c807f00fa221c40582b5052e07bc7338e61110617b42d58e688637163c43c81e51016074c0f78e5681430294051865501423bec436887d0636220c2f985e11d4119f603f8079004a006439583fe8c3b153c235c63305a90f860e9854486870c4434c8d7481070cfc041431b89fa2342160c0a30046080a050c0a5014201fc03d86270a1e0c6a041c8510106218c18882c11b3a1fcc0a58eb1105d0b0e24d8d6c85831a6418880a5014201fc03d884d09ce1ecc1a183210c4e19ac6ae835481070c4403f807b1b6a35dc19f87f310a23ae442384e50106213427387b306860c8442484fb085a191424387cf0cfa11aa041c84709ca35fc1948639029610c426d87810b5a1f9c26584110296211c2728d7f0fde0ca403c806f00fa01ec6d8885f10b608941f08e030e4a020c30e82c3058216c426285db20d536c62788db09d733504426814b1d6301f403d8e45044a216a711c1b706b1387e34f8311112d370630d82dd01ae11526dfc62108a136f62e3868a9b7313e42014d7780f201ec6bb4db789ba1f1c33147cf865218e43e7850b1d8235fa6dac33f105d36ce7118e1f02ce37d26d8c5c920e9363e03c807d0b9e363a6d7c4a508b936b66cf880a9b3301e403e82ab1b31099e34482669b3b01e403d8d9c9b5716fc44149d593aa135a6bec0a5014201fc03d8d7d0a1e0d0a6d0c52b0a7d367e2c4865e9b3b13cc0d881849b3710c42294d4180fe01ec274843706411c9603e807b064a35043924d998b96099a3dcc7b909b1365e26c85df0a79364613380a301320ada6c7c1df04d1337666e85b09b1b052c1128e449b1318cc16d4d878b0615ec41348eb91d617042de890291d723ac2dd88ee9b0b1a7c81d4d83851e0d626bfc5bf10b535f603f807b087a0c8236bc03100c6416c36b4d77835a35ba6bac1ad06a935ce03c807b09e606bc0c24d6f81da0602359c6b308a535b632a866a90cf219c34f88749ad7028c04c82b49ad31ac426c4ce999d2135a66bccd708a1334e31c8cd290cf219c6b48355036e21d2433c84306220cec4334d6990ce0cec4214d67839607f26b2cf6b01fd358e14290829abf01d413790189abb145c287477f86c61dfa1a6c0b9069a0ac26adc0c319e9356684384eb0c29355e03b84110d4d355613e8fbe87e313c41f8868a9aa702e46a8c18f015935361de8e909a97107c1d94d498b0215ec6184d478b8223e26a2c56f0aea15a46154d439d9e197a69fc6010d621f3269ec48f0b4a1afa384c5ab0e1134ee01880869a7308f4042904720a934de36380869a53030c0a74d27a0b60212685c40b19e91c6e01f871a8db70efc22686db00c5340605f80c31bd11b6e36d80de99ef034479f4cf580b64252676c055005933ae2e6855299cf09bc0df823904513356055809f03fa007403642a38bf60a8a668c191019e0452667c471057310741d942b3857202741594b3189f202440c443198c520c64793494b8bba15cc30048bf8fca1a4a33ac31711e918fe25a8f08863322fc32b86550c7e18a418a88cd01ea0b540e8831912960c9c195832912d624f44b68929057a10bc0ef891512e615b433a494b8986074418a8679065e0cc456d8b5314e212d478481df0aca27a45aa81ef0a5223e43c985a90ac123f64ab832f169923e6294853e86330c641958699062a03d447c889716e923e631f8657117e0c5431482d50d320c64195833111f2252c32a88fd16fa23d60db88f49297225c57248fd885e075c0ff81df03a20c5447a81b7022e27c45c781ef0ada19d41718e3291f31a6444b8a7891eb1a641aa43198d320c5418c835491cf157c46fc5a90f250c6631488cd062a22fc0db81a7036604b43e0856512ba18a407a88cd0cae0c6419f8940863318a418a82d5119a195c32a863f06320cfc4a14319885e0ca40e8833f124a077c4a483190ceb19e433a88d98a523d8a45fc6570c5222fc19588cd067e252a45fc65715d20cec45f48cd862a405a45fcb570d320c4c5c88897836e0d5243dc6990d15215e277868a903713bc3fc47ff89de11723c3c6570b1e187e34a86688c2b10f41eb44cf819605620bac87b0ffe33ac26787af19a205d2267c61f11fa233467684cf02eb1a342f588d910f61ffc039807102ea06643c388df19aa149a267c8d90c2a22fc31e84cf119a142a267c61f11fa01dc03a8787099e206c42b86951a51215e30f88fd10ae19ba40dc61f11fa164c2ca88e70b8223e239dc6291e4d185630f88fd095e185427a88971036239a30ac8d9119a142c39d861491b321ec3ff861f11fa139427188bf11be236425384371e72133a30ac8cd00e601d430a8ce6919b21ec68548ad8c461a2a44bc4cf0c3e23f468083950b2620de22e86310a99206e2de88f48f0f187c47e84b511bd1e1621b8f388e4710dc22e44cf8c3e23f467688df0c3e23f43918837099e0cc419687ff112e06c43b7c31306a91c8e4568d390f0a1c8c47385cf0d161dbc316845d117d1c8e69c881b1dd5133e4568d390f0a187c47e872311ce18ec2e2881b099e22fc67b837910ae335c46644cf88ba133c3c381d51661215e30f831511f9206e3c288ad0c5a333c22e8379117d1c8e30f88fd00ee01c403a88570cce163c47c881b0b86)) (q (ReplayFast.packedGroup 6 0x1a542ca866ea0a316fc5474d71a07e35c2825c41b0c11411e278851ca087179c2ae4fff8a52190c7ff4cef8aaa153c1cf8ceea07f41a4309503ba0fa184a0cbc4a3032d335e31e8cd6a06f0dcc0408406a06b1604424503389620f62816c48718ed40ae29785e10b5d40a67678662a04f0cec58b501f890e268280cc48718f5405629585bd0393072429f5013813e421a808c58d0aea2932807c48918f5402e1418234a007009c01482350156421a7f9c0a70152400a3a3c5c11fe506160a381848cc31d1c330487f8b7a21fa7fac52f0c863ebc7fa50098c421e6a803c41b0516400a76bced70fcd400e11a802b210d3b4e2b78fef0fd73b4c3f54ffb8322033c0ad4ff9890e27527fac7c70cbd3fce2bd8db69fdf19242ee86929fdb31ac2ee8c648edf069c3b74fe98bae178465a4fe78bae17846334fe5888218da7f0c4fd18f135366a68dd69fbf16f45f24fdb8d36148a3abc75702853f665ca8d47172116de29785e10b6d2e7e19b8b9e9fab0de47864c359ec630d27e8c39f03c2154a7e7c18b01593d2e1558f4a9f9b0e7c2034fcb89ba1f1c8104fc599f614fa7e1c5bb19893f063208ed09f77275c2d94d178c7616f42958d16998733342e08cc2800f09cc00340e1807e0382473c56711cd3ac63248eb08ebb0d743ae4d5580ba35523d2c41f0f4911b6322846c9d7300ec75c467d89e219f2424c5bd109135262b48d489f731a6c30946dd80621b726d7c4ef1b5d3e260e68f889eaf01547ab4f4988163d227dbc1931de13b1e01c8ec69a4713e46914fb58d3a357240ac5bb1029351e2b38d469f670a34101431d816e0c72776c6971dd93eb6039867100ee3eb27d8c67102be00a47b980a9210e025a161c69705853ea6076883290b3010c42c4fa588420a2c0564fa3883a11c43ef4fa1894a1472766cecd04a53e7e36482529f3b1ed43004f9b8ada074c2e288f89f1f15b40e985c5043623e43ca871281c311340704f8985da07fa7bdc1c303fd3de67b580628eaf1d5c0a245ed88360a2c2f646118382184247ec8fd064e0cac4b54f77864e0cac4b6446d890e10bc2364f7589de117a7b7c0b90a3d3da632c83b09ebf15f47af4f638bba175c6174f619ec215bc2c48a189ec3287c2b98c329ebf162c2c38a509eb7159c2be857b186535166168d451851349e0188d269e7b11e479e47b78f6e18027acc3c508513d5e12c854b1ea307140f24f4f886e0f5a0a4c40f029122fe32088be9e971a743074f4986ba0f8a693cd2700c1010602083bb0a760e027a3c6951e770c543344f318d360baa473c5291a8e17744734f178c4a18ac3188f35050b0a140fe4f0f809e024a77fc07301863df277dc4f903113be627a84629deb138421884509de3134c0ad4ec180723b02772c69d06ad383603880771c193b8625d83e29da71f248104ec989d6100a763c16f010d0c0e32c83028ed31a6c27887689d8305bc3a8474b80721d2a75fc54d1d7b18c42314eb984920222357c6af084d3ac62ee855c9d430b9c0f945e38382178a734c2771f710cd6103833485d7172c345424b85d6092a733c4e11b3522fe32e88bf0f89398629585bd0a7d36d6294853c9b5b09f42ad4dab89ea344a3a5c16f0e95367632086929a471744691474b810e1d2c06f4d7f8b8e15326bbc03700c60e0429086b687c317141f04d75885e3cc26aec2ab06b134e632b830d0489240e2e7868a91ef10bc228434b85360d2a468c2450c521a641aa812d1e4d22ce10582071cb522be2e781df10db33e416a486b89da06220dec1bd04fe07d2433c4230e231c443b1475d88160f8c1bf86f78ea61d72373cf05075d053e20f83ae810b027c04e85f2800f0c8c11e8007029e00140088866800f1bdc37a8f870d8e1b9c003808482ab131c0aa486784de34e2431c05b2031217e058817b0125184613b81f88c1b1834342861090b705f42674859815e01b242ac1fd004602b2426c6590c6d21261bc88478a5614f2421c4f30a4520ce1838f2e903b0b2407582da902b175429785ae8f9f0e241cc802c8f2f171419681d3052a095a3c9c4a90e6d028604182c10f26205442c881d10aa1e5c03c807d0142351a3cbc08305821e5c3c98815103a21542e088590f9e1a643ca87b5062220be1a982910c0120766c78082902b0cfc43347f7896e16623c9cd9910be363c6cc88ef11f601e403e88eb0fee1e4c05088f88fef23ec481852f0ca2209c0f785a90fe717842af4797810636643cb8d8f0b2d1fbe7318e6d0b5639d23cbc2c10146008c10180831b320c443f7885f104e1e5c47d47ef8582020c6cc83110fde207405280a3104217b42ea8ea28fdf0b040418d9906220294051807f00fa1fbc73d8e970bda23dc2d58ea28fdf0b0405180831b320c4405285ed0146008c10187970f9e3a8a3dbc6cd0f6d1f3e2ea885a8f2f07bc739431b91fe15cc41542c18aca020c6cc83110636209c47d85770af2243416088b286370c6c395c5890ade207218dc56506220c6c415881d0d3215c44088eed10290c6e2b283110b1615cc47f88af058312dc77942458d3219a2050c1d10ba209a2041c0830142222c18d88870622210c3238dad058218e44198dab0f8e137444388330146026403c807d10160ad414b8e19048a39da160c8751b3a1fdc27184e505811c963cb80668637020c6d888748583) (ReplayFast.packedGroup 6 0x45e629b81d90a9d45de0c58f3ea16f196485b5175810a183a8b9c26904d60a9c11a513183c644c28b8c225049d2eb65d6848709162eba30ac5010c2945be036813ca2db10ec76d516b871e10e4231516995060cdc54b516796960cfc5785165810a18328aac07f22a93cce0768f32a2c70cec19b8a58a2c3026405182b0a2bf03a40ab8186a227055c889515b8156456a513ca27091630842bb8a14a2bb0a5410f4f71814e3dc28adc09f0561456601e8086a2af0714119500d835a1a74806515586ca00b28a9c311224945465b2848b16e9453e51281ef18a94536080800d0d4d452e05f8100809f013c8a4c69d0b8e13e4345862f2175451e2d58228909b422404b443f909a3f9421f4f2581363c928a2c41d075d36de31c8db6a2870cec572484d858a21328a0c3ed07f9013e2e3804f09f21bac1fe51319db644cc8a05121a24244c28a0c0e905ad44fe19b8b6a96272c4c19f8b6ea27b0cec19b8adc95d70cdc5754dd197760cdc5b74d1586c644ca4f4c9e91a2922ce6e88dc91166395a89dcbcb066e2dea027c091009e02cc158838d01560eba7f2c6591fc9013e027860d071a053a89cc54f0c6614d429b82db226f03a4016404f8a96013c03c838d218644ce16382c900590b2e1659132a26b06540a1410fa26a04ec0878f3ea26b042c09d4ff58c723fd2896c43d222937468968dd0a2670b3401649e986760cfc4f4513196ba0cfc581421d80ba016410e880ca25f207416d82c7005944b610882051b9544ae6ec8e85041639ca67fc4f319fd44a619d833715c90bfe32c82fea24f02446dc512581da0b72570c33715c12ec65f68bc109162ec2891c1af0a3d311e2458b60987b30f427e8c46984b316463e84851849374673288b31ba1448619d833715dd447e579911d867e2d3244dc4f311351936320864ca237063c287510fa21e39941078dd08fa713e43e951199ec2287461885771871445e3438182a22b13b418f5113888a0f5a888c287056d443e10682171b951fae3f58d9ca21b0a0c15a510b8c82442631d8d4308963f2a77bc1af0a491f760cc852687d33bdc3ee83e91df93056884848b090e3052884cc0d0912310a5d6cbad09122ef2881c7852205441e21884e109b544166688182a20713cc1c88f3908ca10e48818685080e0ff40bf8efd0a3d440e27985270a3a05fc77e83fe8b6b08842da51018492349a87fc5fb0d5d16d61ee85b4a1fb0d8c1d845af8a5616ba87dc56b199543e6218842f179943de2eb8d3f0cc534662598d18a1eb06bc29350f388621384279814709961f9c27d83dd0a3e05ec1ff50338266149a3c0c6572065136e3c084daa1a3434412b464d8c9619345944d039a06094a878c4f3035e43c23cdc3790afa1e6a878c6970962149a792c09f0a2131de8788f2518ed43c624490cd183d43be29785b0a1db0cec5ed50eb8c8e1aca874c38b08c5438601581e4a0b315ec814c7eb212908ee2eb823a8d6714ac2de86b2a02b40a429f4da18b7a4382359c58320b116b62e48406847715ec11d42418d66198a11dc5c50c7608ec26e84db202a1ed42d686010472435211dc23b0f6a1e543d48da104824352767c1d31d9e198a873c5690b062912872c5bd1579438e2e285bd1551438632e8ecf9d9e368224fc7950eda368424f8452a1bf0cb452f50dd8b7a15fc14d87b71b413bee07b808d1df5436e3668d46a073051c0c1449f81ae40e21ecc655093e0f6286cc051033d3f161b98404959b0a6c5664247893e19b211dc52b0c0208ec1238fc521a92b362bf860095972b2c2dd85bf0b7a2b3286bd06b19be3d2286ac52b0b61434e12a90d18d1e1e72766c2991d993e3e0f78f8ea19f14bc32885d50abf07bc2af50cd87224232865c4190a11432654581d31405431e3cf83b4a01318ec80a4545a0121512862c09f0a1d430e07682da887f10fc76d50c185320a5c4ff50bf85362a12856c5c30ade177485650bd85320a5c50150bb8622405a85cc2970c0142de21f8636a16b175c84050b387ba0dcc1fe47818f02132a858c0f703c60b6a857c4b7062f0c5c7795055861e19b27c2c2990c01349614c829714091c7626e8f84837f171c6924017837e005c38e9054898313043a783809ff319147fc4c0b8b8e1552181c1110605289e51385750aee2842513cc0b0b1a289a7e6c4f90b9a02347e650ad852e4202855c297049d42a62708c98a14f2c642458b0aa14b13845ec50a3a14e429485150a7987a316c2448c06a14b121c2458c10a147309c2428c7ea14314bc2ea85b093ab18e44ea509f850602cc15a48bf8bae22fa3d0c07b0f41342e03b8d0a835706ac0c480af027942765808aff102a2bf284dc0ab013e0ad284bc0df1ece067284ac5d71b39424e8498ca50b7e2afa849c5bb0b862af256acad50b7e16ec56c50918b7e16ec536508d89ee03bc2568464a11716ec2df8ac6a10334fc810507f883e0eb283ec4fd0d2513360a384cc95ab33342e18ad695972b542e185c115952b5666085c515a941ee0258092a0f32cd419d8be2a0ef012c838c0b3012541b627e8c7ea0d33b3c32e50518b7a4142833c41b0c193d2e2e58f4aa0cb311c27189929a8716f46a188469b7f171426e479b8f36211a424c37910921e6e6df879a935313944d4505d89c232524d4c4e11351416e2f086490d2541660e98ed0a0af))) (q (q (ReplayFast.packedGroup 6 0x341e3488dfc96ef048c6fa4afd879a053a574ce051b6527b619b89ec95cf0cdc5bb48fb8cfa2bec46dc33f16a919f619d833715cd11d657e833b0cf911be23a846f0c6d11ee8b18a5b067e29c223cc47908f63cd2458d12915f222a619f8b52914313e41fe47118e2246fa44cc41f047e00ac1da487d881e2082434d1bf0b5620e63b08cdf07c9209e13f820f209d20861e284291ac2018a408c8111cbe39cc1038dd89023204410782091b91204672b82151b9506a60d4851e9017443c8954801865e0c9c4aa47f182e61e5a395c33713d519f619b8ae88637012403642c1902221f41608811066e2262160c8110e56366441c872b1b32020c7d4830b0cfa01f403d82c110421fc46c6880a8583204418d858d0582200443e42c18582126c4584801844a1cac6cc80831f520c2c33e807d00f639140a5880090230c6c2bb82c10aea126c4084813866e21a2160c8270636204c2c182c1101d21e627981af1a31209e409831b0b064862409c879241a0b0600c802305811cae18d872b104e15dc47d467d8cfa35044098daa910f074440cc3071a0d0b061608819241d19f633e88131b563b244508337110d204e454831a8cfb206433e8813243919f618d88db09d635f40db869f165e19f2764c07f00f2173476448a9a44222a2409d22110260c6a464c8b9090e2322910c4eb1b6235f2454d22111ae204e24d88a90b1a204a910c31b0b06204a400c31b0fe215dc400521f885e121c2294ed98b9a3b6290ec0190046483c16048578d36215a76cc4f5073610126d5c31b11b7236c2c488129b0f13bc2528d1c91df12947ba48a1863622542bd88a0910f0c6c43c857b110d206618d8d991b1e361c40c858911dd361e6c3831a91ff125c07a8daa893701fc03c839307fd0c6e24d831b11c9126e05280250042006401185650dce0ed4123c315048d0c6e05280250aca0c6c24d83b4914b19c4273868a9117229419b888a9057174476c431b814a23fc2b2882b063615b434d88f30b8e40ea90dc5bb1211486619b880aa42f10cc26552158b9a41d230fc6570c3d0c6e18d890ca42737b429d8df68643139c19052118d0e100a907c1e52341483619b8894a417059c0ce520988b20e8a003c167000d481e05280a30be533be2e68ceea40b175c8af52038c520b52900c6eb080547fe2e6854c9a67172c6994ebd89ea0e6c75e8d04a3fb16043229068a3f725742728b74a39f00a422187e1239e0c7a834d069108d47e62c08e4096e7175c2bd86410cee197487b91e70f99255e5b984e309c2255a5b9c95b09ca2dca8fbc97109c62f628fac391080d076629b81d91a0947ce4dc84e3192947c62dd89d4a3df1a2430444998932140428e51ed8b82334a8f5cd99010547a67e98ec68ca3425c304460b90b204f22afc6510abd080610082310c151e1e1848786a3cf0a4483251e583a63982268c47105d10dc61b884d1210d45c61949170a3c30b1c16a51838b9e153a22ec4f5073611727f2cfe50059425e21091828def02fc84b438186ba0f9437b8380909b21341b280969c8340d424590689c0b47847208e04a3c717342aa40cd819603341eb51e182de3812723c07500e6391a57ecb57067e2bf28efc4f508c9381e31e84e509b9381670381651c0939060b58e40a3bb29348ee8a5114ae159c52a4a4da3be4784527856f149947862b4857b14a5477e2bb85830b1232f28eed1dd198a15cc65f51dd8ada15fc66551d3806a474a8edc21700d1476601a8062a3af030c08051d58cb6167a7f1cfe300c1474e1088060a3a300c40314a9b8b86170454d51cf832605628e6c6ad0dbd3d5613a8f5505453fde7fb80fea397168436551c98d2e149a8e3c41706d60ed20cfc19f238b0b14182805105ad470e7a485ae84030a3410051c181ea0b728dfc40b0849126e34b849a848f195412351bba26646ec01651bd89de1a6c7d051bb81ca0b5a30fc3090c3d09062178487048146e6162919aa36f03d4256846081f303e479751b581f21cda8d9c5dd11f21e54417c7b5105d46c65c791af867e2cda8d6c2c505f546ae0f382fa8fdb179c3f651a9835a0d428d3c3051e5d469627191a3865613728d0c3050f21467e2eb86410a5e4084821d0430f99419629585df0bd2419429f43578bae0d5c14890809dcb0aac7724f1f8ce23c7a8cec05522a9466e18386f8a2f3121c8bc8ce482d301640b4517b806603040b2815122f6018a7c4cf89076a431c01582f303fd4666234914aa32f033c7db46db80661b6a8cac44d06fd3d3e2748f4e8ac707bc2b151938d76018a0cdc19b23233f8c031518f872a06fa8c6c2bb0991419683281d1044209928bcc7c70eda23da8afc589052e170c840476f8d321dba473c64911cd0a8e13a82a28937195424d50d589da457a3e9c0910fa516be2de85aea0cb16f486a49a9935241927e8c5d11fa1211e2de88469a0b1734682461589ce1852889c4ed22253b162e791788e4713a439146ab8cae3b12200c05b0d550ffe200868907fd462e1de9189806e018a6adc0731ab536fe31d8dbea30f18ec26e449b8936199a8c2c11505920b5a8c1c2871aa540ee81d8608a303029c05485ee880b01e403f84049fcb0b2c7f2517f8a6a0e3c2a64bb7976a17845db517d8c66189417e517b9f161ada22ac43108a9429e8538b3e809f013c2e386eb1b71) (ReplayFast.packedGroup 6 0xd9c6f3437184161bca166c36315f905560148371076a05542008dc3075e0edc2338de719b202f408085f31a163c1c2078df90d763804166918b00d237bc6fb820f15fa37fa200c02906e20ed437a8dfd08e237ec1d7846702aa379c66c80bd1b920f541e78deb1bfe10040808e010dda3de42d1887d1be51bd60148371075e0edc1da844108ce05546f3805b19b202f427d840d0be6370c6e483d507a637fc240851f19ea4534371865502ea15bc47145f380520dc41d783b7076a119c0aa8de719b202f40808cf51e0e000c8c9437182aa379c66c80bd0812105c6fc807719ea05546f3805b081210746fe8cd9082e37e403b86a70d6a00a42338469076237ec1e583d31bee462c6e142b7a316476c15b42cd82aa009c207840d1c0237f47d982cd104e0dc406a4235883a107c911415599b202f401480cf1bd201cc11a87891c020a2c1468df11bde0c8c02e8ee31bfa20846fc815508223dfa11ac0cf1bd202f40138d5511321bd42f98421083608d46fe4f17802208341078df3241e370a2f9c5f31aa908d66fc8155064608d2410c82124493b8e23e92249133033c6f488991bde01740398cd91e9a35662068dfd081637e423e91c6846b08d46f84d559c021e260858d0700521e2244ccf3511313366392826d19b1226601382029043106c6ac446f8dd6370c1e2840d08de37cc4108dff079a37dc433d18b0d7e168c14e4821904247640348ded041e358c6f74821882e103435f85a3085217d42fb8d5488df105c6e183c5081a11bc6fb877f1bfe476c6b0912888df370c02c840d006e462c41086b90bea17ec8b18e010bda37c20e7c059081a48e20e6c20519fa07340e7846f1bf638040e58df104f601d4207802b003a219c1d7877f07aa37dc6e18059247120e62078df9209e16ac1ae883890cf38046f8827b00ea027c1d4821500da370a10ac40f00b20f147b18ee2840b00ac1da91c7244a0ec4204841d1bf2380403b82051bde072c6f885ab042a0f541e68dc31bee0d7441c829c842b072c6f8827b038637b40e78dfd1bfe219c6e18215006a48c2433cdff1b920f3c1e9851f0aa2484c656420580ee10746fe83b70812017413f88671bfe17dc1024867876e0f541e68dc31bee0d7401b829d10ce1d841038cdf1bda0f940e285ab1be10d9e02d922906ce1ad435c8f97020a03fc233800d24562264700436799fa462c6fb836700c60edc1e28dfb1e2e11bc1d85229806a48a2915c40f05023efa6d5c05d1be201d47c9487d9bee36ac1ea922b1b86380401b85fb10f936ae1db8dab1bfd48ae20f83d50efe370c6fb9147a316423e35d85412439413e6fc8ff78816108a7bcc41f00220a1c907801905820c746ff4d0184f6451a3ddd1450e530dac9194401881e10021e4c01104da09d41e4440180b617dc1e1914d08510f269078df2841308241068ded051e37ca008c3c91b8600441db809b1bea04e46fd831b077237da1e4c01101520ef41e382b79bee02563bf8dfe8023423c6f78011081a37f40ca8de705ce063c6f581931a021eec7fb86ed056e168c2fa842a80230f247bc8dc3012a48ac6f5908f1bde017413e8f4d0a8200446f381951bfa08142fa81a1056f026c053834506920adc6f94011a11e37bc02e809504fa3efc7f582e703f200442004095a11e37bc054807700e602546fc8de906d606440c98de71bfa1ca42338469075a0f4c6fd4f79a11e37bc8278073000600346f481911bce3de43dd504f8792423c6f7923b1bfe083c13e904ea477423c6f7827d01521dfc6fb908f1bde017491ccfbf0d72462a91bc4771bcd48ae8478def031a062c9158de68793423c6f780a9014e0f246e1923907aa37fc2ab9236a47302a41d786eb24670d8c1ff43c9815248cc1e483af06c648e46fb5233a11e1c9613e8dee8793423c6f780a90e4a37ec91c8df70efe37fc10783c9000648ca91cd08f1bde017401b918b24661ad40f78f970d4e01cc0068de901fe06446f34725a11e37bc05480a707a237fc39292378be63802915cde91a0209f4173922aa46b168c2114d559dba38021e4d08f1bde083c1e480690d723552919d08f1bde01747ca80731bd206442ad4725841e09fc3925231878e10340b4508fa11e0c1c6fa522f8bea3b72916c4ef08c548ae0398400a453358c6f652279d6e01d46f85225883e0ed2911cd071c012ece5d9833716cd4886205835d07c90f061db83c1075e0d8c6fb521d86920682394c05b05ce1ca47df8fdd1fd600440fc4729801a003c39447bd8bf63b8a102c40d1dc501260238ded040a37cc5bb8df5016e04e41048dff00ba01246fb801f029e380413f8de71bf61ef41dc840f1bf20ba42338423229b1d8c3af8fa722991ef6205807707aa1ef40368df7003e053c70092191bde017413f8df5027237ec1dc8f82a4330f5466a83aea41f02dc056520d84e61a9a8b1c07504f23efa08fc11f1be944ae0938df499db0d9c6764d6796ee379a2f8c09d013e17c24e8c26d04de09c46f88d671bdd098e0e781cb1be2074404f80b71be6098c11c912b07aa0f3c6ff85512426084c4e8512b80560eba894c5ff08513cd61788df49d9310641b84e5f86ba37dc702c3cf0635178e03a85e29b9304d46fa482789a63c2a392c557104e000c00787249b6701dc205904e9b5717fc215455b8ab6379a6c6c2111bd9)) (q (ReplayFast.packedGroup 6 0x152c38140bb802201246e1872108ee37ea008d12b002202e605d8df2802301240aa8011022a015c04f8cfd0172051417a82ef218d02ee02480570522047c05d4057839e015c0e68def04e201246e1820b002208546f8807d03ea37dc01b83bd00ce05a435a86bd00ee003c7c686ad1bf207cc20b80ad0516380419d82a283eb08546f8807d039e015c0e68def04e201246e1805900220d8c0fa8fbf00ee37e420b80ad0516380403b8df9082e07346f7877f02ea155c6ff41f583ea08d41d74215839e015c0e68def04e201246e1820b00b201d40e08d5f1f7e3e1c35c80671bee0d8c0fa86eb029e37e470085ab1eaa0cdc11641f58092370c02b81cd1bde0edc1b84067806e0ef403341cf80ae07346f782710092370c1058d590ab507360e781cd051237c41468e01015601246e181f50efe37dc37582a51bf107d60e781cd051a380402b85fb052201246e18dff0c1a085c1e38a1c839f07341468e0100ae17ec20782891be201d413680a30092370c1db81f51bda070c10a81cf1bfe08140248dc300b2055491886a7005e1d7c14f42158092370c02b81cd04da0a246f88075042e37fc0e7c0491b86073c102c2b71bf907d603a8059006a084403386b50d7a1c643568ce703ea176435341cd80ae0a4400881cd1bfe0b0420080ac83eb09bc0fa41cd839a004420f885480af015c6f94139806e0ef43884057827237fc02b82631c0208246f782050dd637e4209807704fe01246e18059042a0a0c15882591bda081c01a8f94842b04e46ff805704c638041048def040a1bac6fc841300ee09fc0248dc31be207041528df706c61dfc1d8915b046e340410a8f871bf6218c91b42a58b56104c01b83bd06ba0e0443485390e6908161db82091bde04e46ff805704c6380413f83cd1bee0b3c10242638c064442102c0111a6a01246e18037041208146f74057841237bc09c8dff0092370c00880570c060aa4700827f04c60f346fb8037059e34d415242cf883a105c6fe8df900ee073a131c01104c60b3a02bc2091bde04e46ff80491b86015c3ba82b51c0202ac13682831be21dfc6fb8037054a0ebc375835b1bf2104c0248dc3077a3d8c43442a58092370c1db8205881e36ac0314057841237bc09c8dff0092370c02c8011054a0d9c1e68df7006e015c6f8807504ee07040e78dfd083a02b403d802500fe37a41da8df908fa102c1ae8eff1bcd073e1e68df70092073c6e14057827237fc1e6804902aa004412c8d3500ae0e941d482051e090d9e1528011046a0b3e0568025075d04e60248dc30272084a104c04906ce370a09cc139058200442ab81031c0104e616080491b86004409c8209041e37bc7b68e0104c7107468342098092370c104821386ce37ba104c1391c0200441048d351be239a47c686b50092370c1e0804900d2370a104c27f0092370c20b8df9078e36ca09cc2c10022040e1438732809301246ff81031c023de46f985ff041237b41098dc91bd604e41314209820638047bc8df30412027420f90831bde0174138826316ee379c03586eb076637e4233840b2299098e0248dff020638047bc8df3041217fc20f826300d60eba14fc02d04c70d8c1b58df71bf20eec8df42098206380420f80491bfe0b040088209015908362ff86de841337246f581031c020a2c6f880751ef237cc0248dff051a37bc106805d04da17fc36f87310e5a3fac35383ef081610341738df91bfa379c1b58ee2820701246ff82c102aa040c2ab8def20c637c420785f7041237b402381c3210600b404e835b06d606f46fc83b710d108260248dff0206155c6f78209013a098c0fe4209809237fc08185f7081e155c6f790631be209ec1608011037a0edc1e78df7085220e43b384170d5a3db46f9821303eb08e414f41bd80da335425f41038ba6040c0248dff0bee06f46e4841d03ea32d428f83d3041233546f741f58206012420b85c90ba6484430441bd9b9210740248a53148a3f6c34d91ee820701246ff82c102aa33f408181bd1be608341098def1bda37d402381c3005a0db41b782cf0c6e07fc32c8f88837b01246ff82c10792004405b8d351eda37c46f7807503822ddc02e8de705ce07e47f5922a820701246ff82c10022040c6f781bd1be602dc7b641bd9b9237ac1a4840f009237fc2fc82910ba6183441288231ea9040e68380491bfe0b041e48dc91bd6040c6f985f90dbe01740248dff05820554398872d1fd61f8c0fa81bd1bf206ec6f6836b008e00b2081c0491bfe0b041e48011016e34d46f8810305ce359a081ce690e16337c05b81031cd21c2c7e381c1066e08b42f285e28207055400881031bd23cfc25d84d31bf2104c72f83e6827347343b34049809238041ea8729029d01261ea804900ee1bac6fc4049881e2ddc6f3805b009237cc4e890fe809337d43df8df7016e37241ea806d0272007c6fd83b90f76486428f8a15009237ba23cc41b050e483a200cdf30bfe107c20b8e011bf207f40e181cb1bda37c41098708839b07340fe42b786ce10046fd83c5083a33f46f985f3076a119c23e84791bce0adc35a8f9703fe0b7c08245f3880237ec1e2802b06b60dac6fc840b20c608fc6f88e010bf621a2200cfa3080211c46678df7238e0f4401b8df91bfe0d9c6f982170bfe1c42200c3b7199d0d9e11882f19bea0b7c17882f305da) (q (ReplayFast.packedGroup 6 0x3d0401490889b87100c78783fc9b6712b40f54dad895a1e126d5c63b0b82468a6cdc1931ee535966b287c69b1b02d408649878c8615dc32f4917930e15dc48b41e183c215326c4c5bd1041078667081e10aa9045602a81148987130c19b833f1279359e2098fdc886b10d43ff4d658eda399a6afc739064935766ac833723f5351621e8d449ab32f0427289709aab314c2de8c569aa32f142f08bc69a933f7c5f44d459e020c7a69fc50116ed09f613e82791cc526162bd858716ce0cac4c240d181a2057a69ac0e701e600b2390c6490e41348e2b3870a9a3b0fb48e74d138b7e45c2187c4a522050aa618782a89a0f174478f4d0184b6427a67ec25d1e5111e603f847899f313d487447998b921e6266dc4e919b5062e0bc818a99d306447ae4ce78b7a442a66cc63d1ff133562e591728f3716f43cd4b2f89d645022c0c4f1165d097e2c09010840f134c10341c780a2071a030c25f00c102ee27880bb0a4d332e2698efc85170a2c1174cc589e232f62e68c3987260ff25bbc69b208d17ce34c85f283e703d40f94afd895a34722b1c5790ac52bd62c286530a5228560f78560898314a429984c093a3163c69c48998b8e1644309487d8e2a0f6a0cbc695032d158e329856290d318f4674486389523c8a26dc4e30296136a42acd3f0cbd20e62798f14904b10c46cd84cb01ae40e2411c2e902b9208631c8fca8abf14a42af47f38662170c26b47e3865e135a3ddc69b09e2148a3c4c5290ad61572101c69d04051d9e2e190aa8e6b16ec87b47339cfa387411e8e868e631cb466585e119991cb62eb85dd19911ca62de85c515251c9618391bb01e23cba390c52f0fe50b3e14b82ce8e3318ec31e8c088e230e4c0df470b8a523fbc3f68eb08ca31944309470980a648221b2c7b306ca3c02381c573219d1bd62c786f38b8e153a36fc3090f21180e19b8a728be70c4c2f2c2d50c5219aa21fc2c5087d178e07681448bb30af47d7455b83a21e422abd0d90f21140e19b8a74897f00f41bf91cb010d125e2f090ee88df0c3c22dc4a31ad910060ca850e87df0e4c8f143e787ce24a4193892687cf0cb4194895287930cc41978a8c87830cc41958a82842f106410b43a5804e00ac67783a2871f101c275908707fd0e068c8819c86e306747b3871a86cf030436d41ed844a07b219ac5030a3d0c0e34d8311036e357217acce103be0732179c0cb02b5062e065818b02b50bc63cf83b085df077c0f8c68903e233e416d42ed95c22bd2008c0111ebe0bb42c0857519790bb67af8cc50a723d7c87d42d9804e006c0f242cf8afe170c2ee87b71f350ade868853e856b0cac4ea42a9896e195c33642a58d3a172c1558612854744cc16d429f9b121542146c687080d0a268e291a085070b1418380f105b1098e1838790846b0b14181422d9cf60c8c725421786ca421a10ac1b50a49084e197832712b508462728980841301fc20c8d5080af015c70d8e090472385a103c19321950816313863505f9080e155835283eb10d422e41f3892e344a0f8c38f0742116c89740e9859203a469541ed8b7642820f5c39123bd073e1ca84610c6206fa0e6c5cf0aa5072e35480de838b0dcc6914169a22e0d620aac32d1b7d03ee0ee80fb05b5049e4de84e518b5047e8548c5a81ff1a1c05dc68507f902e631e9106812b17448934067856a338c1584061816640f427c904119c60ad202bc0571cf2090c72e4057849208f472c40498d0e062201ac3ff0ba23c2c2758406802335146a48f5b1871003e0078725001e09cc01a400f802201246e1800f00ae019c2ad8dee80af015c6f980491b86082c6f780571be601246e180611b19015e00780111bce015c04f809d013201246e1840f1c02019c6f78dad1e2e41cc6ff40678092370c206820480c3070c02b802f813a07f2007c0111bce015c04f80491b8601640078df300c237bc1738dad041e0cd46ff802f1bd901860078035841237ca007c0670092370c0078211041602e46f681c31bdd003e0248dc30022379c0078dad1bdd003e03380491b86003c01a8ded0386015c04e8202801f01246e180591f2a019c0088de700ae027403a8003001e37c404a8ded038a02e403086b51f1a3a847a28dee8173015c04e80491b86082c1018dee80c301240308dc2812b019c0088de70092370c10880951bde0b9c4034095a44e019e05c8def00ce02546fb815500ea37c40e580771bf246746f6800d05be00446f380491b8602ec6f980ff1ed6474a04ac067001a000c16f80111bce01246e183bd1aca018a033c057013a01246e180590d4e1ad405d80951be637dc0338211210637b204ac0491b86015c04f809902aa33f405d8df31bea0bb4179811f1bda00d41088169078e025208fc1c319d902ee02482f11b8502e616f80111bce015c04f80491b8601646d68335041e082c6f68dff1be600be01786a70d6a462c3bf8df6805f00446f380491b8601d40068df101fe3d5c7838df70d76462a008c011022202e40248dc30426015c05c801108fa37f420684770092370c7b7802f00b202ec5228b3902ea07ac35340bb80ae02e400884771bf611f47b78dfd005e01246e1805908de37e46ab81ed03e2277a017c0b90092370c10987770d6a004423380491b8602ec10782071bfe37b46fa81271bf60f14031918b091a00bc6fb8447022b) (ReplayFast.packedGroup 6 0x2a841938bbb0e6f06b477f423b8022034411d83270e6e262c19f83111e89262e2418bad0e322ec24c2c31119e51cde39b8c048e8f0cfc58247378cc61f1c3ca8329067e29747828b0e84772d9c5af823b0906121c8a88b610e3306bc280851e84772db433d86630f8e1e545b5823b1e0a29ca0b4c1b10d3e0d5c5b540d196260044068816904221cdc19f8f3702d2034468787188e6f2d9c5b685c110411c6610887190c8e0cfc5b391ed16d903460b480d102db15ec4c2832b131503460b48f3701a23d541958e1f130503460b48187067e05a40c386470cba1f1c3b68f3716be25545b18e6701ae05b418882d701a2167c725418795ba0cac49f416980222c4c5848f37030e0c440b4471996222c3454f8c2a830f1c643a386470cba061c19f8b5f16da1cdc5b141878f8e1e0c3b68c09183613842188e671dea36dc06b8373030e2a6a3a3c71916222c3454f874682d3120c0d680ed224a051409f828f19d205a27a2ccf3214d2c265898f3720421f1c7a28b091a1e0cfc7aace1f22a1343e70f90a696132c2419f87830eda19ec33c8b5f16da2d8c68784311cce0dcc06b818714e608ec5b5418789f2061a584c7830eda19ec33c8b0515ba2c2468783290862399c27c837314ba035c0c34f4596ce301619f8b0c84230844602897c985717046db4a9f960a13845844a9b953e2a6c615497f92fe25f2602c4e509c6301279bd13d22cd3cd627981af0fae060c42c8ce90279365e31d8d969e53074c7ff4f23860e3c5a790c5771851221e07a8886903303d440c4f1781ea3cba76fc93f09c62c224b4c4631cfe10ec21c81dd1dbd2006400896916953c568e082d703ba075c31a8cf923753ba604e8ee8837312a40dc457b8af62dba4bfc98d090e25fa787c6451be93c160e28846953f17142e08a9e92d30c9c19589689e0313944c14767844a1d9a77fc0ed16613bf62e8887a899b45445b7418781221f4c0c383dd0999397e6e18093003e3bf254ec5c50b7a2a72108c4e104210a161428e608af72d9c2bd8b6c99ab1744048826894331ac42e091e70c011b4e11286d28e6f13843a34285850a1e7223fc1d10dbd0fae2c1856914310ed607a873687170e2c79b42ad88fe0ed2153c0f7226d02560488e5f054e0ab427c8b31030e183404a83eb19aa009c8bb4ee38ace46ca44bc69f112d3b0e2e08e069d7f17340d24eaf8d0e0d62755c6911ce139fe73f82da9b7b1a746de4ea98b92338a752c32b1c0d34b62b68db489d313a46964ea18d0e183a73cc56f1cf139fe31a84629cf3190c2dd85d510a939a63238df49cbf02442e8826a9a431394690482589c2209271cc4e522f114c62778fa0893f16f424f44c18a621302690c48711ed32fe07a8792985b0ca41958938906f38e472f8f21059218d441b80f51a420c4427a846300aa00b48b587a68af339a42bc8cbf0b0a30ca2bcc5790ada30b2734ca1f14a215ac52a4e399cbe3c841648635106e03d469081dd1c71397e07a83111e5e0282397cf210c6a03d43974e5d94b20cc449d4e3999f200b241bc2c71e41199e2e6839b09ea3afa255c593072a12ac33386850d0e20da27bc4f708c912b63128627095633c20e7c4ad039d2abe5578487154937ee4238cfb99f616ba6fcc04500d906a624e81a89bef17dc2ff8e8c9a273fc4278815c94af16ac740460d80f63f3a2fcc28300d90c8625c82d1a1463a6a142c68f1a2508fe19f892482b3429c19d8bb0805f027c1d74007808e001c036809d2105001e0178dfb025e04a42fc80fd00b60edc0e18a571ef607f411f80a7015609b410280e501da0b448cd81590c1a471c190850f000e3fc40ef91dd050a355e6fb8fe90bba32ca142ceab1aae3aba003cdfb025e3dec2fc80fd038607f410280e5014e03b40ac82d12336471c0558129064208fc831860d050a37e400385f71bed37e62fc8dfb025238e40978a5703860a1411f81fd1ef603f407a80ed05a2466c07280a702b218348e3820501560c846fc40079d0e395470e8e7d000e39324d3c9b309fa269a71fcf250a3d38e60988dfa9c6f0a5414d8ad89c6b18ec31e8c629c63102c21190490111384e03a807100ee384a717c5cb1f7138b62528e1b89de1192700cebb08c52d5e85b8fe48bf3397401781c31cbe0a147bd906303fa08fc15480a71bf604a40978fa9099e38fc1a885f91c6a38b4700832316ae17745ad45f986a2386c2fc8e369c37386c7174e019c620d2471c45f98bf22fe47008c009cbf00bc306c1c3047e358c3064e5d9ef604644194e5988662efa70dc3491c6d385e18382c505f91116338863708871114221802c9c1317447774e018aee28326ffc487146137f6188835086431494190851094af0aa47bd49d394ae274c14c8a0e9bf720cc7bd4df99d0a3a8c74d85fb045116c6293818f0a3908e632f87c70f52215411c85b084533b0c65d41c1838209dc1144df79fd232da6fac639205d06f622280d4805f0f5490c802b005e06f26f9c07d1f4937c623491d69aaf102c6ab8f809bdf3aa473f85ab1d4910f621e84808f7b103c3de478f814e026c0c6878f1ee11d0606e86a90e8121ae43581809bdb03442758d1d226537ae1c28b2e90d721ac6744de98d121a1487a4de78d3613c430984030166370a0f0c5cf0b22078476287ce856f0cb42e2829503a60ada6e4c1930832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27925cccc5909ca26ea588cc61090e3212561c57716852a3e1ca8c0a854b0c441014123824603ac16082a513eb07840ef828301ca0b6a152c123054a27d2539cd7f14e522868168c5287b73f8464942838c660b1c16481bd8f9e06fa091ca8f0506171c07582c10aca13e41c987111f9a30e431586330c4a3384071c0e3202e22841ed8123037a3c2a450c4a111412a3e141900d13e90a0e2b28b11050525865cc8a8f12e524ce4b08933065629f24b0c33106522582548ca9112660cb44ba4a91865e0cc454843eb958616fc6564283850603ac2b283eb071f0e3c1f7861d809a343a141c0eb058215941f585c7062218740f181db1eae0a0a7aac4cf05ad0fae87383ea9deb40f41ff4ec386522d4a07bc2d505ba03dc89942a7854e44cc16b4c1198220cb41938a5898232b6c1948a5a94cf24f42728af2944f3b0c58c4a1b9436299c2de8a6a943716fc2e28b4094331ca48288bf093ab1a741a949cba1c62a9c2df8c5e922f28646294523894a1e120e3cef5144903ae2918f55038e159458881c71822097c0758c210c8615dc28089cb122e286c513833113a930460e38f551821071e160856504be077c7629183181618cc29a8d2b00a6039401640eb89ea17242b2839b0cce302c07581c6982330442b28b109eaf00a48dd4a1b943615dc6174f55809e097a7a2cbf70b7e2a420f9c4ef03e52a3e1988a8e819f13cc0ed8edb054e06bc0c4818310b2033c09e4f219e420c9c1968a809e432a541948b5a95db29b41948aec9e0313ec8914ef589ca2472772c31123753b0e27289469bff0cfc4fb490f86560ca44874d9d8912122c61f4d7f864e0cb453d42a58aca0a92157c69d06a60d540d382ae9ae304b40998354998f173c0ef855498272a942708ab897f30e348ff454d98261532318c6310b1215dc5fc438f8b8e1c441c98535071d30c61cd91fe9143471c86388a107fe027c04949d58b7e275260cc5cf0ff1304e2dd85c3159d294e0ed81e31d7646da318c6311419293629a8c128c6315bc504458d8b1a16242c3c577196904260848523149a0e4c0848523149a15942c383ee8b1b29242b78a448b0f159452691ff0a6a36722a6ccc70b7e2b42291c5230cb63d8450e85771861148e2c685870aea294a231cdff14490d3e1a78522838f15948bf82c10a9a18c43158625038d04260848a4d0aca1a6c2e384631ae2025c3b44109949a042460c42838582159476141098b8e0b042b283070506078c0ed81091afe0e248dd4283860e15942a7828302113b0e3e78ce10a99388e1ca908c9bcf04cc09783da82130b048be810919c136761608c2a9adf2f3c2438bc09a8b407c4c9438f87fe0e3c8ad90669a1f024c81e916499cb20dc25c4c1b871e412c1ff4c19860e0b045268c1b071a0e7c16591b90cb6171c60c84b91a1e33940848eda99cb171c16082cb1a1e33940728eda9a1f0b042b2854f19de189408482fc99cb05046c6813e9857076c3924c1b949a15942e3854d0c4a18cc1608c1b19c204248424c1b949a15940f191e298330b042b2917f0736199c2a68c138a6e34d2608c58d0aea29125f7c30702812e66196832f12612c4634d84630b9235c46f34a73951e0ca45aa4a4d949a27d64fa8a730aee2fbc19b8b9893eb15a42c189f5066e28221f3c3e716220cac1988a70981300ac00f81e487d70fac5214a4d949a0c2e185869d0406301e18291a1234e30161aa819f142f045c17c43eb8aee32aa12fc25f07d6097c7908a169777026c8624959865e25625d1cc3d1b392dbe1968a788aaf155c16b4b6b82360bf25b3c4f508723aec69a839d08c92d8e18d813c9627304c2438c0896230cbc1f34b0f89c22e0a586c69b058215942e48b0b96ee194440044638d36172430441c7838e118a584c3291745057e065815e95e303d46d949f9866e27e207cc30501f12b7606b883295431a7c0db8580953f139c2934a9b89ca13844d541bd82ae06f2539ca0714bb0cdc4f94a1989ca26d2374c2c510660c1c37482d4927f2bc449f8b05099b0cbc70344359626034679b883701a10c0e249843481a328640688f3706060cfc26649eb8ce2139c3fc44cd890627ac266430394320cfc18145019e02301a181c0d10eb23cdc50c850119ca1f1c5b38b5f09ca2554539830316c925561988dbe8a030cfc4aa443d8a0210f250cc0d11e6e1d645868837161624fc58284e50c822b7450c82b50b7a2c3a50cc48313d706dc400c69b09e2149a3acc759067e034479b87590c8e2d9c0d6880093b316f483247598eb22c2a4c6c3291b7d1d6679b80d10eb2191c19f81b116ce20067728a7313d61acc5b547599e6e06c40688b0d0c823b9452e89d90d662c3a3a3cc1909fa30422bdc0911add061e338875882db19c43b440d181a220dc79b41698d3e388a068cb13002205a40b680d1030e15ec3a380d102d205b40c3857b090e0cfc8538b0709ce08ea2bdcb5f22a2121c2738b61047714043d9836b1a89061e0c38c050e8e198c3e3833f16223b0c49f418796ce2d7c5b689550b8213946db4169802205a479b8c05030e0cfc58841878b820cfc58581b10d3e0d5c587416996ce2db42bd85c116ca05a479b416d847605b45b7832b131905b611d816d0476061c19f880116ce2db44aa8f550662198c53987cd0ba22dac4c5c5d7143108ee11d8b6f0652) (ReplayFast.packedGroup 6 0x48e1f380fb85de363c0ef80fb1a5645ac1d0913281d303ac32380b91d6a048c32e87c70f2a03a45d78bd1206a2ef2074c08b024635640758647017203a46a484c881d3191c75a8be51ab203a2091c6470172022c07580f503c23ad409181ce83c347dc27483731a862f920e7c0eb099216f447d412381ea048c33c852b1a8640541b981d109ea39fa05cc1cf0116191c075865f0f9a179c05c8d6f071e078436acbd71efe28020f0cd590c8e197c3e685e70f8e1db40f08e590eda35640f086d5140a1c0c54841e19b1e077c0f08d2b0c660b243e741e181ae039490f81e0871f1d642c8838e8eb3363c4fa40b9839e022c32380eb1b5a3e1c05c91f7152a127e1f38df488a317444c541cf8116191c07586390cbe1f1c5788d59039e352426e41cf90922bc45f28d591ade191c074c65f0f8e1f1431c849f11f9039e4b6896b05ca25d205cc591072a073c41c918f01e6379c0738f7b19c239cc5f381ef101d022e45484f3035e191c075865b011602e407480ed1ae6060c129804f16622a546fa84e108a2055e02781570c33167426544f7871a44ca265cbf91db62a3a216c04f03be1674526425381da13cc0d78183198a14940a3c4d303263ef2074c4cb09e606bc32380ed031202040a38bad009e19740748bc90f8e2a5454386c9218236c4129414793fe06bc07684f31a32223c5e49205150d02e632380eb085a111c05c8bad0cba1f1c3ca80d1206a23ea05cc8a9011610b407684f3035e060c0a3864701d63464259865f0f8e1e5459885251bd2286427d80b909ee2f44243879289ef211c73090c906e6134c1fe442d811622a427981af0c8e03ac0768183028e334421680e903562eb432e8b4d1b621f1c15e8d5e835713cc0d784a909ee06ac5b1442d835e2cc41878f8c827b2a1c87589fe81d306bc598408b915213cc0d7864701d619ec6b9865f0f8e1db43c187a9085a132c30c8759175a013c07681890306334442c813d011603a45eb8a89240a2802074c4f30306196c02787c70f061db433d88f706e603a44318f9509fa2092431c5cd02ae2cbc76d44519516280c9028be081d316748f1408b89e603a4695808b05ea18d431782c706e6455448184510a2a445487c475989e606bc68c84b301da060c4478393198a0f74790852521e620542698bdc8c334474265c4f3035e03bc2548afd030613dc66883a1035645ba216c64701d6197c3e387830f2a22a433d81af085a132c0768863175a1d64598861914e5218e45484f3035e03ac323865f09961f143f28d190a4a13ec4318487212a2f5a431c4fb0c8e03ac32f87c70f8a19ec31c8793093e0cfc5a74793917e2fca265c0eb115219ec323865f0f8e1e543c1842d0f522f0c2658bad1a0a25c2265c6470cbe1f342f384f3035e346458e442d89e606bc43180ef09521e4c216818309ee051c1b9884717b63c042654ec39d862a327cacb5106522a2a447cd8f03be03a469586330f9f0b1c3e781cc83c3223c0f08b1d979227fc3818bc48eb3196c3ac44bd92820cbc4108b1d20421f143f287c70f5240ac82d83dd097a1ecc8134f8d8c8e2a1c5e186b313fd3e262c883ee9f0f077c1ca80fa9eff1c0c5e94f318ce2139c7984f798b9a0e345974ecf8b7e3b3a7bbca270d363d6a7b7cf6b129d3db64ed84cd12213dae14d87349ecf077c3074f63a40a24a27b0c269201609aa390c1ef0e4128562978a149ebf16440274f5d9252074c48a4f5b9a0e27ca54ac5bf0b762a527abca8717922f140f68b4c9cd3413474e4e599bea47c42df8a949b632d341128a869a0b16f468242e5885e191c1724a4d9b1e173c2a78633149934166d0852b20d216d60e883730b6933be6d8896485cb14bc7fa856105ca11b2526d0b1227124ee197832712752076197832d1249183e6828ed9149a3af207dc81d05ea073431980fa81a3196c06845798d36183a12fc25f0af10076011801c951f2fe467748398b222a3a282c69f107106a628281a8895b164c2564d1d89d634725fcc53517f138d631c8e3499f310e467c4e4180b645323dec2750f790e9627a91f4803b00741d24cd5891247f253ac577233d0bbe6c782ee85eb363c17a4a5ba26203da2daccd50b6a1f4a49ac93506620ca44b149598656249249aca7f065624d2424cf7712b233c230cc67b1c821864424497192e22a1c1948b4c92e30cb41938a74927b24f41988a5a87930f244b84db195120cc44b6449f8a56127a56dcadb065624f26bfc97106562d4a678cf77169d127e217918d093d30ee810898b0f992c2e6d88b0a8993334c7348eb2870f0e1c6d744498c7214ac6a1844909912d564c784e3187527ce4f984e509c225124f9cb1709c625024f2c94909c62cb24b9c97309c62f6a4f0d05d18ad271e2eb882e92cb2ef4703896c91df297c7038924872f39645de4387872e0e1c69a8ebb11dd243e48789130662271a4afc32b13e523b6476895f066229ea476c329065624c2091c12312be0cbc5aa463189b62594194893689b70cac1988a8082470c9c195897281d7042426d856f0b12278409180eb0b19136e09184db01d6048c4f240e38c4a038a075c0eb02460cec31840eb954203aa2c3c9011a5e23b226dc587149111861ca846119e214d469a4433886613f426d4d0f8966361261cc941090e250a561cc5509ca26da4f2c1091586)) (q (ReplayFast.packedGroup 6 0x74c14a82848cfb03ac00b84570b6a2cdc5328ecf13bd16d62da85d9144e2cdc32087188bb323fc07a8db31d6516d626f86630b6a1f1c07a8795166e2144423837312d116d633187c70f521e5433b8a27166e14ac80a85b5108d13de15f8d8f03be22bc16a80f109ed115e00b80eb0bb2115c6088b390c8637d42df8a6488af073c32d82bf01ae039407882f506e60e4c85386630f8e1db422b8b188bb3176400b80eb1b122cda30ac67d15f5176600b8af9064e2b92264c6431671114e8488df4873b24ec56d4377903a24f219acc5709ca26e20e7ced901ea073a16cc4e5098506d603e80791b2106a60758820802f0cec00b833f16b1048e07682be81c713e407680e30f42127a04ac07d00f209a2045c8591b95005e19d808b11fe005c04a81a9152a0f9c32380eb1bea44742728122835303ac323808b11fe005c04a81331ab20f9c2294095812a022c27c80ed036a12740d781830daa3cd419a8cc5210e06a40148f3e836b005c04a84f901da1e8424f80e303a2191c0758a050cbe1f1c36481b5151a2d4c3b38bea836b005c27c80ed0f42025424f80e301d6191c502865f0f9a179c790870308e9038e0f184f901da1e842e6804f072616441418711099632f431580e2812b005c04588ff012a0f9c50c864701d6197c6fa87c511b644742728449057a254a099c4f1093a17240da4095802e022c27c80ed012a06bc0c186d5035233dc79f82d92185025600b8be5140a43ac23d4017811623fc075865b012a005c6c781df057e03c407284cb05ea0e3489982d5072604ac0998377100216721bbc6470cb635645d8865d0f8e1db41bb911c857f077c2e882db057e18cc7c8437781ae03c407284c908ad0afe0ef8d8f05b60a8c3198fd0839b13940e6421d8f863d5200bc08b0f2603ac3eb88fb0c8e197c3e687170f8e1ea43ca88ff0ba20e7427882370c7214ac3df91f91a863984068837306fa0ddc0e883fd03520f7443f822103460a4430a8faf0bb20afc10e80168c2b074404780790ba210c43e786151bd6216c15147d7893a34fc3b48f0b012d1f3e4c58be0873b191c32f839d0f991e4e075808b012a03ac46d86470cbe1f1c47f8d590c7216f46bf84dc812b13e407687a1012a077c24f40958a4a03b404a86470a4a2fac2dd8be50cbe1f1c3d487950f251c660e28d42812b191c04a81df0e310d9624a836506051efe6a183731c110e761ce8bc28f2714ac6a185b51cc106d64008d3f16ee06d472f83e88e33197c3e38be50f2a3c12172c49d05c91b5624e87188c1f21e402744e983be127407684e9149a223c2ce460b9d860c9c5b74253835e03b43eb818319a2094c30545818b7a4422292c1af1dfd13a679880ed10f23cd224fc5cd21860e7e31982c9058e154c1c6839f0059114e6fa85bf08f509ee62984e11921005e69785af10fe09ec00b41ab89de03d40d7910503550e868b58e7f074244ba045c33b0115114664884e31369113e5af848916e10f2632d898f091225fa1a6cc450912303a172c1af100103ee8e38cc481d337546ed85ab1b99039e42c87bf04d502e66ce8b128117191c04580b901d203ec17280eb0cbe1f1c0738a95069a0f241f38e0687932f24543920513fd0d364bc8f6312290736270896e81cf191c32f80e70f9a179c0e686d481cf191c32f87c50ee61f342f380e685df077c6c788af05aa0e241cc913285cb12a427780f51a210ac676c81d916ce117207dc451017203a410a808b01f5048e19f895281f7191c5d680eb0cba1f342f387c7079203ec0918a890b7e33ba091c64701d619743e287730f9a179c09184e50562334c1728a90856303ac27440fb8c8e2eb432e87c70eda3cc407d81cd177a2f4c27284531fea035c15d8d2a839b077c3e685e70f8e1db4323812309ca348490f837301ae0bbc0e642158b8e1a6c25985910eb23ee4227903f05620d3410a8a9f1e49114607485c7017212a407a8f750c5a215a227c5c70d3612cc2c88fb9207e3dc48b0915b1e32483c3ab43c9922a1c844ba40e981d223ea1c7c4f10d3612cc2c083fd16ee04f620c814c81d314ac2de80e90116191c075865f1a863b443e3838f027a33bc1e4844f093d0f263b6921f09ca3d721c7c64701d6197c3e68d4301d202e41c785d1072e03448fc839d93162f221cbc37305d21e621c7c6470a5603ac2de8ed103a2197c3e380e90172022c31c838f05b60aec7d780fb1e620e5c1ce438f8c8e03ac2de865f0f8e03a4045838f073b33c44b2438f8c8e02e407480eb0cbe1f1c29585bd1da207441c78639072e17647d782bb05aa04ac29284fb20b22d6a1cbc0eb0cbe1f34217845117910e3e259852b0c723cc407d8faf05760b54095880081f743e41cb40e98172022c25480f509de117c2328cbf0c8e0dcc21c80f501d6350c44a8973073a2d9c0748a1912c237d2074c1d7054502e605c8eb50116191c075865d0f9a1f142f3877301d203ec6ac838f179e0f246fa85bf150e13a61728f44871f191c05c80eb1d6a19743e685e7071e2f4c3908a0089930dcc17a438f81d2173c0ef808b0c8e02e40758eb50cba1f1c07d8d590f8a1dcc3e685e70eda039c0918e39243e0dcc06b855305df18cc6954123978a28544ff40fb81ea0bbc07d80eb02461322177d1f703c30e6c27440fb81f616fc41a81cf8736183c67c916d1df1) (ReplayFast.packedGroup 6 0x360a2b8ccfb1cc11526029805505b914962f9813105b914066f08dcf0b563792264d07107fd130626083c70776374a260cdd9077a3a4a224c731209a16742248eac897b37dc75685fb1d1511262c5857114a90bc62d4876a81b7387c06d42e78bae1eda107c4e509c226ca06dc31101b6309c65d85bb024e428c4de8c5b18fe10bc2eb879b196213dc5648a4b0662162c14b8e071f39036e188869901b63c6c77985f30c5215940e8904d05ae12f47f48e9d1b4e376c61285bb041e140461089831dc6271c60f84dd03be0cc454c420f877e43f474a40db8d3213241078699062241344c189b7132626844dd8fe90ae214bc327863d085e16ec6d480db138e3ebc33282bb05e1087663e84fd192d083e34c8311209a3fa43b78d7106a60b74715903d043a38740b58e4c81b71a6418882451d4618a480e82d7025a04c41ac8e551bb640f48118e1d1cea0684018820f1fc50366224854901b2036c70f8cb7215e164c17385c119590b9e24185f303a242bc2c983110d3232cc7718cac81b3036417391b90b5d036617380d91919036e5508cb881b320dc1738c6d085e18f44e184e5120e241418883b70b020bbc2928ad7066216d406b80db01b20b5c79782bb1692194c66b8ed5098233222dac83718da1394434458185ce0c4466185b50b02270a2dac0d71e5e16be5d4833f1691160641b8c6d085e2ea4272832b10d10b9e25b8e1f06221a6479685e51ef639bc18886990cd618a416b8f2d06aa045c71d82e71675152622485490a8a20dc78e8e1f0abb308c62b848518f5152624f85459c3e32e2292c4f715a913a670f84b8893f127c257872e893f1a64188849f1de609143148d7105ad127e34c8311093e3c6c2f9904d0c523a7416b85990a9612f46a68c34897b04a46c1449f896a308c25e84b5066a159478e8311093e0b740e88cb718f6315c65685c106f215147ea44bd8d3212f4264cd71234d12f625a89b9096a1a64188849f05ae0b740f185491ef602845238cb316762e4c0f78f1f1bda390c0a58c94893f1a646b844578296406a229c63d09b2177c1bc853d0c36335a224cbff0892120c8268fd717d20c545fb86970d5619ac57f8629141607bc73a8f7b05a911265f48315096a3f5c734443d8cb21274088843c885b313c271899a83b33af476c839b09ea17348b58407009a38040ec8093013e421c788439d89e21a6c5bb87990b623ef21bbc52f0bc2157216cc2d917850c3e27787ff0d3646f42d88f3c85b3121c5e842b59236138448c423b92d6138c5df42158f2a1ea442390b30b5d07ce54d8c4909c626520d5cc3f09ca268a0abcd410ffa138c46b412b9382052c64f40e3936e138c64940cf923a138c51b4017819e005c5758afe819f005c07181f302ae085426f82b5019e08ec4f940cf856a04ac0718157093a06ac32d8d73093e033c2ce8bf8856b085400b80e302ae07cc07582b514ce19dc16c84bc856b038c0958641002e03ac77b84fb0cbe1f143f2905b212a2d0a10ac017025606ac0758215056a0e741bb830e873b196c1cbcd8f057e039430c42b581c606ac2e68215002e04ac07583930c823bbc15a837708a50ad615f808f01ca0bd210ac0e302ae127407686d51e6a055c071865b035613a40d780ed0daa13cc0c180170256424424e81f301d60e4c662864107ba37d432f84c90f8e1e0c3d490f30a4a4272095c0e30356055c307813302ae038c0d5849d10020afc09584f682af055c0d580e303e6005c15a80eb042a0e7407d8a6708ae2c7c52f839708910e765338677057e0394078864105ea197c1c987c7127e3db41ce84e509163dba1cecb1f072e3daa0abc215056a137c0d580e3002e03ac32d81af01da094c0c18d73090612cc216839d09c2055c5318b33217a1cd21cec0eb056a137c0d580e304a6120c259865b085a08540f9801715e62c7c2248a5e842b0ad40f981ab01c6005c075869b042a0e740278a6705b219dc33d8b1514be25044ed839715be191414a865d044a19843e381731f3d0e760278f5a872f2c542448b04856b16040f981ab01c6005c075839d06ee0ad4187d09110410ad6075801701c606ac0f98581073a085415a830f0b7e249453083971c710c3e1bb85b5061e2c1a2dac37719b10ad658a8a5f12822b7c58286450b7e122415a439d8b6a0afc32080e501e20e7432f82f51bea1f1c1b985bb0eda253c58f8d21164d16d634d84f1057e13dc09590328b0306ac071801701d6196c2798253090612cc027842d212230446db4525865a298a264d0df15e5115e2728c391ede2442224c2990e690c3e2458db683e7073c0d5c01701c6115c0d581f3061e2c6c2728948861f005c0718457035607cc53386770cf603ac320865f0f8e0c3c47786b31ed90c3e32f87cd0cf617447bb830f09ca16045b9894e861f262c58f41f391f6115c0718017035603ac29580ed0cee190432f8ed10f8a074416d82bb08922bcc19b8ade8357137c2548cbf03e603d42328373035627946d98edf19aa2c8c2718942835707cc18781aa88af005c22b861501d6362222bc0e3002e0e742928c1081c716d422b84df002e03ac0e78a2701da0afc3d0849f01c6074459e867d0e4e1f24264865e8cfb2be453286d315c917664a384e3165516d622b867b002e03ac2da867d166e339c00b85d915f203ac52f8adf13be))) (q (q (ReplayFast.packedGroup 6 0x17be8078c228bc729d4499427f94221224510414984fe05222dac29b1cf116be18880168b57277419f89ee8b03098c2c045a98d3622922c0c5cd002e00641c9831110d915f604180168af3164460545018a02274a2aec57f138907067e481c08a0338dc6008e370a0103c607280f10059094614b82508a9328b4631857f18dd0e861d08df48a87397419489588a030a5c54b44ed83de2e1a26bcb95065626ea087c1d3021d07860ff8f7b23c107660f081d88997406462b44c983b606f215ac2b509c61394511446388c6292a0decce1037912f614b8854895f13ac754447397960cbc4ce44538afa114a193c32712f60cac5ae445f998616f47e1444388860fb43f0817d1b7110d686d84d6885b107443e43c38c76150a193c32f064e259a042c093016602121e0d1ab11cd0d361a684870916305a1d5c617021d0e9621684e509c226c21c3c38709ca138c55143a3a38e0ff21d0c6430c8e2ce21c3c92b09c224b21accc9709c23162042c0850af10d0e61b85e118650bb675083fc85a317241d2426b89da33da133c26b04cd0b266a58608854f1384272899e851f44d43ab426b86520cb45ae426795060c9c54b424398da1784634423b9fce3fb2107c2ed067e2b845a7420b841e3144271899c839b073411d41c9a23e0cdc19d8ade834f12bc22f86870cd505a675d8386821f18ec0e440d19a3a13ac6be802c8093285c1a84019862200640688859035a090c076804881a3006406882d10032090c34282dd10da04a42d5831a81a3006406882430d0a043c1478d8d06a1043e42c82dd04d6011477340d180323fc406880470b0220dc34286870746101a068c5af003303447d4801881a3034439b801881b303dc0eb81dd054d034600c80d1009e036478e808300320c440688a5b00521862068c019217603440418019062203640d680ed224a12f409d8359009211cc343804d030644cc08783ed22590346068900d003103462ae91530033387c06c8f1d003246e406c40198622006434e80d106a503fe61683c112cd03a607487ee81a3006418882ab01061bac07f82dd05ae40f406840ff80320aac2e4869d106e41dc07f80510dd60ffc10583c281ff006415590770dd6020c18882d501a315241ff4019906e0c4400c81690dd603fc16e82d703a218cc2a483ff009a44cc68e859d1ef647fc405801101a20e841a140ff8b3a0c441338f7b10160144375816901fe0d8c1b481db237503fe028831107fe069c0ef80ff06a9069e0d380d084cf1674375816906220b54319854923fe03c421a81a7834e13240968eae82d301f403c808304ce16d200cc837062200640b482dd05ae40f42a486eb07fd05a641b80190dd605a481e805105920ffa00cc01900f201fc04183ff1b1e0da2164c36306d20ebc0ef909a82d31674375831101b20b542d482c9058e152426580f12376004406883ab07fe340476e81691bde0ef428043439352292c0b4864106863684669895f123d13261fe83ff0d0a17442648ffc8b6b020c2e890748b530b5440882c72061157684d8c09075d15262a48d148a4b34ac0ef863323050f0e1b1870f075e182484d41a78a4a0f0c0d34525834e0e861dc83c51bbd0d0e2de85bb149d07c60f883a081a3034450f40d981b203b4188834301b20b7414791a8868703641a1852501b22614672452581b212f618881ad0bc5069e0d383bb0b69036641b80d8893f358c1a94355a07a3ff20fdc50703f5090e188824283f71d1c74c41b38626234477941a79d4e0f1c6ee40db8626480c12240d981b20c4406d85af06221a742c040db81b60c4406c81a723420b543148f4706aa0c4416a81b30c661bcc3148f4704be07ea1aac62f1f6a127c2d441a781b2036c0d381b386221a7416b86291e8e0d520d3c0db0622036434e805101ca12f40d381b3036e04b408b87c12146080c1a98d6305f247ac26583a304be17ec21a44e98582132c12f44bd86221e3406c40db8622036434e80db048716042d740db8622036434e83530622090c06c91a123d60b7407882d501b6181c68a886d0b35127e3b484b884870c4412189d501b1090e06d831101b21a7412183559e5e387c1aa84b9034e1852121c0d90556014410582e91de9082e2a583a281b70c4406c869d01b60b746b885f283cb395c70582431cc505a66ff89e281d305a410580e882d339dc52b8e8681b703642c780db1e3618a47938051054a079401583b081b703642c780db062205a43d3801f076105a606c869d1ae1036e188820301b3036418880db02d20a3c05b83219bf20b7206dc0d9093e036c2ae84b90c360c442d7849f051e0434190809d013e33342f784bc893f0c442924449982a32346368485186d036670f861b01b6157406c849f089203ac87e84e8889333342248c368c3703642ce4615a30a050206cc0db068a196c06c44e9a09a3ab42fd8c34893f127c27443a3a1c20e8a24fc48301b6127a219c32b086517ee75385b5877a378a190c31101d6196c14781690641036e06d83110b5e036c168c28f1b1a37f20fdc1b7025a0b4206dc0db0c2a16d430d80eb03f63afc18885fa8b5316a41a8461b81b6196c2ce46159c3e0c442da80db23aa17ee075865b05a116d606d865b09d1036e1a280da8b5f0b74022812900da16ae05b8dfc8b53050c3c787568a4b1a6429285819b1a) (ReplayFast.packedGroup 6 0x1d5c0d191a1038a071c08f85ab0b0209ea0e3c31310f618bc16a41c581b217242e689e106b209ec0e3829703a607120d1c75701b207440d185c90b9a27841ac827b038e0a5c0e2c57f0509068e26f81a30aca0714075811e838b1a6418988ad0489068e3ab801901b2039c33b81a304f6071408f864104561a741ac8d57097908ae0738019038a047c1c9875701b23c4c4f081bf240a0d620e2c6990b261bea0d1c53101cd036606c80e70e6e29e40c3833f14c903660d180d9030e44820d1c1a3038a061c2fd41c581ce048c5f2818706762cda06cc0d903472a340c38a65066629e20c3cfa901cd03660d181870456039c26f8d7d01b2048c59e89df166e2be407384df1afa036414d857f038a2cea06cc09121aa19c432b86df058a0c240eb8ced01b20fb43e941c581ce19dc29582e7038a14f2115c33f044f0cec5a941a38cfa0cdc0e341878d2a068c0c341c7961e2dd20d1c0e709be34cc31788cc830f039c0c38c1282930a440d141279db61602073c9a90ce2137c07385c919c63572073c0e7024e071c5cc8ac314ea0cd2073c1c701ce245c0a48b98844734743744149935219c426f81490e223bf46ae4149859e2b0a073c4df135219c42e6887b1ab9017632b83090cd21fdc796403b890a35d200ac62b002a077c8c140158d06173c45480150a96097420340159152418c338862f0c56188c31685cf046e0b741c980e7044e08ac02e88950446092c01d900702920052454c62b0b9e077c1348ceb112b0fcc04b488f8efa3e0243fcff31e8121f62c980188ecf127c5fd83371749127e5d2849f067e2d1224fd1a7060a46843b3849f0e611d9e8d08305234e01246648ba510fa2b4c1128e7d209a127e34e849f0ecd21f610181df209a165c8ee8ea28093469c18291a120c6418402446378c96175c83e42dd8aa61a0431b41359b1a04a409a82dc90f31ae48e844258bee1092436cce123fd218e37f8f8b0e023e9c06191d702a2119c25d85068cab351c10e4635894619520d3c0f50c6a069a42dc5c32171215e18a8f1690ab077c2c0485180322ee419b8b6c84bf20e412f834380322eca12fc343209a174c40e864b04be14a441288510fd63b4427e8a9d0b7a30747988c2290a300646e843438b36097c1a183071d4520e600c8bb5066e2da21a1c81d0c96097c1a1865f0f8e1e5441c8c29106a30ba41cc019176e178489f481d90722072424c0eb1f81211e2dd80eb216920e619b8b60906b3984412c1d104c5207600c8bae8c6b18d479346d39a8a26f2146c68505190eae08483aa886b170421a442f885e1b4a407c2e921fa0ff23fec1d313cd07ae25281ea8cab1954336472b80321cac4fe47ef8d2a1662225c44b07051f86205829c8faf1a5c76547cf81ea361a0abc2c1119622ec4798157048110fe90d890c82af1ff427281571175044e797805103b6044c21f47bf89f23aa23dbca0f066e27ea3d0c1df0f211cd639a8f2e8f37023c7b041138a6a196416581130059199e42c83fe825704ac5ce41f5892607d218fc2b9238e0ec41b6831e8a6f199c29b8c308f2714bc66e466797f234d4333478d8b8615cc2ee878c8553164c154478f8b861e366b490b88edf2a5454985c317f91dae82687311d1d1d9e81282f88abb15744914757944a138451b47358cae1a54335811b1c2d1cbe7958719896e0062388caa509ca24ba381c6950b2a19a2379c5e10e39114e2e084528dab13d41fe46d38c76236233ed0a5178109fe13f84870916284a332d1c702b9198e12088ce8cc3175c10a464f86e637ea2fdc0170b5708fc298c53909ad148e5d08329159d135e0768311035a449477d8b310f4d043e2e2810e847f005c075823e895b13c41c88531094a36bc71685271d923e641ff44578ba20aac2fd423f906e08fc22b82a520421f342e8898b003240843e385bd0c762a845cc84d709b9115e11f82a508ae40843e685e7067e2e9c4fb84ad1741115e70f8b3a847f40843e3863b0a72115c565823f00320edc29185ab1c3e2b1c32791a514f1193e3208d4320421f1c3d485d720b2470c20686478d4a3e022d5c5430a47006411f853908ae2b2c81087c70f2a190419889551c0e138c2d5852b1cc21acc11c8a2b147e148c52445aba0421f1c29c8457159608fc1988e0712aa006470f91f31b5a315a2a1ca7f067e29aa11cc6410bae08e211fc6410c9e08fc2a1833f1299150e320833f0d66244222bd0210f8e18ec29c84390cc6115c2a1866123460cfc50d4543a0421f342f3864713e224d42a187211265115e33184390032172481087c70f2a190431d81a50cca0cac22b91a52346381c2d5867d070e0c3e1c8830e8cfb1acc1f08c4d06e60c3a22bc5bd0b8a115c55e4665a0421f342f38647126a0cc448785430e4229f2331c43920421f1c320864f1c3e19844c6823e8cc30cfc2ec464f92c6249c35989128c8f40843e386410c8e138c6df88210b7a29fa323ca7717121acc2d54629865629da30dcc9709c626ea30ccab909c624ba187c4a5061d185e08488208abf359433144af83a60952256c5dd0ada157a24cc69b093110e633884ae871710e41c544ab895a12aa11cc5bf04710d3e34f834e86af16ec1ab46158b823b8a303c0f51e2917ee7a585d313b10eae1d58df4861f1c8c187449989ce1262227c44f090e311a089c11305f9)) (q (ReplayFast.packedGroup 6 0x11f4287412d80220edc0ac812d1c86032c0c98fb704f6056a096c011025a372c0208e6f076e066c23391d70dda168c2d283d50856123c73985f50b19066e00883b703361d8c211840b04dd066e0ac819b2416382c0d0812d1b9600447d383df07aa39cc1b983330692399481e8e5723c614ec5c7419b802204b46e583b70e021c147d385a3084610ac207840b07aa39d47368e7306d617fc73284790326390c8eb8467244905660b1819d0dfe3f4c8ac8e0b02fa218c721412d81fa01040cc806b80be050a020c011076e120c250812d0262046c7298dcb1c660f2c1e88e6b1ce6462c35a86bd0d4a1ab404c8e7100d6390c0208e651016083204cd18b0d7e168c206829c80d7107410381931cda02642844041a3161adc29086b51f2e0b0401b80591af201cc06191d707be194c035877d0d4e103c2058e751cda1e941b582e302b213140dd802d00a2010472b415986be0d8426a406ba3161ad47cb83df006e000419c827d0336058c0b38e0b04b641ea030c81107f60182008c1ed02b20044251881d068e39ac233822f02b2119c0988dcb068e39ac01b80630d6a1a941748e6d00d61d1c2088ee080d7333c738401182b20d1c73580f5097204c46e58037002217d40f680630d7e168c23886e31ce100461a38e6b02b203d40988dcb006e046c71984b908ce07b403186b51f2e4114009806b002107b60ac834703da39aa008c59f002239ca0acc0f5057239bc8518019046a056215cc3471cd600041ac82b91bf20eee28384bb1b96462c35a86a51e9239b420c911b226a143a15cc65b1cde0d1c735846707720ae46e58d3d23150d6632d80011ce20d641dd8df91b950eee7378467068e39ac01b83bf1a7a018a1acce6f068e39ac1748e6d06ba10441ac8dcb006e0efc03187470d6a12ec35283e286b30d1c73581191c6611a41dc881c868f03d4011c3591c86008c033c0c91c660d8c1d786eb081210741d88e6d1ce2119c26391d70dda169c27f40238046014c1a383688047014c1b1802300421b9a00ec6bb00b213e403980011af6395c00e91d3059a399473a8067081e09b47a6435981ea014c1b480cb00f60d1e1b191331db60b5219ac31b02850b9e2338469075a107473842b9800237e2145c1191b950a1608b8e52848b0ffc0ae8ff0845f0d741748e6c83db0ef409cc1311b95047e0948e52816f048471940b1881e103473a90971ce102be91a8704813312ec7a4406b8a7235da001c18b0976134c7a48e6c8003000470580991cd6000c20580b680070004705806b1cde02bc6e580b11ca602cc732811f0272018c034800301cf016490680e68273000470580b11ca602cc8478e64813302bc6e580011c1602c472980b3228e3992000c099013e000404e81391ca6354c73280af1b96047c11786d6827302bc6e580310002047c03186b70d7e3f4c2d1811f01363b1c04384231c4a102c0f640af8002047c04d80af016a382c72981391cd609140b1816f02ce389472181c505e609ee73684bb0816191c7a44245815e382c09c8e6b016a394c3a69158827300041b183cf228902de1f98e6c80d700047d18e6b048a39cc0358e0b015e02cc0588dcb1016399472987d90bfe473435e406b813e00041228e7308e2047c09c8e65016e372c035827b1cea471c736922f237d09ee2078424827300047d18e6b048a39cc23882910bfe0ae41e98dcb101604e4137d1c71cd9091623883d10571061e08b8e3280d71d8c08f8878800339c4000840d023e01ac3b186b904e6399405980b7030e382a035c11f08450006738840d0002382c05780b31cca01ac6e5811f045701643b1875f0d721df4001806280d7047c21486f10bea17c473a40019ce2103408f8071000238cc02d8f82800301c4738840d0002394c05a8dcb00b2047c447400180e239c4206811f013a08ac23382450efa01640008dcb016e39940358e6d1c6208be11b8249047a395c1178e6280d701646e5806b05d1091608f8f80845739c4038840d023e3e0c0cc811f00b2372c03588a7115611dc28f411f813e0edc08f8e6f07721c3473541ed838a39b208fc09f023e39cc1e383bb1b9639ac05b80af0fbe3e8c7328e0b08ee39c42ff8e3300b609cc20680710d5d047e1db809f0456352c23b8471023e1bac7198e71016e02bc05a8e0d00b639947058e5303da1b043be826f068e398a115ce7504560912125c6911ce909167558e748457103c1db8fa309a239ac73683bd00ee372c09b80b7015e04947298e651c1638cc0f6827500b641ba113c1251c6507b676381311c49071e7a88e62838b058c0b38e4301963bc20d1c6d71d7208dc11e8e570516398a0c3d1d11b95047e6e583bd0efe39aa073c75f0dfa068414d8f5881b3039c19f80e701b2089a073c18715ca0cdc0c38af901b3039c08f81c7038a036419f89f081b307144ef81c50346042406c89f114922914321865f0f8e1ea40f68a46838b071426b80e6838f19c43df41c5823e19c426f8dbd038a2e5426f80e7023e19c46de81c51aae48542e681a3196a15dc19f8b3d0fd613ec8898581060a3cbc14481db08863b6a0e2c11f09be19c46de8d570346457c06c41a3823e068c21c8cbb038a127c52580d90ae6177442d87b50f5207b465c41a381ce137c08f86710345071608f867101ce137c5cb81a390f6173426b411f89be) (q (ReplayFast.packedGroup 6 0x247358e53007a008c6e5403d87a60ba41138e6b1cda102c03b80031c4a000402d8ec11c1601e46898163033a1c7c37f870504da337c2d180ad2442109c20f85db1ce9008e0088e6d09660ba2008d18b1ac21f82004c0031c4a39ac01f8e6f089a0ee40048e33017e008c729851f083a0dc40b28e4303260042011c0031c4a002471980bf1cd639bc01180319b96462c35b8f6501c1008e0d78023001238cc7358e6f0772000c712844d05d2300c2348e710a260912011c1b7035e06647358e6f0772000c712844d007e35e41ea8e731e1203ac2488a2d179611cc3bc8521161a152463785390bfa0d2c225850c8013002408e801d9cd6372c8c586bf0b461f8413740099cd639bc1dc80031c4a113401f851f083a065400484f30306004628884bb09a61d7473640098a3e394c7358e6f0772000c712844d028a00244be83d51ce63c24075899c8013000c71281651c8613c48cb824480070004008801d001239ac0018e33019204646e5803110ce382c206840b00f241ec7388e6d022e11f41b586e9051d000e07280fd0046390c02980691b96011472980091cd600740088003000201b41ea8e7300d6382c01e81670ea101ae022806d07aa3c2483d82f510024772034c01d00d5014e0088003000235ec0348e710a3204a46e5803100a6382a034c0231c8600747378df11e0e1aec0968009231639aa029cecb20f5008e0048e6b004639c402981290132372a029c023003a147c001402380f6016c0048e6b0022000420e81931f6e0bcc0568e6d097609b403b840b21ad002600480531b9500260048e0b004600c600e8e6f078a474435f85a30d76150435b8fd30022108c206840f081639c473a8e6d1f6e01fc0d18e431cca482c0588e52801300747378011000241ec1f98e6d0816014c6e583c500621d8c3b086b919be476403180691cae002481e825d07ca202c16680e880a7014c0008067879e01b2011c363003a39bc00080bd0192032c7198e4300b601cc0118e0b00960b9c08086ed0b4600c4030c31b1b9500c600e8e6f078a00c2025c3f31cda102c6bd83b7079e0f346e58e7300621d8c3af86b90d4e01a41368061221d008e0648e330196390c039805b00420d8c00e8e6f0002008c1db83cf079a372c73991d101ce1ad40b38f971ca637c48eb8e7108ce063c20e87a5015a39d4136875a8047032471980cb1c8602f400e8e6f05ce04047d38f070e021aec9058e530252372c1e291d0803b000c011801d009639ac029845906d213c42e69200809700740988dcb10ce10342058e7109a239b2011c00300020044278907b0046129424984591045008e0018001002213c483d81311b9635ec0118e6b10ce103473885151dd5008e1e58022803b12cc0014011803a39ac0088e0b02fe394c0be8e430006058c0ce87050b461bfc7c58d7b0ed2012c73780bb0772108c2078e750bda398c191815309763c2a025c01d1cd60044705817f1ca6058c0ce87010d72462c09c401d80020074020ce051b9500760088e0b02fe394c0b1819d0e0a168c00e803187e6062a00ec3630022382c0bf8e5302fa390c0018163033a15040258079076e047c1e383c50d0a39cc7378459022a019c2bd801d005900460b180111cd601046e580311c8601ec05783b7078a0d8c7378a5b0e1100c60188081000613cc0c2411f89e6149c7d18842806301040088e6b02c605e47218031030d03166e583c508ee39ba018c0c31b96016403880e71ce600c47cb80c50202102c2338e6d079a0ba2018cdcb00621dc2062cf97018a1a9c1ef833d1a51039e01883c70e7d010608f8003002239ac00081310332147c1e78743066900460088e6f0262058c3bd8dca8023004471980410516390c1df91d10d7615049058284808305e4729803d02c61d42008c03d02c6004423384691ce201040bc87511ca5010672180c3083a00f40b180870d821b1c062854102a2067425d814d1ca5004601e81631a6e058c783854123ae067472181791ca5001613680ac8007000c73580410022039c08b8e33000a102c73683cd079e01fc73980b11cca202c2ff8a490dde03ac5254005800a39c4073814308ce107488d414381ce0014738818f000639ac0088001079a107473982c1015a09b46ad87ad1c85039e0018e6b00220f3c72980051ce2000c73580411cde00441db8dcb01da039c70591d1015e050c35f81950b4607140c5cff71cd9039e1f98e6d00ee102c21187630d7201a48ec8e57207a039c73240af80621cfa002c011076e10340cd8163000a394c057819c800b061c0cd8163081a010473780031cd600441db846903da372c0dd8f97031604047298005070107b60018e6b079e00420cdc40d008239bc0018e6b0022066c72981171c66062c09681bb88d20edc0dd83cd1ce5062e2348f970f1637c427f8e430976062a0ddc40d0d6a1d7c3bb806908521624247419b8082000c7358011033606641e781428337103400883b70232372c21181058ec61d9411586b90a82474403491d90342382c1498e57207a3992001c0411cde00441db80031ce210340828e330232056e4338dca820b103423484230ec639047d38341020904b60948dca800704b47298129000505663ed91d6800701040968e53022e38cc6e5918b0d6a3e5c35280031c86475c23383ba825b04b47198195083a) (ReplayFast.packedGroup 6 0x4c70540058072394c0218e71081a00741fb83f5000a35ec022816303420d1402080310ebe109c2fa849d094607da020c0391ca6010c738840d000a0104174842307a604146e540438072394c00280031c4a134402183b707a6390c6e5917b09760152022c0391ca600740ce404388e2051a00ec01d1cd6001438086fd0d7200c48c58dcb07a60ba2020c3b705d100e601c91c6807b000c71280bf016d00e600e8e6b000a00c435a918b007900c60028f97015d007600283f31c1601840644005808a382c01c804102c600c40028e43003a39c40018e25018239bc38d86d91f2e4664719837101b901060228e0b0062007473880051c8639bc0018e2507e6477c73583b9089a0104246849108ce11a432d80091c661b4c08e81651ca501060018e2501821de43bb8f651f2e1c6c8cc8165008500c600e80411ce1007600180451c160fcc018814108fa0072021c0dd1c6500c60228e0b0062023c04880031c4a39bc1f98e6b089a00fc1dc91df07ee001472180c106d6010c72b80990e3625f437083d50b4239cc29d8382813339ac73783b900e6000c71281651ca6063c08e8e3300b602641ea831d029e39943de8e748133000c71281651ca6395c7378e6b089a477c0008e730aaa1f0429d80eb18c5010e0228e0b006202440018e251cde0fcc735844d23be0fd40028e43000235ec81e82610602399473985ff008605947298209031e14643e08ee90406163463740439cca01147058e730bfe00c404880031c4a39bc1f98e6b089a477c00080991336394c71782031dd20822018c0031c4a39bc0228e0b07e639ac226803f0772001472180c1000200c404981630e361b842d083830a721e9c00180451c160fcc73580011c4a001472180c10062024c0b18e6f0e3600fc1dc844d0dc216841bf835b00fe03da018c0031c4a39bc02180308133000c7128e6f000a390c0608370800b001473884d3032602640b18f72813339bc0228e0b000a39c426983f31cd6000c712844d007e02647198d9b02f61bdc7294099800a39c42698ce8800b01147058e6f0006389404c80b102f6394c0ce87011f4e46647198191000a00e61f98e6a800b067438086a90dfa01fc1ee80031c4a000438d800b001a00e4002877c816302640228e0b0082010c73784fb000638941f983f51cd6477c22689931a36147434b8b7712d626744cd891905361624732831d1ce502660228e0b0082010c737840d00fe000c712816307e639ac01f844d0772108c3b18fa70ea61b0c8cc837f07061244719835b047e105c15682cb05f501160018e25008a394c009c16f0025011604c80411ce2372c7378003008a390c0098163232e0502022c0031c4a05ac1b380e9008a39aa04cc4171cde000c712801302d6390c08e8e330132209c7384099881a11a405840678002381202ac41d06d6421a020ce6f000638946e58033078a10340344039882e39b2009c0031c4a010400980bd0182390c03d803900aa019c6e580991cca0314739880b078e17fc6938921143a08dc3d3838914b5031604c8e6500ce372c009803900aa000c71280bd017e38cc2a580c50dba08dc11e81c6818b0edc06290fc8133019c0018e25017a02fc71980130082039c11b8099076e03141b1909b0759026603380e91b95019e0098001007201540334039808202040008e57007208dc0f28249221a399201cc0031c4a00e404c80bd017e38cc08e87cb1ca50266020809901cf372c0018e25017a02fc71980c11c86020436e83c51cde048443587d4813308dc0408001013244340f240dd823a394a05ec0031c4a00e43a040138006389401c8e6b0ef645646e586c50d52004c1dc80bc802739ac8ac86c50d521dec6e580031c4a00e400980bd9cde03740018e25017e089a009d1590d8a1aa4226871b002612fa020c0031c4a00e405e8e6f008239ac1dc844d22b212fc3628013039501062fa80031c4a00e4073804500020104074c0031c4a00e439f40bd8006389401c80bd01d2119c0928e330e7a452a074c0bd0bea000c712803907a60ba4073ce6d0816021c36585a3084d038609b8e52817b000c71280391b9602f439f40c987960ba205ecdcb0ef639ac1db8d3b0d8a3e9c87e80af800638942338477229638ca04ccdcb1cae3994459910080c3119c0018e25008a11dc719914b0dca3c1c7e986bb23a2372c09b80ae808b0edc0008099008a018204cc3b7000239c405e831b013102f61db82e908ce105c00083f31c1610340588e3306360312058c0710006389400080bf19ea452c13686e50c1a3f4c057cec71ca502666e583b705d2119c0018e250066390c1f980c51c1638cc0b58159010d01161db84d1078a39ba004c001001238140048363008a01ae1d6841d1ce241fc12540698e8a018a022cdcb0006389401983b7079a0f2c0318e730d6a1aec35f8f970a82168c022805308121c52029c2c1000210a489485f71cca040c73a40459cde000c71280231ce2147c8cc818d1c65008e0018e25031e014a004c0031c4a39ac0048023008a372c8c586bb0a82056c2068e710a2e014e0c98e531c8605940ce40459cd6000c71283d305d239b403b840b026e394c0928ec11c66382c02d8d1302c6067438f86ff0e0a337c2d19221084e176c2fa91811ce9008e0048e6b0046145c738840d10ce00f609b8dca8047))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c456862d0c5618bc00a82dd042e0162026c0610f7613c42e3869b0b521a2c1f48015207a013430940618b8e1a6c03080630b2213c4345804f002a0132032c5bf1041018e34d85c700ca182481f86130a36145c03080671e3206c41a7903d00c616b2033c015120501962e3869b16ee144c32886130c1201fc04b860480c7025c20d884c80c3018437a858f0d36189479d40618b0206dc131912080b714d42a9404d8b92152c2d6804d010901662e484031b8602cc8ba4057803213bc2528f430ff101561f783a71db5014e31d8f030a16365c0e886211b81012e0758d42808f07641cd85cd09ea12a4079838b0562101c04990130da901160f780008087195c82a40418082010c2dd85c11681010e02185c10b7619dc0848c8315ba0902021c5bb0b82317a020c5c105be23ec2dd85c100322a8465640238d2a35b200ec7350cae1e8400e85990cd9007679782c50cae2daa005c00b003a008a01fc29b0afe17048c38713007b46ac10c40239632453c011800b00730c4c019c1e10001009e43e80da804316ec3dc400b8016314c62d80210bf5002e62d800b10aa2a92010c021004e2f02010c02116ea0cac4c982c52175008662d810901b220840108c59117200246aa402180162a9462d80210b8221546294021821200ca00ec0270e5e2f02005c01d18b6036401e800b18b2170c0d4401d804e2f0401e801d1a7215941868c570016316406c85d7144a41346d3878e803b2c6462b800b18b2009c5e080d90bae0c4c5128c55209a453c0f085731b021e3a005c02717820364512800b18a617140e9801d18b616ac01e83aa803b009c5e0831300321c0c32b801d00422c62005c02717821a742e380390b1e274458c914f0402002a01cc027178222e401c80098032468418282890012132201ec32916e900e65128c5b163231542bb89870f9a179c3908c5680670364410403181d63c3a013c33716e9008e5e0833b163100868a7859500160cec5e0400b862e0c4c005401d8d2a16542e482008027422c56285c3196d000e1f78003020e044c009800105be119c03d807d00de01fc1608e7b1d2e392c13b8111240e38f475180c31acd004e1f780031ef6420c05181070225000e12380030b02004c00e807d00f200842e7826880430b0403c807d1ad6015c420401d800600740108399071204bc151402180060074097829e803b000c1e7846b0aa1004e00183cf0af1000e0038247003a004c1c480031db5004e1238013000e00760ef8235014215f444540138006011c43640038726000a008c3110011000e0018047001300a401080272375000e2508307021611040018481075200a400485c7037e40ec319868705a603546658cbc8013077c82684410042009c12382d308c216bc3b3873106220acc280876b1d1a3a24714844d000b31bc2b98a2c800718948ff40018012372c00083b70006389401980630d7e168c002818a801700040048dcb000a39b41e580111cd500060028e6d000239ac004801c80030d8c000846700d5000600080091b960014736800b059a39d420980031c4a00cc0098e6f078a01a2009c0091b960014736805900ee02bc7d3922a8003002c1668e750012372c0008e53000a39b440e83c51cde00f40908e330502342a005ce73000638940048dcb0066000472980051cda102c1e380630d7e168c0058e33031a014a005c0091b9639cc1e380031c4a00cc03186b51f2e452a004c067001239bc0028e6d00063894735803f06ba0ee4226837f0eaa156400583d51ce603ac248400b800a199a004c0e10003004c705800b00020164045400180020014736841100ee000c71280091f7e1c7c7d3816302ca390c0098e0b004639ac1fc80051cda000420884fb00ee000c71287d51c6602fc67a919908ce39bc3ef80a901a500260118e6b00161c3c00440238016004c70580051cda0044045400b800200147368411000638941db800b1cd600fc1ae80110846372c3b183d30ea64654737400b8026382c0028e6d00ee0f3c6e58059009500261408e7480030014736840b001239c40cc8039008239d473880051cda01dc0018e250002002c6e5803300c6010c35d827d0a82008c6f9400b808239d40048e710332000c000800b008a09f40308df2801700247378e710332000c712805b001638cc0188e6b089a0152030c195027d011673880411cea10840028e6d00ee000c71280010d4e1bf40098e0b00f201140b28e43032602b4143921d1cc901160028e6d00ee1c7a021c0591ea501060048e71033200e414080051cda01dc0018e250082372c02c80331ea501060208e6b001239c40cc800300630f3c01840418502002473780051cda01dc0018e25089a01046e5804300b6002c719874b1c16011402ac0051cda0d740018e25007e0dfc3a787550d4a01941f180df0976058c0b28ffb1c85010e0028e6d00ee002473782810082372c0018e250086011470591e920d501161db88588087002473780051cda01dc140835d00063894226803f1f7e1d4c1bf404180b20efc7c99188807339bc00183b7077239ac018c743027d00260048e708027000c0098e24801306640028e6d1f4639ac00483d3003b00446e54009800611c47d1841d075a0db400e922d00110076238841d075a007c001800100da100409d40058006389401c8e53000a) (ReplayFast.packedGroup 6 0x1ba479880bd870a02f2071c0b9016e040c00b40dd8a5616f42ad8848817302dc00b8fa90096019402380eb01720b6464188cb1466268c06e832f1622208434d85bf1562341c05e83850dd102de70f8064809702dc0258065002a120c07580e3090e191424480ef181a26645508bc7145208ec1978d9f0fd61f4427d86a30a3e06641a540ef81c6019407d80b70b761914243804b020a0f22071c0b70096038c62185bb131e019432080ef020b006402380eb175a0cbc6fa40ef95422ef406e8a2081c7019424580fb103902de032801501f60d32025c04b00cb01b4032865b01d6132c46490a308c602dc00b85fb114221542c081e3155e004490280b3045102de7d4826300fe35140e887c706621e545578e6110aa2282032c04701d6019442a806d09963624450406580da011c07584cb00ca2aba036c0f5106e20cc00b40478906038c0238505009b3ea400b404b890602da023c0e3090603ac026804701de01b4243864501f2012c1b9806d0c8a197c3e387951cc214ac26f839d074a08e433085d1070d03e662684e3133103be023804d01c6120c0778645091203e4082804b06e603d470d4105820a262207cc48909c603e460e810581ea07aa07cc23f01d6191432f87c70f2a221c73040ef809a03bc023852b047e19dc40c81d11091011e0268483008e01b408280f91345041603684e301f231c2036c2a716a9011e023804d01c6120c2438489020a138c036821103e62a8400a81cd056a312c2da8c4e80db138c07c834311a62354187806d193d0416082898113561f3c4c84105820a08440f98aa1002a073415a89970b6a266a082c0eb01f20d0c1c880bd138213f481440f987163b6422e843b024d011e02680e301de121c24480f909c626fc023899881f3307407d8c9c81df26942718c72809b120c32d80ef009a0ed4224404d81de038c26f848301f2190402583730e46120c6c2804c81f303bc071801901f209fc5d680b901ba00541a640ef81c632fc0778105090e042c071811518ba0edc00a8c67117a05d4036411581c603ac2f0852f022a04665508016822b1914821807e82170edc071867718be2304461801518d6022c632410581de121c07184df090608fc0818d85178e0cdc5bc410380fe1f1c3ca80eb106903be1db80e30cee19ec24180eb0f0a03bc0d5823f0c8201fc3e387a9020a339c025810306e631143cc83dd20563102082c9a509ca310a081c67b19ce22dc45a806c81df0e4c26f85cd0745038e07780e301b203e624183b481df036424191b501de433406c40ef81c6036426f84830bde03bc232864106e6012c06c839b18ed038e07c80eb0fd647cc2f080e281f303ac07c91f30c82197c3e685e7017e038a07cc00901b2040c06c833f066e2c9407c8bce82071224866874682031cac4288297217d03f60ef82d481ef34944e740f38b3218fa074c32d0b8a1b243f8918681cf18ec38340e189be1f7202fc05f1f1d037e0ef86de80db03ac2eb884700da1faa06ec29b108d036e3138d3081ab044c16a40ad815a292205bcfa9016d034e2e6839e819319c443f40c589c21152061ced90a6d03066c7857c817f19241bb40bd8b920e3a05bc4f304a502ce0f184c88163172417640af85ca04ca056ce1f13f22832054c4b52391028618a85e481333ea42fd408b9da601b4033407f8212408203ec3090e6901b620682731f0500ee90f800a80430e4424a8daf094a12b4146843720f63e6471f400993e200ec5a9807d172e00245c785ab0b06468481081d10f8e1e547ec803b16a601f45cb8009171e0c2c2d5400980fe01f45cb810920421f243e3802114f201b431c803b16a621d47d4883712ba002c06c80090fe6136c703407f972201f45cb89f115ca16040ed803b16a607bc0ff8311000101f601d8b5317220c4c4f8872f15ca01ae0f080448043008442a81df172e164c1f7403ba28627c41a2802100762e5c08490210f8e1f4436486a300d62e3c2c0885503a229e4305829520a601b4410825701b205cc711895c80db16fc5c9406b80762e5c08490210f8e1e5413181d11cc22e4a01dc03b0dbe07445c780210612195c3818b95058a0f045c8403b93e2008418486570e062e5414d834505de164c1598b910ae63a12010c9f100422e5c03f915116ca2e442ba86430cba1f143b987cd0bce1c5c3e3876d00da0364005887110e601ac5be84b9243e00ec786846d06ea0dec05f807d0116086c10f827103d210347be408b95ca03f406b805f17dd01f60f785630432158413a84150a663df2035cb65237201aa010c07d0042163c34a85c7032e0b22010cb91172a026404580a100322d4c3058021172502860d989f1172a29e414b82b3062a3a1204cc07d062a13da045cb650b1627c2042c315224901b60e8826300d9008603f800b0c7a036403e858f13e22e5414d85d5004101fe0e7807d80da2e3c03e8b9717223ea418389f116ca161481087c70f2a21d47cd8a7910661ba430380d71a3a002c8a8855f170501f600c88b10cae01ec5b28b8f00160364184801916a63ea44ae832f00fa2df4242873508a62e5203ec30908de1fbc31a407b862a069a036c01922862d4a035c3b700d3006445840678bba15bc8404063866e3002030c52b078501662c98246809b2eb419b844e802b183c03087bb09e2171c34d804d0b52)) (q (ReplayFast.packedGroup 6 0x15c25c82d7099e029406ac01504bd0296395885122323a14116829b1695015e07a81b9027500be2f08c228057007c41c40258b3600542ce401f803e009408890fc804b0d8c7b48e16803f00bc1b7801f058a0094015836b012e2d5c1d9809f00ae352c3cf865700320c1c26080db0b3603f48ad80b0805f0c1c052802f00ad029608384c101ba043c162859b07620ebc05280d4821f3da416286951e5a0ec423b82fc81bb130408380dd0b320ec41d780a50217044c36f40dd8b3a130206dc6570b39012e7bd804a81930e6c06440cd8136405c1358f3281972bd41788fd481931a5c25380db0ffd01ee03d80f50e75006e00d80108177037487240a1954603a462440778ae6216a03ac4b7008901ce0f78033862a00ca038ced901ea0e5452981f080df27142eb89c280af04342fc403d8b7e125a006c00d022a00f2006c00d007a0d1400b80570f561f2403f405782ea01dc03a85b6809316ec26e403d801a00f432080eb0cbd00f601e87c70f52015c03785870872003402485ab01410126039807100ea0c148d380491c1e39140be815e80df1f1c05d80c9110a00340848019051221548d091a703b601ba064c00d0f8e02ec08486c900e201d400c828910aa46848d381d103b601bc41e832904aa16fc480406f80de06f42c880cb22ae391a05dc00d10aa1ce436480bb110a005400440bb801a00642c081d101760cfc41640bb80e601c403a8329064a093415e829110ba024634e889880af00f402b800d0b56028400688550f8e1ea403b80750b6600342d587c70d9223a441d85c3001a160440f81d101210286429833f10ed015e01e87c70f2a015c2e0800d021246840e888f902e9015e3e386c9001a028442a91a103a202ec02b883a817701c403a85c30122095419488088143015c474409180e201d41284057801a01dc03a8fbb00fd00f601e889f00ee01d4006809100fe1f1c3d485b3113900f644880151126003400b889d00fe275c697400d80ae00340488057001a03243558890801b042c00683371061003601e800d0676201a01ec03d03a2003406480a101760ccc00440bb819200f40e8808c8143213c046c697096a028201ec295021e0cbc0388075049a00f40ea874920a500f600680c9007a0c5419d8071109e217400a863f023a214a01ec29501920c5408580570bea0acc006810f00de01cc03b807100ea364c70c8e811c9239dc72d808d19fa137c27181710176389c2698f79019a3b6a006c10b0192003402b80730cae00f42fa829905660c241628e490faa0bf201ec03d03a21b7c064403d819200f435588e0807b032432b810f065e01c403a8309058a1e1c30f81750aca00f42e2852921a614fa01ec07100ea205c14a824d0e4e1b3c01e411d82ea159429482b6822b0cdc440410f801a015c3fa83370ff5042e08580c9001a043c02b87d71121042e064800d021e0cdc3eb80088193222402b833711450236196807100ea0322006c00d011a3ea4430408d80ae003419d88a2801b015c006808c8193170c76640bb8676212a048c865067e2112046c891001f0cdc004400d801a1a5c415807700e201d43388fad012234240648d0c801b1a5c03b807100ea00347d690051a12362c8008dc91085003634b8163113603b487884b5022a00341fb885907f60234085885f01750036279816300e206240078135001904568ab8233058e0b6a006ce1307e2003403880751b8a385436d8e108217003403980771ca2371c71086db1c9d015e085867500ad032680180c8821f3ec47d64057821601dc03a89070242043c47880151216015c46381150f5e16ca02bc10b021e23c40908056821f0484483810f100a34bc3d886a1023e20fc08e8888823f34bc3d8868f0b7a047c41441218d121a042dc8907021e2014085807700e201d4414812111e2306400a883f12160cc42d982971a05048641485b9120e043c4028d2f0f621a3c08f85d1107d047e0388075066212ba08ec10f100a042c34f807300e201d41958325057a21844f583050f22469c0af8353207a0964701411582161a7c03980770d1a1f9c45288dc821f042c679830510c20cfc444410b91c6041638c80448207141c1ed8e9e81df385c08d8f2e81d317ec79180dd81ba039e194800881bb03742fd40e3858a4684182819f05fd037608480d9017f171441040bd81d2414a05cc5290ada043a05bc45f02462b52025ceb704620992022c3130d3219bc02285950031011647a80b90be607440258699016e185433780190b263cac0f08045148502e62f981d100961a6405b86150cde00642c98f2b11ea2cda05bc5f303a202dc47a80ad00961a6433785651e5632dc59e872111be398205bc6990cde006447a8593195d019626e882e8097387c02586990cd6189c00c8f390015012e34c866f003216540258e1f1969012e34c866f0032164c0258e1f1955012e2e086990cde15942f981d10cd6387c0258e611965012e22380d90c7a177c18c84d8808f16f42dd8c84806301b40328e1f016e1914243804b01d6197c3e685e70062317c05f8c5c8063005c18380dd016e121c32280eb0cb6197c3e380171f5201940238449118a2f1c4cc8155065e2aa401880e70dd216e463585a9017902de03280470cb602dc00b8fa90172038c22488cf17aa269403f832f0f8e36fc0738ab51916) (q (ReplayFast.packedGroup 6 0x6400380f50032001c02c803912dd016604e8059062a006401384e500ee0cec038845b179a032c5ee40778032001c06340718d2a114c5f040598032001c02490ed1659012602c8f6700b2363c2e78011009201c402f8ca880e301c4003804900ee02b46518073166501c602c82ef062a012402c80110eb232a2024c05903be004401385f500e20fbc2b28593041631443b38731194e18f402485bb0f261ed411081490c0101c602c81df1b1e034c16a85f5062a0e5a02cc011004e028406480591582290465480710416314431e878d0ecd016606480a1004e164c255805901f6424c06c850701b6039431e8a23189630f42b98dba81cb324c51b878d1571036e06c8c4f18ea3294651821d0c7a192c37940c98032004407280db0192073403d8be28193004407280db0192073c10540c981ca036c00380ef01920cec4f940ef86761762072c019000e03d206dc0a10032004401380db15162f845f1807b005618f43c68bdc81b7001c067c33b2131028600880770042010e003801920f100862c885c71f120e4c5fc861d051a306a008c0cf0022001c01085810b22126c5fc8c2a8043004403f87c7000e010c01380a10176036c0748dbf004203bc15a40db94ee0cdc54540bb820e2e12050c01100fe1f1c3b68007019e010c0138305234e468434e80d706aa0b448dc8aa101b2028430b921f017631c2008c23f01b6033c2c081e3018203940598011002d039606785f501c9033e0218027019e424c0d440cf8086040406780fd0569040626f804301de04042c081e303b61734049839300ce101430d816907490406021845103e603f6010809281df19dc0218641047e01fc00387c701de03a435980210215010e0818043005a04042de8b89066e2f7a021c103004e185c0218f2312ad010e08180270c2e137c080807f0f8e1f34003810901fa010c2e5830f0216085422b85e1021d010e08180270c2e04040218f230749010e2e88109008630ec650410f866e2f72085c027135e381c62641018206001c42a80270202185c26f81f307221254332410190aa2e140808102820f0cdc5ed410390aa040a07ec85501fa040e11f80da81fb215431c807f0f8e03f45c289ab08a2468c080c337005a2f6a07ec00f0212009c79180d9104216f40168bde81df18641c38021804207aa033c5f52126034414b920500ce3282072c019000e039400a80ee81eb280c19d89dc81df2cac19d8bd881cb2f8419d8b3280730cec4a24027842603d419589ef16a2009c5c6872f007213b4571402781ea0cac0138b8504262d44077823f234203945c440f58426009c33c896f135603d44d9823f234207447ff89ac81eb246c3978039128a07bc4d64027842603d442a81df01fa0cac4b78027136503f65a88027171903d60778629125903be194833112b5039603f87c70f2a03ac0e88e61170a215453b40d1957a2aec53a89cc81470c1c2dc809503a200b40da807d01463cbc06b9083058219dc33c82351e46055c80488c50cc62422016d1a103be00b46cc88ea805b46840eb8289003600b41b791a103ae0a2400d802d03be0c1468e82030e5e46840e88305051216e4162845f209a47742cb807f1d4636943e381a516ae1e5428381031d3e195406840df85be037611f88fa81b72cb419f8b8481ab18ec31e8a51145a01c400340d18bc2177466040a7826204dc42c8ae8814b17747c2409d800e006479b40938032001c00b408b804a182202fc05f0115007604985c30039024e54085bb14fd0246278907481173b140ef85250a9e14d4078407780ee163c0d9407780fa0054458405f8b22163c02b8855000e448202bc01905560242028c1c10c2100be0178bd3066e2e02017c1050ece00bc64085ab00fe04243e38795234207447308c86805f31e400a8c890ece215451a8ab3240a321a015cbc500562f242ee8051178607240178bcb01be00ac5e48a87178e3d5c3d487b500ee27fa017c1c900fe1f34358802b179204240178a8710b627fa017c02f00a300ac5e481c900862f2c028847f11cd01460e4865703ce0c248d640438ace14a403f87cd0bce3ac2017c855178500ae005801517862f140158bcb0ad2007c2e5911d15e601fc3e384f1178e354410a402b978a27fc355807315e5007e4ff801f000e447a00fc015003e2f2c5438bc3178a0f642ca878109622bcc5bb805f0859007e5e18a870b8a2f1479489fe803b16fc5d3400d801a022a003c307058a0b5400380511e5d001e02181c3000e0a8400f801d003216742cd8d6303fa418c012804f03be027404980a5005600bc3994043846a001c00e80251e5e007c00c8043003a3ea402b8dd10b020d0c07480a58c062a1202bc01f00a2007400380e501ea12e485181fb0b36076c0684043803a001c3d0859a803b00740218657058a155c17d4043803e006402188131119010e00f80190f0e04041598d95021600643c382b3003e040416282d5000e195c00f82c503c6076c2a384450d56141c3a38e82800f0b1418382d500ae001c0218307003e00648dc9119014a077c12f40a5856604047424057803e46e40038043060e3c8c02b8e9b01aa428a02bc307058a0b5c0728007008613a2003c007060e03ba003c007060e0b1416b830702360be2003c01f0cb2195c7d48307058a00640038d6320c60bdc841809d014e) (ReplayFast.packedGroup 6 0x25ea01bc00d12cd00d600689fa806700345074031801a279a017c00d12a100b60068a2c805300346374027801a151200fc1ef1b0100762e6838d00b5005e0ed8725005202cc6044013a342469c34e8c04801b005c41b8013004e036400b801f01d6003400e802d006215341d08523005e2c24568402fa40a29f419f8a68803b004c0138017003e003442a80eb006240843e685e7003a150c53a802f067e29b200ec64101b203ac00e8033065237d42e1833f168d00ce8568ba6803b40843e685e701b216fc53a801d074100c6049804f006900be3908a58803b1c8457640139f52007c42a8027003a01fc3e380d9001a18e4017801309b900be49a85e30c61007600b801f00ae024c16290bb0041005e00f88550126005c03f87c7004e18e40268af1004203641f384dd0ede0cdc00e4027804e007c27880931e1632f2016c855003d009e273801f0ce2173401387f9002d009e00f8093087a03ea00fc09315e200bc028802d003e00c401980931542258200fc031003e00b402880eb001a00dc410800d00a200b400f8031006600bc0f984e5137e24c49028027138100de01980eb005e2a9c62f8821240a07cc0138c608067036401780eb11da2082018c01f005a00bc1f580af1595009e24c8092803f00b4028800d005e009c476801f159600ec01b83371431007e019803101d636dc01781f30ce2137c02084e5154e317c9028c611d522b9c00f40418ce200bc4df8931240a2704754905e80670364017803101d600cc4768db68067272c565803101d600bc0198a19066e00ea019d1a70872035c0194027805e46c40178119004d00b6028802f01d640843e4802d00a6011c656802f137e00bc660809309e200bc62f84e50c72343c00b8bf10fc646e40204047805e3c8c5788026805b01440168053012603ac81087c50fca1f1c2e88af1012204641118783005e00440f980592372011a02cc0110c6e13f40959216808f00bc31c89a316fe011c8d240538b9600b4049876909e216a468c84b300a62ddc09e8096805b014407590210f8e002402c8093005e18e44da8af101b2468c016833717c9016601791ae80a33ea426b801680772e6c2df8a7a806b0084049400d801a005c0068093003600d42c0885503c6076c06081bd015a03ac70f89cf0b8620dc06c80e7104100d6049802f1542290a006c00d234e035c41b807f0f8e1db48dc8e1f1462036401d400d81260edc0178035140e20345028855002a272450480ad0b86003201ac02f14ba024c8dc80fb10aa3ea40498035004202b201ac0f7108e291a017c09315e200bc2fd807f0f8e1e5408485391f52098c0e88e61006a1ba440188c51106028c75240358bf6042403f87c70f2a00bc13181d11cc220cc06b8fa901262bc42e88385006a46e459780310f8e1db40088e6701f22de44cc8dab18d500d604983851066035c13183071f522bc4162807f0f8a1f943e3876d0ba237ac0088035207a3c2c3cc80b10ba61be40188e67174500d60498385006900de34e8c06805f00bc01b869d0b5614e46034037805e16ac03f87c70f2a042401b80591cc100de0338037005e16ac03f87c70f2a042416f85390cb64684144830503a2067c7a88d47000201442cb8e7a80cf00dc01785ab234e035c0848fa9126e20dc55584e52372090455b405983a2468201bc0e91c3e00be04c806d047e01fc3e38795021201ac0178929122a47944bb402f80d614e406f805900ce08fc03f87cd0e2e1f1c36487950212171403881d307c23e6c14a802f0f2e14fc1278219006e021c29682791f5607e2038c337122501ae11f807f0fa21a8c3e3807100d602f40aa84e513d901ae11f807100d61394281406b80e201fc3e380590c7201ac26e407180fe1f1c31c802b09ca01c45388729234501c60848059017d01ae2de833714fd019e19b892680b317ec7d483e680a746e40298059036e037202cc053047e46c2029c1ad00990126242809c808b2e7c5fa831119622e7c44b8bf480870b7c0358766807f05b4008403d83ae407201cc4eb002100ce2af8010804f006447d4011802200e40138d4e802300640088033007212c40228bdd0d2e3cb4501807315ed00ce01c8bd900ea00460198011004e005a01cc027019d004601c8043009200cc07590210f8e1ea401f803d22920042027c69d1ebe1bea01ecabf194a089401e8ca2809300cc075803f0022012434f81b106ae013a024c033007e0124027c067147901262eb8a37006603ac81087cd0d6200fc42d80d0808700e401f803300862e244f7920514ed010e01c8011171621bc0278283217500fe42a80328073135c0084033971a00e4013cfa90021008e1bc809c802300440118075004e00440198af7140601cc5ee4033819e009e01980110092009c397807d06120b1432b86df03a2215c02e869701b2010c64b82c5007e0f0451d404397c20f045ee403380220124019872f017500ce51c8b2d00e6326a008c0110066326201cc33f166900ce008803317c62a84011403380220cdc5c6402f83a64572011c01100860274024802700f60c5401c848300b21214017802318e20b0c648402f945e0b0c51b4023862a001c04e858500a6008c017803303de2c8a029c09d06f20c5407980d9192e1704029405980f6001c02c403980f6001c01c805994462c5c0398c4a8073)))) (q (q (ReplayFast.packedGroup 6 0x137400680be802700140288003006a0a5c00e80150c01003601a800f06223ea4006804c8017003c70f80d8800b003c00185f50ba2001431e8e35005a077c8d080dd018e012c826801f00e1002619f8030800b004c03c800f007a0024002803900160f7400c815d070a3b92009c00500160f7405640098ba207743cd4005801e006455080270006005c0e881df008a00142bf806c800b004c002900900120cac0434017801e00f42e88019000602547b0808f002e034c8998045074e02c469180dc802f4074007400b8006004c002801d002e009c005832b09b217a440a80dc8017003c2e8800b004a002200bc013006e000c2fa800f004e01bc19f802f234207440ef8045019e15c2005c013001e00640058aa1010d002e0078e1f0016005c1958008802f007404e814b0011004e39b800e8007008c0158021002601b40078019054a468404182d50506011415d80030c9a007406e800d0ada01c4050804101a210ba009c02100da008c01580210026003402b4013801e0a94009800f00320a9405780168007003c00c801b0066164402a800323d500ce0078019054a038c04183a9055d00ae188800e80470164010ce1f001f003c04980b30146008401d8337006d008601080990046074401540238146032c002802301ba017405d80a5008900ae19f826300e5008e31e803300b61e3406e4021803a13343da80db0536252c06e4015806a15cc06e400f803a003c01f80451c6a00ac02380a3000a032c2858621009e0dcc0118021002a399c24180090d361e642788b770b62106402187a2802b0054004404f803a13642ef80351a5a0372015c0bb1f520324007803f1c6a00ac05d80cb003a001405984330296142c31085eb000e00fc022823708622b74062817710d20df404486c50d860242015c00f007e00ac022403f8b96013a015c00f00560dcc05d85cb007210141fe807f0dd100ae05d800f002a00ac7d480ca8057036400e882500c1005603b869b00fa0baa007c0e5001e005471a802b0182172400e803f19fe01dc02984e10165014e00a804509e2172426c81d500a60cdc01a405383a61e5c81b8060807f0054022800500be036a007c00f005700ac0228015012d00ae019805b0182018c060802700a6020402d8099044a00cc0e9802b0b92007427c806709c200fc06c4067804e345c03083dd1f89018e002805f81720372029c05b0066074c00e8099044a095439386cd1f360372027c0e700bd008656e80ba803b007402285bd004d007600e804f0042014a027c04f229202da027c04f066e018a027c123009e016a031c12300a2013e2df802680430e4c0108591198d0076061804f0186009c2df806701ae00740618062803b00f400e40c38b76009a00ec1df057e007407840ad8ba200e420140a583be098a030c061004d028e7d480ba813b138476b409381260cdc0274091876e02b2045c3bd013900461eb801080ff0fb4008407d89ce004203bc671002100f6163803c80bb18ec21a402980fa0172012c9eb002100160028af1013a00a406e80e9011607d4249830306ca01141b9801109c601dc048807f0b921a6c0128b0a8117001406e80e909be192405280450146030c34d85c915e2037406f84fb01162bc404e856b0d261fa410a802681bf10dc578809d0ad63f6c66d8f4f07ba1eb4013922d0bc2193a061c0e901461a6c2e4800515e2027406e80a5008a192400884e301be030c045c5d30115030e3c487ed0d25028e0028af1013a037405280450ad6028c061801109c6037c38540c3800a2bc426f831e8147001457884df0cee19cc027807f014610cc18f8010814b001406180e8812319dc2b58db50f2a1ed407484df0e16029427d8d1b007500a6014801109c6024401b40c9866e00ea048c01109c6001419f8f23005d00a607480050ba219c440d80bb1e46001604880e90192011400a80050051032601380eb03a6032403b84e500d5032606480e901de3cc401440ef81d20324338816101de174401384df0cee15fc2eb8acd042a1ed2077c03b09ca00aa075c0c901d203ac0b6802881d7032433880e90afe175c73090dd0f2a1ed442d80eb09ca00ec0b0807681d701ac0b0802a805300a4272807e81230244272802c800b00140e785cd01d2032426f86eb0f66203a002c0dd01d2073c2fa8cc507ba009c07580050ae6139404840eb902a1eac368852f1d61030e5788025018503a606c8af10032001c04b833b00ad01d600380ba80a7001c00c80ba80871e6424c8f0a804f014c013833700e900360068042808b003402240d5801a0352037c00d00dd02de00680b680c7003403140e7801a222a002c00d00090396006916881bf00344d340dd801a1d9a06dc00d0f6d035e006843e81a300343fe40cf801a1572065c00d064d0326006820a818f003412140c1801a099a05fc00d01fd02f6006872c8177003489040b3801a44ea058c00d20d902be00688e4815b003424740a3801a323a050c00d165102660068b5c812f00345f64093801a3002048c00d1245021e00689bc80ff00344e24077801a24e203ac00d17fd01ce0068b0280e30034590406d801a292a035c00d1559019e0068ad880b7003454b4059801a32ea02bc00d167d014e0068ba880a30034541404f801a2eaa026c00d15dd011e0068b7a80830034537403b801a) (ReplayFast.packedGroup 3 0x26c0048bbb0f4601f40544009801202d400380190a3e22c2004c09b02620b5c3e18019000e029c2614005862a000e002800315e201d2002c8370007003c00280030bea002418280dd0bba004c005863d01aa369c6d1806b0be21dd414b8d928017004c0018009001e0c1406e85dd0c920b148d38005001a02fc005801d09ba1c7403287b509f61a1c34f860105220d4408b87ad1a3e08140084013801e037400185731c3e01b2004c0dd0012000a006c0031f520374004c0bd001a000c0058005001215cc19f804100e20ca431e878e80130024006401181620042006c003004e175c023863d0016001400e80130f6a)) (q (ReplayFast.packedGroup 2 0x3e6c3ce86a30d2e0d2c070805c801f0b3c580400d8006001434b84b10cd6188c76540058006002c70f82c3041e001403d84b5039201246eb90fd01163a42005c6ab000500260468002800b00140018859001202140768135021a03340c040098012043419040098012000c161800700d1002600180b5013e) (q (ReplayFast.packedGroup 1 0x19fc84180ab218d001600182a9000d00064588003000a3bb400580091ef6164c25890571c3e07444f4847511f600040f7800d08f6304400782e10006) (ReplayFast.packedGroup 0 0x3062a000c082800300020b1432b82fd000a0bec08880290dbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31784 : (runProg 6 (evenMask 217) (s31784,get4 s31784 0) p31784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h28 h31 h40 h48 h63 h64 h76 h84 h90 h93 h94 h99 h102 h104 h115 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4104 u115 115),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u115 115),(R Z5118 u84 84),(R (R (R Z968 u67 67) u84 84) u115 115),(R (R (R Z968 u67 67) u84 84) u115 115)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5650,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2900 u64 64),Z6900,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z247,(R (R Z4407 u93 93) u117 117),Z247,Z247⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5232 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2238,(R Z5802 u115 115),Z2238,Z2238⟩,⟨(R u126 Z3197 126),(R Z7691 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z4711 u117 117),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R Z1392 u95 95),Z5440,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2428,Z6040,Z2428,Z2428⟩,Z3471⟩,⟨⟨(R Z699 u94 94),Z4994,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1735 u38 38),(R (R Z5554 u93 93) u115 115),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2680,Z6445,Z2680,Z2680⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4176 u84 84) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5148 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R (R Z5688 u48 48) u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7062,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4460,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u8 8),Z5256,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u76 Z2277 76),(R (R Z5828 u115 115) u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3315 u127 127),(R Z7767 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4918 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u31 Z1459 31),Z5471,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2503,Z6160,Z2503,Z2503⟩,Z3524⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R Z5022 u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1758,(R (R (R Z5577 u93 93) u115 115) u117 117),Z1758,Z1758⟩,⟨Z2722,(R Z6560 u28 28),Z2722,Z2722⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1081,(R Z5170 u84 84),Z1081,Z1081⟩,⟨(R u121 Z2125 121),(R Z5756 u115 115),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7297 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4573 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),Z5290,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2304,(R Z5857 u117 117),Z2304,Z2304⟩,Z3372⟩,⟨⟨(R u76 Z596 76),Z4956,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5495 u117 117),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2583,Z6245,Z2583,Z2583⟩,Z3610⟩,⟨⟨(R u1 Z823 1),Z5044,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5610 u48 48),Z1834,Z1834⟩,⟨(R u62 Z2783 62),Z6712,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3840⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4363,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1121,Z5213,Z1121,Z1121⟩,⟨(R Z2186 u122 122),Z5776,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7567,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4663 u48 48),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u31 Z1352 31),(R Z5422 u93 93),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u62 Z2354 62),Z5956,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3420⟩,⟨⟨(R Z651 u93 93),(R (R Z4974 u93 93) u115 115),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1669 1),(R Z5523 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2637 u35 35),Z6344,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3690⟩,⟨⟨Z909,(R (R Z5097 u84 84) u115 115),Z909,Z909⟩,⟨Z1888,Z5629,Z1888,Z1888⟩,⟨(R u63 Z2836 63),Z6872,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4135 u84 84) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z974,(R (R Z5122 u84 84) u115 115),Z974,Z974⟩,⟨Z1977,Z5666,Z1977,Z1977⟩,⟨(R Z2925 u104 104),Z6957,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4415 u93 93),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u71 Z1167 71),Z5238,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,(R Z5808 u115 115),Z2250,Z2250⟩,⟨(R u126 Z3207 126),Z7711,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4716 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u90 Z1424 90),Z5446,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2449,Z6056,Z2449,Z2449⟩,Z3498⟩,⟨⟨(R Z704 u94 94),(R Z4998 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1741,(R (R Z5562 u93 93) u117 117),Z1741,Z1741⟩,⟨Z2684,Z6464,Z2684,Z2684⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4183 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5153 u84 84) u117 117),Z1046,Z1046⟩,⟨(R (R u40 (R Z2055 u8 8) 40) u48 48),(R Z5693 u115 115),(R (R u40 (R Z2055 u8 8) 40) u48 48),(R (R u40 (R Z2055 u8 8) 40) u48 48)⟩,⟨(R u121 Z2957 121),Z7127,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4484,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1217,(R Z5273 u117 117),Z1217,Z1217⟩,⟨(R u76 Z2281 76),Z5835,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3321,Z7817,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z583 76),Z4924,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 Z1509 62),Z5479,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2509 57),Z6180,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩,⟨⟨(R u76 Z791 76),(R Z5029 u48 48),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 Z1796 99),(R (R Z5582 u93 93) u117 117),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2732,(R Z6568 u28 28),Z2732,Z2732⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4336,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R (R Z5175 u48 48) u84 84),Z1088,Z1088⟩,⟨Z2141,Z5762,Z2141,Z2141⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7343 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4596 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5296 u48 48),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2313,(R (R Z5864 u115 115) u117 117),Z2313,Z2313⟩,Z3378⟩,⟨⟨Z606,Z4960,Z606,Z606⟩,⟨(R u31 Z1614 31),(R Z5504 u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2599,Z6264,Z2599,Z2599⟩,Z3617⟩,⟨⟨(R u65 Z847 65),(R Z5060 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,Z5614,Z1838,Z1838⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6796 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4376 u93 93),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1127 u94 94),(R Z5217 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2196,(R Z5781 u115 115),Z2196,Z2196⟩,⟨(R Z3119 u122 122),Z7587,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4679 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u31 Z1359 31),(R (R Z5426 u93 93) u115 115),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R u126 Z2380 126),Z5972,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3427⟩,⟨⟨Z655,Z4979,Z655,Z655⟩,⟨(R u65 Z1695 65),(R (R Z5527 u93 93) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,Z6360,Z2668,Z2668⟩,Z3696⟩,⟨⟨Z921,(R (R Z5102 u84 84) u93 93),Z921,Z921⟩,⟨(R u102 Z1898 102),(R (R Z5634 u48 48) u117 117),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R (R Z2872 u115 115) u117 117) u127 127),Z6885,(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R (R Z2872 u115 115) u117 117) u127 127)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4144 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R Z5128 u84 84),Z982,Z982⟩,⟨(R u7 Z1992 7),(R Z5673 u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2929 u104 104),Z6974,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4443 u48 48),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1182,(R Z5242 u115 115),Z1182,Z1182⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5817 u48 48),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7744 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4906 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5451,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2453 u127 127),Z6100,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3505⟩,⟨⟨(R u71 Z742 71),Z5013,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1749 102),(R (R (R Z5567 u48 48) u93 93) u115 115),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2704,Z6492,Z2704,Z2704⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4199 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5158 u48 48) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5699 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z7200,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4500 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),Z5279,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2285,(R Z5841 u48 48),Z2285,Z2285⟩,Z3335⟩,⟨⟨(R u76 Z587 76),Z4931,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1520 62),(R Z5484 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2521 57),(R Z6196 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3547⟩,⟨⟨Z800,Z5033,Z800,Z800⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u115 115),(R Z5591 u48 48),(R (R u99 (R Z1815 u67 67) 99) u115 115),(R (R u99 (R Z1815 u67 67) 99) u115 115)⟩,⟨(R Z2741 u61 61),Z6664,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4344 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1099,(R Z5181 u84 84),Z1099,Z1099⟩,⟨Z2157,Z5766,Z2157,Z2157⟩,⟨(R u57 Z3033 57),Z7384,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4624 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1322 90),(R Z5304 u115 115),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2332,Z5894,Z2332,Z2332⟩,Z3385⟩,⟨⟨(R Z621 u15 15),Z4964,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5513 u93 93),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2610 u122 122),Z6292,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3633⟩,⟨⟨Z864,(R Z5067 u84 84),Z864,Z864⟩,⟨(R u99 Z1852 99),Z5619,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6829 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4393 u48 48) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5222 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 Z2220 99),Z5790,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4687,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1375,Z5431,Z1375,Z1375⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5988,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3443⟩,⟨⟨Z665,(R Z4984 u48 48),Z665,Z665⟩,⟨(R u65 Z1703 65),(R Z5542 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,Z6396,Z2672,Z2672⟩,Z3713⟩,⟨⟨Z935,(R (R (R Z5108 u48 48) u84 84) u93 93),Z935,Z935⟩,⟨(R u102 Z1956 102),(R Z5639 u117 117),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2876 u115 115) u127 127),Z6889,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4168 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z992 u28 28),(R (R Z5133 u84 84) u115 115),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2018 71),(R Z5680 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z6982 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4452 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1197,(R Z5251 u48 48),Z1197,Z1197⟩,⟨Z2273,(R Z5821 u48 48),Z2273,Z2273⟩,⟨(R u126 Z3303 126),(R Z7763 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4911 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1448 31),(R Z5466 u48 48),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨Z2490,Z6120,Z2490,Z2490⟩,Z3517⟩,⟨⟨Z758,(R Z5017 u117 117),Z758,Z758⟩,⟨Z1754,(R (R Z5572 u93 93) u115 115),Z1754,Z1754⟩,⟨(R (R Z2715 u84 84) u115 115),Z6520,(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4236 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5166 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z5705,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7246,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4564 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1234 u84 84),(R Z5285 u48 48),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2289,(R (R Z5848 u48 48) u117 117),Z2289,Z2289⟩,Z3353⟩,⟨⟨(R u76 Z592 76),Z4935,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u31 Z1558 31),(R (R Z5489 u48 48) u115 115),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2560,Z6232,Z2560,Z2560⟩,Z3591⟩,⟨⟨Z808,(R (R Z5038 u48 48) u117 117),Z808,Z808⟩,⟨(R u40 Z1829 40),Z5595,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2772,Z6700,Z2772,Z2772⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4352 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5208 u93 93),Z1103,Z1103⟩,⟨Z2177,(R Z5771 u48 48),Z2177,Z2177⟩,⟨(R u121 Z3060 121),Z7510,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z447,(R Z4631 u115 115),Z447,Z447⟩,⟨(R (R u90 Z1338 90) u122 122),Z5310,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2345,Z5922,Z2345,Z2345⟩,Z3412⟩,⟨⟨(R Z646 u93 93),(R Z4970 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1658 u94 94),(R (R Z5517 u93 93) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2626,Z6308,Z2626,Z2626⟩,Z3661⟩,⟨⟨Z897,(R Z5090 u84 84),Z897,Z897⟩,⟨Z1860,(R Z5625 u48 48),Z1860,Z1860⟩,⟨Z2828,(R Z6846 u28 28),Z2828,Z2828⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4400 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5228 u48 48) u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u99 Z2226 99),(R (R Z5797 u48 48) u115 115),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u62 Z3192 62),Z7641,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4699 u115 115),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1388 u95 95),(R Z5436 u48 48),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6024,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3451⟩,⟨⟨Z679,Z4988,Z679,Z679⟩,⟨Z1726,(R (R Z5547 u93 93) u117 117),Z1726,Z1726⟩,⟨Z2676,(R Z6409 u28 28),Z2676,Z2676⟩,Z3726⟩,⟨⟨Z943,(R (R Z5112 u84 84) u93 93),Z943,Z943⟩,⟨(R u102 Z1968 102),(R Z5644 u115 115),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2885,Z6895,Z2885,Z2885⟩,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4108 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z969 u67 67) u115 115),(R Z5119 u84 84),(R (R Z969 u67 67) u115 115),(R (R Z969 u67 67) u115 115)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5663,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2911,Z6920,Z2911,Z2911⟩⟩,⟨⟨Z264,(R (R Z4408 u93 93) u117 117),Z264,Z264⟩,⟨(R u71 Z1158 71),(R Z5233 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R Z5803 u117 117),Z2242,Z2242⟩,⟨(R u126 Z3198 126),(R Z7694 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4712 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1393 u95 95),Z5441,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2432,Z6044,Z2432,Z2432⟩,Z3472⟩,⟨⟨(R Z701 u94 94),(R Z4995 u48 48),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1738 u38 38),(R (R Z5559 u48 48) u93 93),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2681,Z6448,Z2681,Z2681⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4177 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,(R Z5149 u84 84),Z1027,Z1027⟩,⟨(R (R u40 (R (R Z2052 u8 8) u38 38) 40) u48 48),(R (R Z5689 u48 48) u117 117),(R (R u40 (R (R Z2052 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u8 8) u38 38) 40) u48 48)⟩,⟨(R u121 Z2954 121),(R Z7072 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4463,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u8 8),Z5269,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u76 Z2278 76),(R Z5829 u115 115),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3317,(R Z7768 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z580 76),(R Z4919 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u31 Z1461 31),Z5473,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2504 u104 104),Z6168,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3527⟩,⟨⟨Z787,Z5023,Z787,Z787⟩,⟨Z1762,(R (R Z5578 u93 93) u115 115),Z1762,Z1762⟩,⟨Z2723,(R Z6561 u28 28),Z2723,Z2723⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4316 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R Z5172 u48 48) u84 84),Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R Z5757 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),(R Z7322 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4575 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),(R Z5292 u48 48),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2306,(R Z5858 u117 117),Z2306,Z2306⟩,Z3373⟩,⟨⟨(R u76 Z597 76),Z4957,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u31 (R Z1574 u15 15) 31),(R Z5500 u115 115),(R u31 (R Z1574 u15 15) 31),(R u31 (R Z1574 u15 15) 31)⟩,⟨Z2585,Z6248,Z2585,Z2585⟩,Z3611⟩,⟨⟨(R u65 Z840 65),(R Z5052 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1835 40),Z5611,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u62 Z2787 62),Z6713,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4364,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1123 u94 94),Z5214,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2187 u122 122),Z5777,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7568 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4667 u48 48),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u31 Z1353 31),(R Z5423 u93 93),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u62 Z2358 62),Z5960,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3422⟩,⟨⟨Z652,(R (R Z4975 u93 93) u117 117),Z652,Z652⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5524 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2638 u35 35),Z6348,(R Z2638 u35 35),(R Z2638 u35 35)⟩,Z3691⟩,⟨⟨(R u90 Z910 90),(R (R Z5098 u84 84) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1893 u38 38),Z5630,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2837,Z6879,Z2837,Z2837⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4136 u84 84) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z976,(R (R Z5123 u84 84) u117 117),Z976,Z976⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5667 u115 115),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2926,(R Z6961 u28 28),Z2926,Z2926⟩⟩,⟨⟨Z290,(R Z4416 u93 93),Z290,Z290⟩,⟨(R u71 Z1171 71),Z5239,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,(R Z5811 u117 117),Z2256,Z2256⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7728,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4723,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1426 76),(R Z5447 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2450 u127 127),Z6060,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3500⟩,⟨⟨(R u71 Z733 71),Z4999,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1743 102),(R Z5563 u93 93),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2685,Z6472,Z2685,Z2685⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4184 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,(R Z5154 u84 84),Z1047,Z1047⟩,⟨(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u48 48),Z5695,(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u48 48)⟩,⟨(R u121 Z2958 121),(R Z7136 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4485 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,Z5274,Z1223,Z1223⟩,⟨Z2282,(R (R Z5838 u48 48) u115 115),Z2282,Z2282⟩,⟨Z3324,Z7842,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z584 76),Z4927,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 Z1510 62),(R Z5481 u48 48),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2512 57),Z6184,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3534⟩,⟨⟨(R u76 Z795 76),Z5030,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u99 Z1802 99),(R Z5584 u93 93),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2735,Z6608,Z2735,Z2735⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4339,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1089,(R (R Z5176 u48 48) u84 84),Z1089,Z1089⟩,⟨Z2147,(R Z5763 u115 115),Z2147,Z2147⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7360 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4600,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5299 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u61 61),(R Z5866 u115 115),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3380⟩,⟨⟨Z609,(R Z4961 u115 115),Z609,Z609⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5509 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2602,Z6272,Z2602,Z2602⟩,Z3619⟩,⟨⟨(R u65 Z849 65),(R Z5061 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1846 99),Z5615,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u126 Z2813 126),(R Z6808 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4384 u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1128 u94 94),(R Z5218 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2210 u35 35),(R Z5783 u117 117),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z3120 u122 122),(R Z7589 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4680 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u31 Z1360 31),(R (R Z5427 u93 93) u117 117),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5976,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3428⟩,⟨⟨Z657,Z4981,Z657,Z657⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5528 u93 93) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2669,(R Z6364 u28 28),Z2669,Z2669⟩,Z3707⟩,⟨⟨Z922,(R (R Z5103 u84 84) u93 93),Z922,Z922⟩,⟨(R u102 Z1899 102),(R Z5635 u48 48),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),Z6886,(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4160 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,(R Z5129 u84 84),Z983,Z983⟩,⟨(R u7 Z1993 7),Z5674,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2930 u104 104),Z6976,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z294,Z4447,Z294,Z294⟩,⟨Z1187,(R Z5243 u117 117),Z1187,Z1187⟩,⟨Z2269,(R (R Z5818 u48 48) u115 115),Z2269,Z2269⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7746 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4907 u84 84) u93 93),Z535,Z535⟩,⟨(R u90 Z1433 90),Z5452,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2484,Z6104,Z2484,Z2484⟩,Z3509⟩,⟨⟨(R u71 Z746 71),(R Z5014 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1750 102),(R (R (R Z5568 u48 48) u93 93) u117 117),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2706,(R Z6493 u28 28),Z2706,Z2706⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4200 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5159 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R Z5700 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),(R Z7217 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4504,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1230 u84 84),(R Z5280 u115 115),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2286 76),(R (R (R Z5843 u48 48) u115 115) u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3337⟩,⟨⟨(R u76 Z588 76),(R Z4932 u115 115),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u31 Z1554 31),Z5485,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u57 Z2522 57),Z6212,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3548⟩,⟨⟨(R u76 Z801 76),Z5034,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u115 115),Z5592,(R (R u99 (R Z1816 u67 67) 99) u115 115),(R (R u99 (R Z1816 u67 67) 99) u115 115)⟩,⟨(R Z2743 u61 61),Z6668,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4347,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,(R (R Z5184 u84 84) u115 115),Z1100,Z1100⟩,⟨Z2159,(R Z5768 u48 48),Z2159,Z2159⟩,⟨(R u57 Z3034 57),(R Z7413 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4625,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1328 90),(R Z5305 u115 115),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2336,Z5898,Z2336,Z2336⟩,Z3386⟩,⟨⟨(R Z623 u15 15),(R Z4966 u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R Z5514 u48 48) u93 93),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2611 u122 122),Z6296,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3635⟩,⟨⟨Z877,(R Z5071 u84 84),Z877,Z877⟩,⟨(R u99 Z1853 99),(R Z5620 u115 115),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2825,(R Z6840 u28 28),Z2825,Z2825⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4395 u48 48) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5223 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2222,(R Z5792 u117 117),Z2222,Z2222⟩,⟨(R u62 Z3189 62),(R Z7595 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4688,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1376,Z5433,Z1376,Z1376⟩,⟨(R u126 Z2390 126),(R Z5992 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3445⟩,⟨⟨Z667,Z4985,Z667,Z667⟩,⟨Z1712,(R Z5543 u93 93),Z1712,Z1712⟩,⟨Z2673,Z6400,Z2673,Z2673⟩,Z3716⟩,⟨⟨Z938,(R (R Z5109 u84 84) u93 93),Z938,Z938⟩,⟨(R u102 Z1957 102),Z5640,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z6890,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4171 u84 84) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z994 u28 28),(R (R Z5134 u84 84) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2019 71),Z5681,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z6990,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4453 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1200,Z5252,Z1200,Z1200⟩,⟨Z2274,(R Z5823 u115 115),Z2274,Z2274⟩,⟨(R u126 Z3304 126),(R Z7764 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4913 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u31 Z1449 31),Z5467,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2493,Z6124,Z2493,Z2493⟩,Z3519⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z5018,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u102 Z1755 102),(R (R Z5573 u93 93) u117 117),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2716 u84 84) u115 115),Z6524,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4239 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1078,(R (R Z5167 u84 84) u115 115),Z1078,Z1078⟩,⟨(R u121 Z2119 121),Z5753,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7253 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z386 u104 104),Z4568,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1235,(R Z5287 u115 115),Z1235,Z1235⟩,⟨Z2295,(R Z5850 u48 48),Z2295,Z2295⟩,Z3355⟩,⟨⟨(R u76 Z593 76),(R Z4952 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5490 u48 48) u117 117),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2576,Z6236,Z2576,Z2576⟩,Z3595⟩,⟨⟨Z811,(R Z5039 u48 48),Z811,Z811⟩,⟨(R u40 Z1830 40),Z5596,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 Z2774 62),Z6701,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,Z5209,Z1105,Z1105⟩,⟨Z2180,(R Z5772 u48 48),Z2180,Z2180⟩,⟨Z3071,(R Z7512 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z458,Z4640,Z458,Z458⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5418 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2346,Z5930,Z2346,Z2346⟩,Z3413⟩,⟨⟨Z647,(R Z4971 u93 93),Z647,Z647⟩,⟨Z1659,(R Z5518 u93 93),Z1659,Z1659⟩,⟨Z2631,Z6328,Z2631,Z2631⟩,Z3663⟩,⟨⟨(R u90 Z899 90),(R Z5092 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1870 u104 104),Z5626,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2829,(R Z6847 u28 28),Z2829,Z2829⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4403 u93 93) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5229 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2232 99),(R (R Z5798 u48 48) u117 117),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u62 Z3193 62),(R Z7650 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4700 u115 115),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1389 u95 95),Z5437,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2401,Z6028,Z2401,Z2401⟩,Z3456⟩,⟨⟨Z680,Z4989,Z680,Z680⟩,⟨Z1727,(R Z5549 u93 93),Z1727,Z1727⟩,⟨Z2677,(R Z6412 u28 28),Z2677,Z2677⟩,Z3727⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5113 u84 84) u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u102 Z1969 102),(R Z5645 u115 115),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u40 Z2888 40),Z6897,(R u40 Z2888 40),(R u40 Z2888 40)⟩,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4115,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,(R (R Z5120 u48 48) u84 84),Z971,Z971⟩,⟨(R u102 Z1975 102),Z5664,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2913,(R Z6922 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R Z268 u8 8),(R Z4411 u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u71 Z1161 71),Z5235,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2244,Z5804,Z2244,Z2244⟩,⟨(R u126 Z3201 126),(R Z7695 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z4713 u117 117),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u90 Z1421 90),Z5444,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2434,Z6048,Z2434,Z2434⟩,Z3475⟩,⟨⟨(R Z702 u94 94),Z4996,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u102 Z1739 102),(R Z5560 u93 93),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2682,Z6452,Z2682,Z2682⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4179 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z5150 u48 48) u84 84),Z1032,Z1032⟩,⟨(R u40 (R (R Z2053 u8 8) u38 38) 40),(R Z5690 u48 48),(R u40 (R (R Z2053 u8 8) u38 38) 40),(R u40 (R (R Z2053 u8 8) u38 38) 40)⟩,⟨(R u121 Z2955 121),(R Z7097 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4464,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R Z5270 u48 48),Z1210,Z1210⟩,⟨Z2279,(R Z5832 u117 117),Z2279,Z2279⟩,⟨Z3318,Z7806,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z581 76),Z4922,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1472 u61 61),(R Z5474 u48 48),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2505 u104 104),Z6172,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3528⟩,⟨⟨Z788,(R Z5025 u117 117),Z788,Z788⟩,⟨(R u99 Z1792 99),(R (R Z5579 u93 93) u115 115),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2729,(R Z6564 u28 28),Z2729,Z2729⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4319,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1084,(R (R (R Z5173 u48 48) u84 84) u115 115),Z1084,Z1084⟩,⟨(R u121 Z2128 121),Z5758,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),(R Z7333 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4576 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5294 u48 48) u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2308,Z5860,Z2308,Z2308⟩,Z3375⟩,⟨⟨(R u76 Z598 76),Z4958,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1606,(R Z5501 u115 115),Z1606,Z1606⟩,⟨Z2586,Z6252,Z2586,Z2586⟩,Z3613⟩,⟨⟨(R u65 Z843 65),Z5054,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1836 40),(R Z5612 u115 115),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u62 Z2790 62),Z6719,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3858⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4371 u93 93),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1124 u94 94),(R Z5215 u48 48),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2188 u122 122),(R (R Z5779 u115 115) u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3105,(R Z7578 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4668 u48 48),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1355,(R (R Z5424 u48 48) u93 93),Z1355,Z1355⟩,⟨(R u62 Z2367 62),Z5964,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3424⟩,⟨⟨Z653,(R Z4976 u93 93),Z653,Z653⟩,⟨(R u65 Z1692 65),(R (R Z5525 u48 48) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6352,Z2666,Z2666⟩,Z3692⟩,⟨⟨(R Z913 u84 84),(R Z5099 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5632 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2839 63),Z6883,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4137 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z977,(R Z5124 u84 84),Z977,Z977⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5668 u117 117),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2927 u104 104),Z6965,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u102 Z291 102),Z4424,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1174 71),(R Z5240 u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5812 u117 117),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7729,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u76 Z525 76),Z4724,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1427,Z5448,Z1427,Z1427⟩,⟨(R Z2451 u127 127),Z6080,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3501⟩,⟨⟨(R u71 Z736 71),Z5000,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1744 102),(R Z5564 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2686,Z6484,Z2686,Z2686⟩,Z3756⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4195,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1049,(R Z5155 u84 84),Z1049,Z1049⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨(R u121 Z2959 121),Z7186,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4495 u115 115),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1224,Z5275,Z1224,Z1224⟩,⟨(R u76 Z2283 76),(R (R Z5839 u48 48) u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3326,Z7851,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z585 76),Z4929,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 Z1515 62),Z5482,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2516 57),Z6188,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3545⟩,⟨⟨(R u76 Z796 76),(R Z5031 u115 115),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5588,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2738,Z6628,Z2738,Z2738⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4340,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1097,(R (R Z5178 u84 84) u115 115),Z1097,Z1097⟩,⟨Z2151,(R Z5764 u117 117),Z2151,Z2151⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7361 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4603 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5300,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2320 u61 61),(R Z5869 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3382⟩,⟨⟨Z618,(R Z4962 u117 117),Z618,Z618⟩,⟨Z1649,(R Z5511 u93 93),Z1649,Z1649⟩,⟨(R Z2607 u122 122),Z6284,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3620⟩,⟨⟨(R u65 Z851 65),(R Z5065 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1847 99),Z5617,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6819 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4388 u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1129,Z5219,Z1129,Z1129⟩,⟨(R Z2213 u35 35),(R Z5784 u117 117),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R Z3121 u122 122),(R Z7591 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4683,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1369,(R Z5428 u93 93),Z1369,Z1369⟩,⟨(R u126 Z2384 126),Z5980,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3430⟩,⟨⟨Z658,Z4982,Z658,Z658⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5529 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2670,Z6380,Z2670,Z2670⟩,Z3708⟩,⟨⟨Z924,(R (R Z5105 u84 84) u93 93),Z924,Z924⟩,⟨(R u102 Z1902 102),(R Z5636 u48 48),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2874 u115 115) u117 117),Z6887,(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4164 u48 48) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z986,(R (R Z5131 u48 48) u84 84),Z986,Z986⟩,⟨(R u7 Z1997 7),(R Z5676 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2937 57),Z6978,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4448,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1193,Z5244,Z1193,Z1193⟩,⟨Z2270,(R (R Z5819 u48 48) u117 117),Z2270,Z2270⟩,⟨(R u126 Z3301 126),(R Z7747 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4908 u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5464,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2486,Z6108,Z2486,Z2486⟩,Z3510⟩,⟨⟨(R u71 Z749 71),Z5015,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,(R (R Z5569 u48 48) u93 93),Z1752,Z1752⟩,⟨Z2709,(R Z6496 u28 28),Z2709,Z2709⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4204,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5160 u84 84) u115 115),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),(R Z5702 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z7236,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4553,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1231 u84 84),(R Z5281 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2287 76),(R (R Z5844 u48 48) u115 115),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3351⟩,⟨⟨(R u76 Z589 76),(R Z4933 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u31 Z1555 31),Z5486,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u121 Z2541 121),Z6224,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3550⟩,⟨⟨(R u76 Z802 76),(R Z5036 u48 48),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u115 115),(R Z5593 u115 115),(R (R u99 (R Z1817 u67 67) 99) u115 115),(R (R u99 (R Z1817 u67 67) 99) u115 115)⟩,⟨(R Z2744 u61 61),Z6672,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4348,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,(R (R Z5185 u84 84) u115 115),Z1101,Z1101⟩,⟨Z2161,(R (R Z5769 u48 48) u115 115),Z2161,Z2161⟩,⟨(R u121 Z3047 121),(R Z7452 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z436,Z4627,Z436,Z436⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5307 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2342,Z5906,Z2342,Z2342⟩,Z3388⟩,⟨⟨(R Z625 u15 15),(R Z4967 u93 93),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5515 u93 93),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R Z2612 u122 122),Z6300,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3637⟩,⟨⟨(R Z885 u26 26),(R (R Z5088 u84 84) u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u99 Z1854 99),(R Z5621 u117 117),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2826,(R Z6842 u28 28),Z2826,Z2826⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4396 u48 48) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5225 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 Z2223 99),Z5793,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u62 Z3190 62),(R Z7596 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4695 u115 115) u117 117),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1377,Z5434,Z1377,Z1377⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6008,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3446⟩,⟨⟨Z676,(R Z4986 u115 115),Z676,Z676⟩,⟨Z1714,(R (R Z5544 u48 48) u93 93),Z1714,Z1714⟩,⟨Z2674,Z6404,Z2674,Z2674⟩,Z3722⟩,⟨⟨Z940,(R (R (R Z5110 u84 84) u93 93) u115 115),Z940,Z940⟩,⟨(R u102 Z1959 102),Z5641,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2878,(R Z6891 u28 28),Z2878,Z2878⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4172 u84 84) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z995 u28 28),(R Z5135 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5683 u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2946 57),(R Z7000 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4455 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1203 u8 8),(R Z5254 u117 117),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u76 Z2275 76),(R Z5824 u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3305 126),(R Z7765 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4914 u48 48) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u31 Z1450 31),(R Z5468 u115 115),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R Z2501 u104 104),Z6128,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3521⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),Z5019,(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,⟨(R u102 Z1756 102),(R Z5574 u93 93),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2717 u84 84) u115 115),Z6532,(R (R Z2717 u84 84) u115 115),(R (R Z2717 u84 84) u115 115)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4243,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R (R Z5168 u84 84) u117 117),Z1079,Z1079⟩,⟨(R u121 Z2121 121),(R Z5754 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7255 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,(R Z4569 u115 115),Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z5288 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2297,(R Z5854 u115 115),Z2297,Z2297⟩,Z3357⟩,⟨⟨(R u76 Z594 76),Z4953,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u31 Z1564 31),(R Z5491 u48 48),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2581,Z6240,Z2581,Z2581⟩,Z3596⟩,⟨⟨(R u1 Z814 1),(R Z5040 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1831 40),Z5608,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 Z2777 62),Z6704,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4359,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z5210,Z1108,Z1108⟩,⟨(R Z2183 u122 122),(R Z5774 u115 115),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3092 u64 64),Z7520,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4643,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5419 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2347,Z5942,Z2347,Z2347⟩,Z3415⟩,⟨⟨(R Z649 u93 93),(R (R Z4972 u48 48) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),(R Z5519 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u35 35),Z6336,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3665⟩,⟨⟨(R u90 Z907 90),(R Z5094 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1871,(R Z5627 u115 115),Z1871,Z1871⟩,⟨(R u63 Z2830 63),Z6859,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4404 u93 93) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5230 u93 93) u115 115),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u99 Z2233 99),(R Z5799 u48 48),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7651 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z493,(R Z4703 u115 115),Z493,Z493⟩,⟨(R Z1390 u95 95),(R Z5438 u115 115),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 Z2413 63),Z6032,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3469⟩,⟨⟨Z683,Z4992,Z683,Z683⟩,⟨Z1732,(R (R Z5552 u48 48) u93 93),Z1732,Z1732⟩,⟨Z2678,Z6428,Z2678,Z2678⟩,Z3729⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u115 115),(R Z5115 u84 84),(R (R (R Z966 u67 67) u84 84) u115 115),(R (R (R Z966 u67 67) u84 84) u115 115)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5647 u117 117),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u40 Z2890 40),Z6898,(R u40 Z2890 40),(R u40 Z2890 40)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4131 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R Z5121 u84 84),Z973,Z973⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5665 u48 48),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2917,(R Z6936 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4412 u93 93),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u71 Z1165 71),Z5237,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R (R Z5807 u115 115) u117 117),Z2245,Z2245⟩,⟨(R u126 Z3202 126),(R Z7696 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4715 u117 117),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5445,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2448 u127 127),Z6052,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3488⟩,⟨⟨(R Z703 u94 94),(R Z4997 u115 115),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1740,(R (R Z5561 u93 93) u115 115),Z1740,Z1740⟩,⟨Z2683,(R Z6456 u28 28),Z2683,Z2683⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4180 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R (R Z5152 u84 84) u115 115),Z1044,Z1044⟩,⟨(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u48 48),(R Z5691 u48 48),(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u48 48)⟩,⟨(R u121 Z2956 121),(R Z7118 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4477,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,Z5271,Z1212,Z1212⟩,⟨Z2280,(R Z5833 u117 117),Z2280,Z2280⟩,⟨Z3319,Z7813,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z582 76),(R Z4923 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 Z1504 62),Z5478,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2506 u104 104),Z6176,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3530⟩,⟨⟨(R u76 Z790 76),Z5027,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u99 Z1793 99),(R (R Z5581 u93 93) u117 117),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2731,(R Z6565 u28 28),Z2731,Z2731⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4332,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1087,(R (R (R Z5174 u48 48) u84 84) u117 117),Z1087,Z1087⟩,⟨Z2136,(R Z5761 u48 48),Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z7341,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4583,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5295 u48 48),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2310,(R (R Z5863 u115 115) u117 117),Z2310,Z2310⟩,Z3376⟩,⟨⟨Z599,(R Z4959 u48 48),Z599,Z599⟩,⟨(R u31 Z1608 31),(R Z5503 u117 117),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2590,(R Z6256 u28 28),Z2590,Z2590⟩,Z3616⟩,⟨⟨(R u65 Z845 65),(R (R Z5059 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1837 40),(R Z5613 u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u126 Z2809 126),Z6773,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3859⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4372 u93 93),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1126 u94 94),Z5216,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,(R Z5780 u115 115),Z2189,Z2189⟩,⟨(R Z3118 u122 122),Z7582,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4675 u115 115),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u31 Z1358 31),(R Z5425 u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u126 Z2377 126),Z5968,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3425⟩,⟨⟨Z654,(R Z4977 u93 93),Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5526 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z6356,Z2667,Z2667⟩,Z3694⟩,⟨⟨Z917,(R Z5100 u84 84),Z917,Z917⟩,⟨Z1897,(R (R Z5633 u48 48) u115 115),Z1897,Z1897⟩,⟨(R u63 Z2842 63),Z6884,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4140 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z980,(R Z5125 u84 84),Z980,Z980⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5669,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2928 u104 104),(R Z6972 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u102 Z292 102),Z4432,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1177 u95 95),Z5241,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2267 u12 12) u48 48),Z5814,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z7732,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4904 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1430 76),(R Z5450 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2452 u127 127),Z6092,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3503⟩,⟨⟨(R u71 Z740 71),Z5012,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,(R (R Z5566 u48 48) u93 93),Z1746,Z1746⟩,⟨Z2703,Z6488,Z2703,Z2703⟩,Z3757⟩⟩,⟨⟨⟨Z35,Z4196,Z35,Z35⟩,⟨(R Z1072 u117 117),(R Z5157 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),(R (R Z5698 u115 115) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),(R Z7192 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4496 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R Z5278 u48 48),Z1228,Z1228⟩,⟨(R u76 Z2284 76),(R Z5840 u48 48),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3328,Z7852,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z586 76),(R Z4930 u48 48),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 Z1516 62),(R Z5483 u115 115),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u57 Z2518 57),Z6192,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩,⟨⟨(R u76 Z797 76),(R Z5032 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u115 115),Z5589,(R (R u99 (R Z1814 u67 67) 99) u115 115),(R (R u99 (R Z1814 u67 67) 99) u115 115)⟩,⟨(R Z2740 u61 61),Z6660,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4343 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1098,(R Z5180 u84 84),Z1098,Z1098⟩,⟨Z2154,Z5765,Z2154,Z2154⟩,⟨(R u57 Z3032 57),Z7371,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4608 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1316 90),(R (R Z5303 u115 115) u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2321 u61 61),Z5874,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3384⟩,⟨⟨(R Z620 u15 15),Z4963,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1652,(R Z5512 u93 93),Z1652,Z1652⟩,⟨(R Z2608 u122 122),Z6288,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3632⟩,⟨⟨(R u65 Z853 65),(R (R Z5066 u48 48) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1848 99),(R Z5618 u48 48),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u126 Z2816 126),Z6827,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩⟩,⟨⟨⟨Z194,(R Z4392 u93 93),Z194,Z194⟩,⟨(R u7 Z1132 7),Z5220,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 Z2217 99),Z5786,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3123 u122 122),(R Z7593 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z479 76),Z4684,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1370,(R Z5429 u93 93),Z1370,Z1370⟩,⟨(R u126 Z2386 126),Z5984,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3441⟩,⟨⟨Z663,Z4983,Z663,Z663⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5530 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2671,Z6392,Z2671,Z2671⟩,Z3710⟩,⟨⟨Z926,(R (R Z5107 u84 84) u93 93),Z926,Z926⟩,⟨(R Z1923 u117 117),(R Z5638 u115 115),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6888,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4167 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z5132 u84 84),Z989,Z989⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5677,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2939 57),Z6980,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u15 15),(R Z4451 u115 115),(R (R (R u7 Z317 7) u8 8) u15 15),(R (R (R u7 Z317 7) u8 8) u15 15)⟩,⟨Z1195,Z5245,Z1195,Z1195⟩,⟨(R u76 Z2272 76),(R Z5820 u48 48),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3302 126),(R Z7757 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4909 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),Z5465,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2487,Z6112,Z2487,Z2487⟩,Z3512⟩,⟨⟨(R Z754 u95 95),(R Z5016 u115 115),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1753,(R (R Z5570 u48 48) u93 93),Z1753,Z1753⟩,⟨(R (R Z2714 u84 84) u115 115),Z6512,(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4235 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R (R Z5165 u48 48) u84 84),Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R Z5703 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7238 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z4555,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1233 u84 84),Z5282,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2288 76),(R (R Z5847 u48 48) u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3352⟩,⟨⟨(R u76 Z590 76),Z4934,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5488 u48 48),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u121 Z2542 121),Z6228,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3589⟩,⟨⟨(R u76 Z803 76),(R (R Z5037 u48 48) u115 115),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1818,(R Z5594 u117 117),Z1818,Z1818⟩,⟨(R Z2745 u61 61),Z6692,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3828⟩⟩,⟨⟨⟨Z87,(R Z4351 u115 115),Z87,Z87⟩,⟨Z1102,(R Z5190 u84 84),Z1102,Z1102⟩,⟨Z2162,(R (R Z5770 u48 48) u117 117),Z2162,Z2162⟩,⟨(R u121 Z3048 121),(R Z7491 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4628,Z440,Z440⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5308 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2344,Z5910,Z2344,Z2344⟩,Z3390⟩,⟨⟨Z632,(R Z4969 u93 93),Z632,Z632⟩,⟨(R (R Z1656 u94 94) u95 95),(R (R Z5516 u93 93) u115 115),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2620,Z6304,Z2620,Z2620⟩,Z3641⟩,⟨⟨(R u90 Z895 90),(R Z5089 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1859,Z5622,Z1859,Z1859⟩,⟨(R u63 Z2827 63),(R Z6844 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5227 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 Z2224 99),(R Z5796 u48 48),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u62 Z3191 62),(R Z7633 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4696 u115 115) u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1387,Z5435,Z1387,Z1387⟩,⟨(R u126 Z2393 126),Z6020,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3447⟩,⟨⟨Z677,(R Z4987 u117 117),Z677,Z677⟩,⟨Z1720,(R Z5545 u93 93),Z1720,Z1720⟩,⟨Z2675,Z6408,Z2675,Z2675⟩,Z3725⟩,⟨⟨Z942,(R (R (R Z5111 u84 84) u93 93) u117 117),Z942,Z942⟩,⟨(R u102 Z1960 102),(R (R Z5643 u115 115) u117 117),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u40 Z2884 40),Z6893,(R u40 Z2884 40),(R u40 Z2884 40)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4175 u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z996 u28 28),(R Z5136 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5687 u48 48),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2947 57),(R Z7058 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4459,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u8 8),Z5255,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2276,Z5825,Z2276,Z2276⟩,⟨(R u126 Z3306 126),(R Z7766 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4915 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u31 Z1458 31),Z5470,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R Z2502 u104 104),Z6148,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3522⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u48 48),Z5021,(R (R (R Z782 u8 8) u15 15) u48 48),(R (R (R Z782 u8 8) u15 15) u48 48)⟩,⟨(R u102 Z1757 102),(R Z5575 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2718 u84 84),(R Z6548 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4247,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1080,(R Z5169 u84 84),Z1080,Z1080⟩,⟨(R u121 Z2123 121),Z5755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,(R Z7256 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R Z4571 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),Z5289,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2299,(R Z5855 u115 115),Z2299,Z2299⟩,Z3359⟩,⟨⟨(R u76 Z595 76),Z4954,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5492 u48 48),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2582,Z6244,Z2582,Z2582⟩,Z3609⟩,⟨⟨(R u1 Z817 1),(R Z5043 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z5609,Z1833,Z1833⟩,⟨(R u62 Z2781 62),Z6708,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3835⟩⟩,⟨⟨⟨Z141,Z4360,Z141,Z141⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨(R Z2185 u122 122),(R Z5775 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7529 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4655 u48 48) u115 115),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,(R Z5421 u93 93),Z1341,Z1341⟩,⟨Z2348,Z5950,Z2348,Z2348⟩,Z3417⟩,⟨⟨(R Z650 u93 93),(R Z4973 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1668 1),(R Z5522 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2635,Z6340,Z2635,Z2635⟩,Z3689⟩,⟨⟨(R u90 Z908 90),(R (R Z5095 u48 48) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1885,(R Z5628 u117 117),Z1885,Z1885⟩,⟨(R u63 Z2833 63),Z6861,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4405 u93 93) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2235 99),(R Z5800 u48 48),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3195 126),Z7665,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4704 u115 115),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1391,(R Z5439 u117 117),Z1391,Z1391⟩,⟨(R (R Z2423 u15 15) u48 48),Z6036,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3470⟩,⟨⟨Z689,Z4993,Z689,Z689⟩,⟨(R Z1734 u38 38),(R Z5553 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2679,Z6440,Z2679,Z2679⟩,Z3732⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u115 115),(R Z5117 u84 84),(R (R (R Z967 u67 67) u84 84) u115 115),(R (R (R Z967 u67 67) u84 84) u115 115)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5648 u117 117),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u40 Z2897 40),Z6899,(R u40 Z2897 40),(R u40 Z2897 40)⟩,(R Z4103 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31784 ok31784)
