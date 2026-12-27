import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s39786 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228217940) (lf 111063023091786) (lf 90117)) (node (lf 103915728511141) (lf 9150422830154240180278) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832672909) (lf 1130485979774369812) (lf 14832672909) (lf 14832672909)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 125357211287559) (lf 221195) (lf 221195)) (node (lf 105015777091763) (lf 8634031091878768312378) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151126) (lf 134702523777060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1148555359906676926) (lf 7453178241490100633620) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 47832446984211) (lf 12214517814) (lf 47832446984211) (lf 47832446984211)) (node (lf 140200686117047) (lf 9150539933640156676168) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859683) (lf 138003608961118) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 8191246163922941165590) (lf 3506485) (lf 3506485))) (node (node (lf 1026915284114751620) (lf 7379517379178834346028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 9371999951612480929882) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288167125515646877738) (lf 693629114774667272) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359079) (lf 828759099599880230) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204359) (lf 15704612970) (lf 8560181070686570725444) (lf 1204359)) (node (lf 7449468971) (lf 9371846809433940754486) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 137998642053140) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 7969660049559096819724) (lf 17114800375) (lf 17114800375))) (node (node (lf 1216014783430606854) (lf 1053958870097805396) (lf 1216014783430606854) (lf 1216014783430606854)) (node (lf 9076626847213796245654) (lf 9150611983537613340730) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354006204616) (lf 1130531060825522212) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260681) (lf 6272640663966070390804) (lf 3260681) (lf 3260681))) (node (node (lf 120409073901723) (lf 139650460008506) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691421881) (lf 1053952271081848904) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134568226422340206628) (lf 134703462613062) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3350935) (lf 972878684917268506) (lf 3350935) (lf 3350935))) (node (node (lf 7046750245) (lf 954868685662224428) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874311) (lf 1103472077786349576) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324327) (lf 7305658325498614562824) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391859) (lf 7453376409769309945894) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 837769590141796363) (lf 8781623065464292442182) (lf 4630618117)) (node (lf 167129056133164) (lf 8634058111277509328950) (lf 167129056133164) (lf 167129056133164)) (node (lf 5839151123) (lf 1130507970141470742) (lf 5839151123) (lf 5839151123)) (node (lf 1121530463204868280) (lf 828752500785184780) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 9731940489) (lf 1053962166686400523) (lf 9731940489) (lf 9731940489)) (node (lf 105016045559979) (lf 981901279884951636) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733373595) (lf 1130525563401519142) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 8560081965106489327636) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 136352864600136) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1026937270118940756) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 1103503968992739416) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 8560036937906308562980) (lf 3178833) (lf 3178833))) (node (node (lf 90068884478223274941366282) (lf 8412670155297269645356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 1130522262853320712) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696787118) (lf 8560081958509419560968) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3416479) (lf 855785096081817648) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 102263910219834) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 1026926280639807546) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 1130507970409906202) (lf 119311307530389) (lf 119311307530389)) (node (lf 1810621) (lf 891789697402585100) (lf 1810621) (lf 1810621))) (node (node (lf 12013723795) (lf 100067101294636) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 1144034165005467738) (lf 12953559213) (lf 12953559213)) (node (lf 8523604047) (lf 1130512369932877872) (lf 8523604047) (lf 8523604047)) (node (lf 3195179) (lf 999880487445594132) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 14630568026) (lf 15235080355) (lf 15235080355)) (node (lf 125907571876035) (lf 1053967664244621398) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032777) (lf 7305577260705321746440) (lf 8121032777) (lf 8121032777)) (node (lf 3490139) (lf 7305793448880598712356) (lf 3490139) (lf 3490139))) (node (node (lf 1417261) (lf 8634103141776224976940) (lf 1417261) (lf 1417261)) (node (lf 12175256455500754599946) (lf 1130496974353940492) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 7453367386077380771848) (lf 679987) (lf 679987)) (node (lf 11543830572) (lf 972881985465417790) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 286731) (lf 14630838362) (lf 127555697705040) (lf 286731)) (node (lf 846773498580123812) (lf 105565330784310) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120959836651660) (lf 1103473178103300116) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007253) (lf 5534689831825006821388) (lf 2007253) (lf 2007253))) (node (node (lf 1269899) (lf 12886040678) (lf 1269899) (lf 1269899)) (node (lf 135802505339063) (lf 1026922976333447226) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882133) (lf 1103489671851704356) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 8781343814799604269076) (lf 3252619) (lf 3252619))) (node (node (lf 10256777044238822162438) (lf 128655075131446) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015911309471) (lf 109958008586312) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772459235) (lf 1130512370872401982) (lf 15772459235) (lf 15772459235)) (node (lf 3424567) (lf 6125057707475405668378) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 819749697026965548) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1144039658134224996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 828752500516749320) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359083) (lf 855785095410728998) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335435) (lf 17046757502) (lf 999906875724660804) (lf 1335435)) (node (lf 11879702699) (lf 954863183406465078) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 999880489391865876) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 5682272791614206427148) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 1144030862645379156) (lf 1433745) (lf 1433745)) (node (lf 12886417590) (lf 1144016568390041658) (lf 12886417590) (lf 12886417590)) (node (lf 52232909905995) (lf 1103478676869480486) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 7305658332095684329492) (lf 3244301) (lf 3244301))) (node (node (lf 981886983952621706) (lf 14631305306) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 869299194305118384) (lf 9371999941716876279880) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474425541) (lf 1103509465343000646) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227973) (lf 8560181047596826542106) (lf 3227973) (lf 3227973))) (node (node (lf 3288637449) (lf 105564659826732) (lf 3288637449) (lf 3288637449)) (node (lf 57729259986953) (lf 1130496974085505032) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438291535) (lf 8191102041038283653128) (lf 69826438291535) (lf 69826438291535)) (node (lf 3252619) (lf 8560181054193896308774) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 981884783385329718) (lf 1044946171204337738) (lf 10000343173)) (node (lf 106114751766673) (lf 8634103147273783115830) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 137998776270870) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 6272640659568023879692) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 1117018061242564708) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 1117009268706312276) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 138001058709546) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326235) (lf 972878684514615316) (lf 3326235) (lf 3326235))) (node (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1053958868151615572) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 1130534363252768862) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375445) (lf 7453277329477995986980) (lf 3375445) (lf 3375445))) (node (node (lf 102816082665643) (lf 9371900847131911159852) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147913) (lf 1130531058946473992) (lf 128106595147913) (lf 128106595147913)) (node (lf 1949872) (lf 909828288926007304) (lf 1949872) (lf 1949872)) (node (lf 3539325) (lf 7305793455477668479024) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1237127) (lf 1026922976333217803) (lf 1237127) (lf 1237127)) (node (lf 837769598262853778) (lf 1144019870951653434) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 1130514567479771162) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975096895) (lf 8560262104693537964044) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 7748434236364146507923) (lf 116559775957036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705583) (lf 1144039662563606628) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612319) (lf 1103503966308384816) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326251) (lf 8560262109091584475156) (lf 3326251) (lf 3326251))) (node (node (lf 1351717) (lf 15301656676) (lf 1351717) (lf 1351717)) (node (lf 14295834821) (lf 139646433280086) (lf 14295834821) (lf 14295834821)) (node (lf 16712016073) (lf 8559955857719852957704) (lf 16712016073) (lf 16712016073)) (node (lf 3318163) (lf 891802891542118436) (lf 3318163) (lf 3318163))) (node (node (lf 59926403964965) (lf 1144008871808647212) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198019) (lf 1103486371706159116) (lf 13893198019) (lf 13893198019)) (node (lf 2007267) (lf 8560172030501967134728) (lf 2007267) (lf 2007267)) (node (lf 12214951990) (lf 891820490707484740) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 548899) (lf 15301640203) (lf 1044957171689521246) (lf 548899)) (node (lf 846773498580074636) (lf 1053947878135644214) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 138001058529300) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 6272559594774731063308) (lf 8121147479) (lf 8121147479))) (node (node (lf 1206988890263601156) (lf 1117002667811340360) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 100617327796375) (lf 1144016568389910586) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 1130514568150859812) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 7010501419716539875348) (lf 3350935) (lf 3350935))) (node (node (lf 100065692762246) (lf 109963645616186) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200551833775) (lf 8412697192288196706376) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442787) (lf 1130531062570352702) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 828753601236353050) (lf 3440955) (lf 3440955))) (node (node (lf 88859811120685952352403462) (lf 864793394579718188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263121064070) (lf 1144050653250650214) (lf 113263121064070) (lf 113263121064070)) (node (lf 1126030764498567338) (lf 7969732104954111623176) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3539307) (lf 101166210482214) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597603) (lf 954857684640038919) (lf 8560199086184591867974) (lf 1597603)) (node (lf 11745452199) (lf 981884780365398070) (lf 11745452199) (lf 11745452199)) (node (lf 5436465225) (lf 1130534358286712852) (lf 5436465225) (lf 5436465225)) (node (lf 206716307046488) (lf 828747003226963980) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695883) (lf 128651921014870) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 109964048384072) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844703002650) (lf 1130507971215212582) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244303) (lf 8191102047635353419796) (lf 3244303) (lf 3244303))) (node (node (lf 221197) (lf 16644571256) (lf 221197) (lf 221197)) (node (lf 106115490054320) (lf 1053958868151484500) (lf 106115490054320) (lf 106115490054320)) (node (lf 1099005867797004484) (lf 1130531063375659082) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3260743) (lf 6272640672762163413028) (lf 3260743) (lf 3260743))) (node (node (lf 1333122667527847972) (lf 7822320301741961707564) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57730333745221) (lf 138001058430984) (lf 57730333745221) (lf 57730333745221)) (node (lf 110621361574202983892762670) (lf 7305676339897124077576) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3449251) (lf 8191327237512327004198) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 1053942377691824182) (lf 1044957166320730192) (lf 11074117765)) (node (lf 864788446912544912) (lf 1116992771199909942) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 1130531059885998102) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 7305658327697637818380) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 139646433280011) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 12885737558) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1130514568553513002) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 7305793440084505690132) (lf 3490077) (lf 3490077))) (node (node (lf 3422871587) (lf 139652204838996) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 9371999948313946046548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 828739306377019400) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490133) (lf 891813892295540772) (lf 3490133) (lf 3490133))) (node (node (lf 129205167038635) (lf 1116987273641639980) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906121) (lf 1103464381473275916) (lf 128107668906121) (lf 128107668906121)) (node (lf 974947) (lf 1044936277747367944) (lf 974947) (lf 974947)) (node (lf 3441023) (lf 7969885249331675054128) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1188989884648439812) (lf 1053944576446644282) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 20669825044) (lf 8412616119798322495546) (lf 20669825044) (lf 20669825044)) (node (lf 9003002017000365523092) (lf 1130531060154433562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 7305586274501646270484) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 696341) (lf 11543560236) (lf 696341) (lf 696341)) (node (lf 1432213954964668462) (lf 1117021363334217834) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1144036915530023070) (lf 138001461477438) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457325) (lf 828752501456273430) (lf 3457325) (lf 3457325))) (node (node (lf 6778363941) (lf 15704342630) (lf 6778363941) (lf 6778363941)) (node (lf 125907571875973) (lf 1026940568653824090) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030211084363) (lf 828744803935240200) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490145) (lf 972867685371740196) (lf 3490145) (lf 3490145))) (node (node (lf 11068532857727317475340) (lf 864793395250806838) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15772246211) (lf 1130512367516958732) (lf 15772246211) (lf 15772246211)) (node (lf 2023651) (lf 8191246156226359771144) (lf 2023651) (lf 2023651)) (node (lf 12483387450) (lf 999906881764573252) (lf 12483387450) (lf 12483387450))))) (node (node (node (node (lf 1204357) (lf 1138790) (lf 7969885257028256448574) (lf 1204357)) (node (lf 4228259887) (lf 8043681236124437119030) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1130512368053829652) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 7231790286609372577804) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 1144024265844047944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135801968320663) (lf 9150566947541339553850) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026697) (lf 1103503965503078436) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 7969732111551181389844) (lf 3383707) (lf 3383707))) (node (node (lf 3959644179) (lf 125356808634426) (lf 3959644179) (lf 3959644179)) (node (lf 9371810785588751548574) (lf 9371927884122838220872) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 59930430971973) (lf 1130525565414785092) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244351) (lf 7305703371390492999706) (lf 3244351) (lf 3244351))) (node (node (lf 100067236438150) (lf 8633913990591875072044) (lf 100067236438150) (lf 100067236438150)) (node (lf 48933166964805) (lf 1103463281693196296) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 6494001586253917896712) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 1071957877524906022) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483101701) (lf 1116987274648551468) (lf 1044943972181082182) (lf 2483101701)) (node (lf 16040452263) (lf 1116992771199778870) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1130496975025029142) (lf 6107603027) (lf 6107603027)) (node (lf 136904835801273) (lf 7453178237092054122508) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1433759) (lf 139647037456470) (lf 1433759) (lf 1433759)) (node (lf 34638576050203) (lf 1053952276853243976) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350227) (lf 1130514568285077542) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162391) (lf 828759098391920660) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 119860189937736) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 981901273845153876) (lf 5033746499) (lf 5033746499)) (node (lf 57731273482311) (lf 138003608223824) (lf 57731273482311) (lf 57731273482311)) (node (lf 3195211) (lf 7453232293481722200100) (lf 3195211) (lf 3195211))) (node (node (lf 58827831877675) (lf 9150485875051465343020) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 1130512367248523272) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718415) (lf 7305703361494888349704) (lf 17114718415) (lf 17114718415)) (node (lf 3187075) (lf 7453367404769078444074) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 105565599653946) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 900825491073204282) (lf 417827) (lf 417827)) (node (lf 1531270608053633044) (lf 1130496975293464602) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056413) (lf 828759097855049740) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 1144042957273284714) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 1026940574693621850) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7969885233938512265236) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 15704342614) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 1053962166686400598) (lf 55531042021381) (lf 55531042021381)) (node (lf 7047274569) (lf 6124985639985762959368) (lf 7047274569) (lf 7047274569)) (node (lf 3490135) (lf 1044936279626416164) (lf 3490135) (lf 3490135))) (node (node (lf 8633859947400709554314) (lf 8634058105779951190060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 1103472078054785036) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1007699) (lf 855758701360300040) (lf 1007699) (lf 1007699)) (node (lf 1105931) (lf 8191327243009885143088) (lf 1105931) (lf 1105931)))) (node (node (node (lf 109960827576454) (lf 1116994971498381370) (lf 109960827576454) (lf 109960827576454)) (node (lf 65425170161703) (lf 9371846811632964010042) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106488855) (lf 1103475378200330276) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773386943) (lf 6272586620770541846548) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 116558232961156) (lf 102266795671606) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691405471) (lf 8043735289215570313288) (lf 106115691405471) (lf 106115691405471)) (node (lf 778329) (lf 138002266783818) (lf 778329) (lf 778329)) (node (lf 3375413) (lf 7305703369191469744150) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 139653681234026) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 1053962166686498906) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 6125012661583527231496) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 8560262117887677497380) (lf 3424613) (lf 3424613))) (node (node (lf 97318390292621) (lf 8043618185729653817398) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 1103503963892465676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056403) (lf 8560199052099731406856) (lf 2056403) (lf 2056403)) (node (lf 13422878792) (lf 972886383511928902) (lf 13422878792) (lf 13422878792)))))) (node (node (node (node (node (lf 155653) (lf 1106006) (lf 999910180299456586) (lf 155653)) (node (lf 97318390243469) (lf 9371783759039157452854) (lf 97318390243469) (lf 97318390243469)) (node (lf 14765605060) (lf 1130488178797658132) (lf 14765605060) (lf 14765605060)) (node (lf 9224480056518695862450) (lf 8560262102494514708488) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 352267) (lf 125357211574372) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 9150539925943575281722) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 101166076616740) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 693635711844433940) (lf 3187075) (lf 3187075))) (node (node (lf 1252030384766599174) (lf 119858981978166) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 140200686117039) (lf 9371900862525073948744) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 134705745166440) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 972859988790345750) (lf 3522869) (lf 3522869))) (node (node (lf 125355399856260) (lf 7822239236948668891180) (lf 125355399856260) (lf 125355399856260)) (node (lf 98530627489893313900199942) (lf 9372063002007264231514) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176132714901618730) (lf 8559982879317617229832) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408231) (lf 7305703377987562766374) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335431) (lf 16644104312) (lf 909834882237677636) (lf 1335431)) (node (lf 4228243495) (lf 954863182332723254) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1103500665894404116) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 8191020978444014092300) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187979) (lf 1053958868151468043) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 9371972912422530613306) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16644776136) (lf 1103512761596231716) (lf 16644776136) (lf 16644776136)) (node (lf 3326217) (lf 6494001592850987663380) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 13423345736) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421873) (lf 1117002666804559944) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134550210374361710628) (lf 138001997496390) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3547567) (lf 7305793443383040573466) (lf 3547567) (lf 3547567))) (node (node (lf 3288653833) (lf 105564659695660) (lf 3288653833) (lf 3288653833)) (node (lf 44535120453641) (lf 1130493675550572552) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833871) (lf 7453232278088559411208) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424627) (lf 891803991053746214) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 954863182198259723) (lf 8560289158177139441734) (lf 2483200005)) (node (lf 106114751783085) (lf 9150566945342316298294) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586627) (lf 1130511268676403222) (lf 6107586627) (lf 6107586627)) (node (lf 2056315) (lf 7305649320498383061004) (lf 2056315) (lf 2056315))) (node (node (lf 11879456909) (lf 1053962168901124186) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559963) (lf 1026937276158738516) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066955) (lf 1103509463195516966) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 855785094202769428) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 139651399532616) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 8634103163766457532500) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1044953869060997208) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 828755800930730020) (lf 3211601) (lf 3211601))) (node (node (lf 90068884532267570048622602) (lf 954857685848326188) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 110514274869385) (lf 1103503963624030216) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927409) (lf 855785093397463048) (lf 16040927409) (lf 16040927409)) (node (lf 3441021) (lf 891813893100847152) (lf 3441021) (lf 3441021)))) (node (node (node (lf 319495) (lf 981886982408585274) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 105565599350842) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1130511268944838682) (lf 117112149942421) (lf 117112149942421)) (node (lf 137455329837244) (lf 8560181039900245147660) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 14161207443) (lf 102266124582956) (lf 14161207443) (lf 14161207443)) (node (lf 105565801365676) (lf 125357211304036) (lf 105565801365676) (lf 105565801365676)) (node (lf 69825364451415) (lf 1130514568956166192) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 1044916484390387732) (lf 3244331) (lf 3244331))) (node (node (lf 12013887651) (lf 128657491050586) (lf 12013887651) (lf 12013887651)) (node (lf 14295802051) (lf 1117018059967332438) (lf 14295802051) (lf 14295802051)) (node (lf 16712016101) (lf 666607517010395144) (lf 16712016101) (lf 16712016101)) (node (lf 3539291) (lf 882795692287361060) (lf 3539291) (lf 3539291))) (node (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328513094792527882) (lf 1130500272888872972) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13651140118577370775602) (lf 882780299124572168) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 11543085067) (lf 999903583229689918) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548875) (lf 14630469643) (lf 999917876880851032) (lf 548875)) (node (lf 792728653582860428) (lf 981890284097585206) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14765555852) (lf 1130496974890811412) (lf 14765555852) (lf 14765555852)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543))) (node (node (lf 1400971) (lf 128655746457706) (lf 1400971) (lf 1400971)) (node (lf 101717107859607) (lf 102261427191866) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 1130511269615927332) (lf 5973401673) (lf 5973401673)) (node (lf 3260675) (lf 6125057704176870785044) (lf 3260675) (lf 3260675))) (node (node (lf 100615985488019) (lf 136351656640566) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200551866551) (lf 1053952271081717832) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789635) (lf 1130514569895690302) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 6493992588950267789338) (lf 3522871) (lf 3522871))) (node (node (lf 6912532515) (lf 8633895976193365557292) (lf 6912532515) (lf 6912532515)) (node (lf 927851487757353094) (lf 9150639028225121796196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207851638955) (lf 7305649318299359805448) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391851) (lf 882806693175001126) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597579) (lf 17046790270) (lf 1044942872669454404) (lf 1597579)) (node (lf 11879702695) (lf 8634031089679745056822) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1130525562193559572) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264484952) (lf 6051225687487578062860) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695889) (lf 119855827861590) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 9150639005135377612858) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 1130500274633703462) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 7453232284685629177876) (lf 3326221) (lf 3326221))) (node (node (lf 981886983751221386) (lf 15302393956) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115624304824) (lf 9372062992111659581512) (lf 106115624304824) (lf 106115624304824)) (node (lf 128108474425509) (lf 1130534361642156102) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 1044919782925271066) (lf 3162439) (lf 3162439))) (node (node (lf 7046832165) (lf 1053947877464555564) (lf 7046832165) (lf 7046832165)) (node (lf 48933703852101) (lf 1103478674856214536) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503516619794991923246) (lf 8560036922513145774088) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 8781559997477323096102) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074084997) (lf 100064618659894) (lf 8560262138778398425162) (lf 11074084997)) (node (lf 12953460909) (lf 9150611981338590085174) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 1103500666028621846) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 6494001588452941152268) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 1144039658738401380) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 1144030866470584404) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675162) (lf 1130507971483648042) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375389) (lf 999900282278887444) (lf 3375389) (lf 3375389))) (node (node (lf 2885984291) (lf 14227914836) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 1117009263874326612) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563297027211302) (lf 1130534363923857512) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391829) (lf 7969786163542802956324) (lf 3391829) (lf 3391829))) (node (node (lf 129204361732267) (lf 1026915279752052780) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107668906181) (lf 1130534357481406472) (lf 128107668906181) (lf 128107668906181)) (node (lf 15973810352) (lf 101164197216264) (lf 15973810352) (lf 15973810352)) (node (lf 3359103) (lf 882802289357127728) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1368199) (lf 102263641915450) (lf 1368199) (lf 1368199)) (node (lf 20669939748) (lf 7822320309438543102010) (lf 20669939748) (lf 20669939748)) (node (lf 9003002018649834406084) (lf 137999044706330) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 8560289126291302236172) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 11543429164) (lf 1220629) (lf 1220629)) (node (lf 69823216672815) (lf 128655746220134) (lf 69823216672815) (lf 69823216672815)) (node (lf 139652943790286) (lf 1130525564072607792) (lf 139652943790286) (lf 139652943790286)) (node (lf 3375405) (lf 6125012669280108625942) (lf 3375405) (lf 3375405))) (node (node (lf 303139) (lf 128658162139236) (lf 303139) (lf 303139)) (node (lf 15369576645) (lf 1117021358502264918) (lf 15369576645) (lf 15369576645)) (node (lf 136355080077512) (lf 6051207670890045292552) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375457) (lf 7969885242734605287460) (lf 3375457) (lf 3375457))) (node (node (lf 26941055082509) (lf 9150638997438796218412) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 1130507969470382092) (lf 14698537163) (lf 14698537163)) (node (lf 2007251) (lf 7453376393276635529224) (lf 2007251) (lf 2007251)) (node (lf 12482723847) (lf 909834889216999492) (lf 12482723847) (lf 12482723847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301959780) (lf 1071978769453793374) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1116998272918945846) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1103486372243030036) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 6493920523659648335884) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940485) (lf 1117002666804314123) (lf 9731940485) (lf 9731940485)) (node (lf 105015642742935) (lf 8412697184591615311930) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 134701180911652) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 7231862348601457147924) (lf 3449251) (lf 3449251))) (node (node (lf 100066162565254) (lf 116560715481146) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200551833759) (lf 981894676775387208) (lf 140200551833759) (lf 140200551833759)) (node (lf 1053967672365564066) (lf 1130534361105285182) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3473723) (lf 7305658335394219212826) (lf 3473723) (lf 3473723))) (node (node (lf 819750800901554310) (lf 7379535393577343860780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263053914246) (lf 9372063010803357253738) (lf 113263053914246) (lf 113263053914246)) (node (lf 1126029114627145898) (lf 8191093033839028895752) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3195245) (lf 972878685722574886) (lf 3195245) (lf 3195245)))) (node (node (node (lf 7158066364012550996100) (lf 954857684640038923) (lf 8781560015069509140550) (lf 7158066364012550996100)) (node (lf 12819226795) (lf 1026920777310191670) (lf 12819226795) (lf 12819226795)) (node (lf 184723389923400) (lf 1130488178931875862) (lf 184723389923400) (lf 184723389923400)) (node (lf 136905775456473) (lf 7010456379322219577356) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1302663) (lf 136348502523990) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 981894682815184968) (lf 1531963) (lf 1531963)) (node (lf 12765696389844702937114) (lf 1130511269750145062) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260687) (lf 8560036929110215540756) (lf 3260687) (lf 3260687))) (node (node (lf 1812111373) (lf 17047224446) (lf 1812111373) (lf 1812111373)) (node (lf 1597507) (lf 1117009263874195540) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004452) (lf 1130534361910591562) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293511) (lf 6494001601647080685604) (lf 3293511) (lf 3293511))) (node (node (lf 1333122666856742920) (lf 900814489246040108) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 48933166948361) (lf 1130507969201946632) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718443) (lf 7453250292487068925960) (lf 17114718443) (lf 17114718443)) (node (lf 3473785) (lf 8560262118987189125158) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221601413) (lf 1116992772475125814) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1144014369366786102) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1130534358420930582) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 7453232280287582666764) (lf 2056379) (lf 2056379))) (node (node (lf 3422773267) (lf 139647305891942) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150620029098) (lf 128655746220118) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 138000118448170) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 882786896194338836) (lf 3522845) (lf 3522845))) (node (node (lf 6644097059) (lf 14630469718) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 9372062998708729348180) (lf 1613893) (lf 1613893)) (node (lf 7047274597) (lf 7305541231908302716936) (lf 7047274597) (lf 7047274597)) (node (lf 3539285) (lf 101166076264484) (lf 3539285) (lf 3539285))) (node (node (lf 129205167055019) (lf 1144008871808516140) (lf 129205167055019) (lf 129205167055019)) (node (lf 1044953874296258756) (lf 1130485979237498892) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 974931) (lf 1071957875511640072) (lf 974931) (lf 974931)) (node (lf 3473791) (lf 8191246178216592326704) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79174032212100) (lf 1053944574500093963) (lf 79174032212100) (lf 79174032212100)) (node (lf 1499191) (lf 900822186901176378) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 1130534358689366042) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310388959) (lf 8191029990041315360788) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10000416900) (lf 128654404042796) (lf 10000416900) (lf 10000416900)) (node (lf 11732696719070832541742) (lf 1144042961098489962) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 139652943691934) (lf 134703329247300) (lf 139652943691934) (lf 139652943691934)) (node (lf 3522861) (lf 6494001593950499291158) (lf 3522861) (lf 3522861))) (node (node (lf 827429) (lf 16643981414) (lf 827429) (lf 827429)) (node (lf 15369674949) (lf 8634103167064992415834) (lf 15369674949) (lf 15369674949)) (node (lf 61030211084331) (lf 7453160220494521352200) (lf 61030211084331) (lf 61030211084331)) (node (lf 3514795) (lf 999889283538616356) (lf 3514795) (lf 3514795))) (node (node (lf 11068532859376786243596) (lf 7379535399074901999670) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15772377291) (lf 1130514566540247052) (lf 15772377291) (lf 15772377291)) (node (lf 2023635) (lf 8560181037701221892104) (lf 2023635) (lf 2023635)) (node (lf 1572999) (lf 1044942878038360132) (lf 1572999) (lf 1572999))))) (node (node (node (node (lf 1335429) (lf 15704342535) (lf 972881979022901310) (lf 1335429)) (node (lf 7449485359) (lf 8412616117599299239990) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1130514567077117972) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 7305577262904345001996) (lf 7986798679) (lf 7986798679))) (node (node (lf 385035) (lf 116557292945492) (lf 385035) (lf 385035)) (node (lf 7010591510958326464662) (lf 9371927876426256826426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006204616) (lf 1130525563267301412) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178761) (lf 8191093040436098662420) (lf 3178761) (lf 3178761))) (node (node (lf 6107127827) (lf 12483084346) (lf 6107127827) (lf 6107127827)) (node (lf 9371810785588751483038) (lf 1026930673049174088) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930430971941) (lf 1103509465208782916) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277119) (lf 882806692369694746) (lf 3277119) (lf 3277119))) (node (node (lf 819750800901554310) (lf 9150422824656682041388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 1130484879457419272) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693613) (lf 828753600028393480) (lf 7315693613) (lf 7315693613)) (node (lf 3342703) (lf 7305793449980110340134) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630585349) (lf 1116987273641295883) (lf 1071965570347958342) (lf 4630585349)) (node (lf 16040583343) (lf 1144014369366655030) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 1130500273559961622) (lf 5704933395) (lf 5704933395)) (node (lf 1121531563521933528) (lf 693631313797922828) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1695903) (lf 1026940568519524363) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957909034) (lf 1117002671636545608) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350219) (lf 137999850012710) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211543) (lf 792714903646765076) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 125357748158536) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 8634058127770183745620) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616135) (lf 134705744511056) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 747687703466000420) (lf 3244363) (lf 3244363))) (node (node (lf 58827831894059) (lf 9371846803936382615596) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874249) (lf 1130514566271811592) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718383) (lf 7453277314084833198088) (lf 17114718383) (lf 17114718383)) (node (lf 3219847) (lf 909820588586516522) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 900822189384204346) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 417811) (lf 954868686601748538) (lf 417811) (lf 417811)) (node (lf 1531272257522401300) (lf 1130500273828397082) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056381) (lf 7305703363693911605260) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 1144042957541720170) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 119859653165146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087639) (lf 138001058758704) (lf 6376087639) (lf 6376087639)) (node (lf 3408169) (lf 8191246162823429537812) (lf 3408169) (lf 3408169))) (node (node (lf 15235063971) (lf 16643981398) (lf 15235063971) (lf 15235063971)) (node (lf 11953868501719538221060) (lf 1117012562409111638) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500738633) (lf 6493920521460625080328) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 1071957877390688292) (lf 3359067) (lf 3359067))) (node (node (lf 8633913991695816810634) (lf 9150566939844758159404) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1044953874296242312) (lf 1130493675819008012) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1007667) (lf 7969849198544423469064) (lf 1007667) (lf 1007667)) (node (lf 125353386082315) (lf 882809992917844030) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 109960827576452) (lf 1144016568389681163) (lf 109960827576452) (lf 109960827576452)) (node (lf 11437512784544503578662) (lf 954865381355978810) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 47834326425623) (lf 1130496975964553252) (lf 47834326425623) (lf 47834326425623)) (node (lf 1148555360443678942) (lf 828747003763834900) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 116558232961156) (lf 12886392886) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117051) (lf 8412670170690432434248) (lf 140200686117051) (lf 140200686117051)) (node (lf 778321) (lf 16443179088) (lf 778321) (lf 778321)) (node (lf 3391797) (lf 8191147084731138834454) (lf 3391797) (lf 3391797))) (node (node (lf 125905692565637) (lf 139654620758136) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 1117012562409209946) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830516477995) (lf 828747002958528520) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 8560289139485441769508) (lf 3457381) (lf 3457381))) (node (node (lf 103915460059301) (lf 8412553067204515938358) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832722117) (lf 1130525561656688652) (lf 14832722117) (lf 14832722117)) (node (lf 2056371) (lf 972852292208951304) (lf 2056371) (lf 2056371)) (node (lf 13422911560) (lf 999907981276201030) (lf 13422911560) (lf 13422911560)))))) (node (node (node (node (node (lf 548869) (lf 704523) (lf 118759604551760) (lf 548869)) (node (lf 103915728511117) (lf 900825490804768822) (lf 103915728511117) (lf 103915728511117)) (node (lf 13557596300) (lf 1103472078591655956) (lf 13557596300) (lf 13557596300)) (node (lf 2040053) (lf 8781623031379431981064) (lf 2040053) (lf 2040053))) (node (node (lf 614411) (lf 125357211287563) (lf 614411) (lf 614411)) (node (lf 105015777091751) (lf 9371900854828492554298) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 138001058660388) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 7969687075554907602964) (lf 3195139) (lf 3195139))) (node (node (lf 1252047976952643590) (lf 125356540198966) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 140200686117023) (lf 981894675970048072) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181475939) (lf 138004682702958) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 999881586957221910) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284114751620) (lf 8043600165833586163756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 1053967664244637796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962059) (lf 6125057697579801018376) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424615) (lf 7969786164642314584102) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597575) (lf 16643981323) (lf 8560199085085080240196) (lf 1597575)) (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 972858891627593748) (lf 14966972619) (lf 14966972619)) (node (lf 17114783927) (lf 8559955859918876213260) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187975) (lf 1117009264881107028) (lf 1187975) (lf 1187975)) (node (lf 9076653868811560468630) (lf 1053944574500454458) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006204616) (lf 1130534359360454692) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765))) (node (node (lf 837756402512576650) (lf 14228652116) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691389105) (lf 1144024264971436104) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134568224772871192612) (lf 1103500669249847366) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3178821) (lf 882790194729222170) (lf 3178821) (lf 3178821))) (node (node (lf 7046832167) (lf 981890283426496556) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745223) (lf 1103473177297993736) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324303) (lf 747672310303211528) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506547) (lf 7969885243834116915238) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630683653) (lf 954863185889493046) (lf 8781695123058330501190) (lf 4630683653)) (node (lf 11879702701) (lf 9371927874227233570870) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 1130512368188047382) (lf 14698586323) (lf 14698586323)) (node (lf 1040507) (lf 8560027917512914272268) (lf 1040507) (lf 1040507))) (node (node (lf 11879456905) (lf 1144034161180262490) (lf 11879456905) (lf 11879456905)) (node (lf 103916399648939) (lf 116561118281812) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066907) (lf 1130534359494672422) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 891813891221798932) (lf 3277083) (lf 3277083))) (node (node (lf 999903581552459926) (lf 14227783764) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15235326147) (lf 9150611997831264501844) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 1130534362850115672) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244369) (lf 828759099465662500) (lf 3244369) (lf 3244369))) (node (node (lf 90068884532267569981440010) (lf 8634031084182186917932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906183) (lf 1130525561388253192) (lf 128107668906183) (lf 128107668906183)) (node (lf 1949928) (lf 882806691161735176) (lf 1949928) (lf 1949928)) (node (lf 3473789) (lf 972878686393663536) (lf 3473789) (lf 3473789)))) (node (node (node (lf 581639) (lf 981886979388424203) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 1053947878404079674) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 1103490770692259866) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089087) (lf 7969903243938975268876) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 12886310956) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 1053967670016032868) (lf 1564735) (lf 1564735)) (node (lf 12913288357382577635406) (lf 138000521101360) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3260715) (lf 1071938082557263892) (lf 3260715) (lf 3260715))) (node (node (lf 15235113123) (lf 136354072559706) (lf 15235113123) (lf 15235113123)) (node (lf 15369543875) (lf 1144039658134208598) (lf 15369543875) (lf 15369543875)) (node (lf 15638241481) (lf 7969660047360073564168) (lf 15638241481) (lf 15638241481)) (node (lf 3211615) (lf 7969876235535350530084) (lf 3211615) (lf 3211615))) (node (node (lf 26941055131661) (lf 9371972904725949218860) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175328519692063694858) (lf 134702523580428) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2023669) (lf 7969876220142187741192) (lf 2023669) (lf 2023669)) (node (lf 12214919222) (lf 1044939579503476798) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 286739) (lf 14630871130) (lf 1044953873154637912) (lf 286739)) (node (lf 846773498580123788) (lf 1026926280371372086) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 1103478675661520916) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 6051198665889813790732) (lf 8523817079) (lf 8523817079))) (node (node (lf 1663115) (lf 136352327884920) (lf 1663115) (lf 1663115)) (node (lf 135802102669479) (lf 1053944574500323386) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 1103490771363348516) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 139650191573046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551866543) (lf 1117002666804428872) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789603) (lf 138001460625470) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 828752501724708890) (lf 3359035) (lf 3359035))) (node (node (lf 6912598055) (lf 9150404810258172526636) (lf 6912598055) (lf 6912598055)) (node (lf 927851487757353094) (lf 9371999957110039068772) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1126030764498763978) (lf 7453223270889304653832) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3441003) (lf 891813892429758502) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335443) (lf 819749699241558060) (lf 8560262135479863541828) (lf 1335443)) (node (lf 12819243183) (lf 9150539923744552026166) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1103509461987557396) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161192) (lf 6125012663782550487052) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302667) (lf 125353386082390) (lf 1302667) (lf 1302667)) (node (lf 16644513974) (lf 9371999934020294885434) (lf 16644513974) (lf 16644513974)) (node (lf 50033349713947) (lf 134702523793446) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 747678907372978196) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539877081226) (lf 1572966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115624304816) (lf 1026937269984608340) (lf 106115624304816) (lf 106115624304816)) (node (lf 125909316706469) (lf 138002265931850) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 8560262112390119358490) (lf 3211591) (lf 3211591))) (node (node (lf 7046733833) (lf 1116998272247857196) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874309) (lf 1130500272620437512) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538449985582) (lf 8781397851398063046664) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408249) (lf 972868784883367974) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 100064887095350) (lf 999917870841004112) (lf 13221568645)) (node (lf 11879686289) (lf 9371972910223507357750) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1130525562327777302) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 828753600296828940) (lf 2089211) (lf 2089211))) (node (node (lf 1812111379) (lf 128652189450342) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 119859653066838) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029609626) (lf 1130511270018580522) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391773) (lf 1044936278552674324) (lf 3391773) (lf 3391773))) (node (node (lf 6644080675) (lf 128657088397396) (lf 6644080675) (lf 6644080675)) (node (lf 14161633475) (lf 1144030862041202772) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 5460866824533992112136) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 8560081973902582349860) (lf 3424597) (lf 3424597))) (node (node (lf 102815948431523) (lf 94564845797420) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502109321) (lf 1103463281961631756) (lf 119310502109321) (lf 119310502109321)) (node (lf 1900720) (lf 972878683709308936) (lf 1900720) (lf 1900720)) (node (lf 3383707) (lf 7969876242132420296752) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 102263910350906) (lf 1630343) (lf 1630343)) (node (lf 20669939732) (lf 900822185827434554) (lf 20669939732) (lf 20669939732)) (node (lf 9003002018649834406036) (lf 1130525562596212762) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529118) (lf 5682272796012252938260) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 172051) (lf 119858310889516) (lf 172051) (lf 172051)) (node (lf 1432179320012849198) (lf 136352327729254) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 122610177917086) (lf 1130534360165761072) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391789) (lf 6125057705276382412822) (lf 3391789) (lf 3391789))) (node (node (lf 6778298403) (lf 136354743648356) (lf 6778298403) (lf 6778298403)) (node (lf 13490495621) (lf 1144042956669141078) (lf 13490495621) (lf 13490495621)) (node (lf 1925227) (lf 6124994647185017716744) (lf 1925227) (lf 1925227)) (node (lf 3408225) (lf 8191246171619522560036) (lf 3408225) (lf 3408225))) (node (node (lf 59926403915789) (lf 9371999926323713490988) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 1103489670241091596) (lf 15772278987) (lf 15772278987)) (node (lf 2007219) (lf 891787498379329544) (lf 2007219) (lf 2007219)) (node (lf 12483354682) (lf 107764488208452) (lf 12483354682) (lf 12483354682))))) (node (node (node (node (lf 1106053) (lf 1106022) (lf 1071984267011932264) (lf 1106053)) (node (lf 3288719403) (lf 1144019870683217974) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1130507970007253012) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 828743704692031500) (lf 8523800679) (lf 8523800679))) (node (node (lf 11611021453) (lf 1117002668079775816) (lf 11611021453) (lf 11611021453)) (node (lf 135802505322663) (lf 981886980193992762) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865737) (lf 137999715794980) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 7305649324896429572116) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 12482953274) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7084410014100092207262) (lf 8634058121173113978952) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1876069) (lf 1103490773510832196) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7453232287984164061210) (lf 3506491) (lf 3506491))) (node (node (lf 95668720124038) (lf 7822257251347178405932) (lf 95668720124038) (lf 95668720124038)) (node (lf 1646665) (lf 134704670924888) (lf 1646665) (lf 1646665)) (node (lf 9224444022773874507946) (lf 8560027915313891016712) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3342701) (lf 999900283486847014) (lf 3342701) (lf 3342701)))) (node (node (node (lf 872488965) (lf 981879286095626284) (lf 972886377069412422) (lf 872488965)) (node (lf 16040452267) (lf 100062403936310) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1130493676490096662) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 7231817308207136849932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433735) (lf 136347495612427) (lf 1433735) (lf 1433735)) (node (lf 34638576115755) (lf 1026930679088971848) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696388194831515674) (lf 1103490771497566246) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293455) (lf 828755799856988180) (lf 3293455) (lf 3293455))) (node (node (lf 172045) (lf 116561655005256) (lf 172045) (lf 172045)) (node (lf 4765294659) (lf 1144030862041071700) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 134704670638160) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 828753601907441700) (lf 3342663) (lf 3342663))) (node (node (lf 1333122667527847944) (lf 8043681230626878980140) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 57729259970569) (lf 1130511267736879112) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 8781415865796572561416) (lf 16040943823) (lf 16040943823)) (node (lf 3506553) (lf 8560289140584953397286) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074183301) (lf 105565598990343) (lf 11074183301) (lf 11074183301)) (node (lf 450611) (lf 9150639002936354357302) (lf 450611) (lf 450611)) (node (lf 1531272257522516036) (lf 1130493676758532122) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1007725) (lf 828755799320117260) (lf 1007725) (lf 1007725))) (node (node (lf 5570256915) (lf 1117021358502264843) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029082) (lf 136352327729238) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810651) (lf 1130525563669954602) (lf 1810651) (lf 1810651)) (node (lf 3227943) (lf 8191237155624174780436) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 15301640278) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 1026940568519524438) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755017) (lf 5682263782215928414216) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 972878685588357156) (lf 3359063) (lf 3359063))) (node (node (lf 129205167022243) (lf 8412697176895033917484) (lf 129205167022243) (lf 129205167022243)) (node (lf 972888033719779464) (lf 1103466580496564236) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974899) (lf 7305766411889671651336) (lf 974899) (lf 974899)) (node (lf 3506559) (lf 8560181059691454447664) (lf 3506559) (lf 3506559)))) (node (node (node (lf 900799099506311300) (lf 1053944576715079738) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638307680295) (lf 8633977048683239768122) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775721031) (lf 1103473179177041956) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388927) (lf 6051225691885624573972) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 116558232961156) (lf 136350985551916) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691405495) (lf 1144050657679884408) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144036915530023070) (lf 134703463465030) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309873) (lf 828753600967917590) (lf 3309873) (lf 3309873))) (node (node (lf 6778363941) (lf 17046683750) (lf 6778363941) (lf 6778363941)) (node (lf 14295801989) (lf 9150612001129799385178) (lf 14295801989) (lf 14295801989)) (node (lf 59930564976683) (lf 7969669054559328321544) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375461) (lf 1044925280483409956) (lf 3375461) (lf 3375461))) (node (node (lf 97318390292645) (lf 7822257256844736544822) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 134699570298892) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023603) (lf 8781541966586139164680) (lf 2023603) (lf 2023603)) (node (lf 1572875) (lf 909835988728627270) (lf 1572875) (lf 1572875))))) (node (node (node (node (lf 1597573) (lf 15704580202) (lf 891820483728162884) (lf 1597573)) (node (lf 3154468903) (lf 900819987877920822) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 134700107169812) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 7453151215494289850380) (lf 7986798647) (lf 7986798647))) (node (node (lf 647179) (lf 1026937272333533268) (lf 647179) (lf 647179)) (node (lf 9076653869361651925158) (lf 1026922976467779642) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564360392) (lf 1103509463061299236) (lf 14564360392) (lf 14564360392)) (node (lf 3211529) (lf 8560027921910960783380) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 128655343566906) (lf 6107389979) (lf 6107389979)) (node (lf 9371810785588483047582) (lf 9150611991234194735176) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 59930162274341) (lf 1130534361507938372) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309887) (lf 891813891624452122) (lf 3309887) (lf 3309887))) (node (node (lf 3288653861) (lf 9371783753541599313964) (lf 3288653861) (lf 3288653861)) (node (lf 40136939708425) (lf 1130485978969063432) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639370194860933164) (lf 7010510420318724866056) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3482023) (lf 882796791798988838) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 1144008872412823596) (lf 8191327255104513048646) (lf 1409392645)) (node (lf 1450033) (lf 8412697182392592056374) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 134702523662358) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521933496) (lf 7969687071156861091852) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1695919) (lf 119855827959898) (lf 1695919) (lf 1695919)) (node (lf 11585104751532957909018) (lf 1144024269400817736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350171) (lf 1103500667102363686) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 7969786154746709934100) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 13422608456) (lf 14966579355) (lf 14966579355)) (node (lf 6644392003) (lf 9150566961834990714964) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616103) (lf 138004279394384) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293515) (lf 7969741127546529169444) (lf 3293515) (lf 3293515))) (node (node (lf 58827831861283) (lf 954857684774584364) (lf 58827831861283) (lf 58827831861283)) (node (lf 57730333745161) (lf 137997836746760) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773485263) (lf 792708306576998408) (lf 140203773485263) (lf 140203773485263)) (node (lf 3375485) (lf 7969903260431649685546) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1105927) (lf 954865381221548043) (lf 1105927) (lf 1105927)) (node (lf 3959873587) (lf 105565599219770) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237843) (lf 134702523695130) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007261) (lf 972878683977744396) (lf 2007261) (lf 2007261))) (node (node (lf 14161191059) (lf 1144050653250650123) (lf 14161191059) (lf 14161191059)) (node (lf 12953559227) (lf 1053962172457893978) (lf 12953559227) (lf 12953559227)) (node (lf 8523604059) (lf 1130507971886301232) (lf 8523604059) (lf 8523604059)) (node (lf 3457321) (lf 8560181044298291658772) (lf 3457321) (lf 3457321))) (node (node (lf 11476983971) (lf 17046683734) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 1144034160575987798) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121032805) (lf 828743704423596040) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 855774094523088932) (lf 3391835) (lf 3391835))) (node (node (lf 8633913990596238000266) (lf 9371927868729675431980) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 1103473177566429196) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 8781505937789120135176) (lf 811091) (lf 811091)) (node (lf 9060532235) (lf 891817192172601406) (lf 9060532235) (lf 9060532235)))) (node (node (node (lf 1138699) (lf 109964048785480) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578646) (lf 8043735281518988918842) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 1103478676735262756) (lf 52232641372183) (lf 52232641372183)) (node (lf 1148555360443678910) (lf 7231817312605183361044) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14228299908) (lf 109963377180726) (lf 14228299908) (lf 14228299908)) (node (lf 106115691372719) (lf 954873079011115080) (lf 106115691372719) (lf 106115691372719)) (node (lf 729169) (lf 16845832272) (lf 729169) (lf 729169)) (node (lf 3424565) (lf 972878684648833046) (lf 3424565) (lf 3424565))) (node (node (lf 94569074278532) (lf 6863008545114027376684) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 1144034160576086106) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 7231817306008113594376) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506533) (lf 8781650068370359042084) (lf 3506533) (lf 3506533))) (node (node (lf 95119232770189) (lf 837769593094619190) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624713357) (lf 1103509461450686476) (lf 13624713357) (lf 13624713357)) (node (lf 1859795) (lf 999873890375827464) (lf 1859795) (lf 1859795)) (node (lf 14228185172) (lf 1044943977549987910) (lf 14228185172) (lf 14228185172)))))) (node (node (node (node (node (lf 155659) (lf 1138774) (lf 122058139484240) (lf 155659)) (node (lf 103915460010125) (lf 954868686333313078) (lf 103915460010125) (lf 103915460010125)) (node (lf 14765605004) (lf 738671711003901972) (lf 14765605004) (lf 14765605004)) (node (lf 2007269) (lf 8560289124092278980616) (lf 2007269) (lf 2007269))) (node (node (lf 1155211) (lf 125357211607140) (lf 1155211) (lf 1155211)) (node (lf 105015777091735) (lf 981886979388653626) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 1130507971080994852) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 8559982885914686996500) (lf 3227907) (lf 3227907))) (node (node (lf 1252047979033059334) (lf 12214648886) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 105015911309487) (lf 1026930672914841672) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 1130511271360757822) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 8191327228716233981974) (lf 3408183) (lf 3408183))) (node (node (lf 125355869642884) (lf 8412535047308448284716) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217821735768226848774) (lf 1117018059967348836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962027) (lf 6493992579054663139336) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457383) (lf 8560081975002093977638) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204363) (lf 16644137080) (lf 972885277557784644) (lf 1204363)) (node (lf 7449600047) (lf 8412670160794827784246) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1103503964429336596) (lf 16040714443) (lf 16040714443)) (node (lf 139654621749430) (lf 8781316788803793485836) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1302673) (lf 1117009263874179083) (lf 1302673) (lf 1302673)) (node (lf 136902151184567) (lf 1116994970223165498) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 1130496976098770982) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7231871355800711905300) (lf 3195149) (lf 3195149))) (node (node (lf 981871590588432522) (lf 1572950) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171377) (lf 9150639012831959007304) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568226422339960868) (lf 1130525565549002822) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3195205) (lf 8560172040397571784730) (lf 3195205) (lf 3195205))) (node (node (lf 7046750217) (lf 1026926279700283436) (lf 7046750217) (lf 7046750217)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324271) (lf 7969741112153366380552) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539315) (lf 8191246172719034187814) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9463472261) (lf 100064618528822) (lf 999910174259544138) (lf 9463472261)) (node (lf 12953460911) (lf 1026920777444524086) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 1130514567211335702) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 8781388846397831544844) (lf 1007723) (lf 1007723))) (node (node (lf 96766755176584) (lf 1117018059967332363) (lf 96766755176584) (lf 96766755176584)) (node (lf 103916399648923) (lf 1053958873923010644) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245001371) (lf 1130500274902138922) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 101165002522644) (lf 3293467) (lf 3293467))) (node (node (lf 1335331) (lf 119860995244116) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 9371972926716181774420) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1130531064717836382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 7305703376888051138596) (lf 3342673) (lf 3342673))) (node (node (lf 96218878664867) (lf 9150539918246993887276) (lf 96218878664867) (lf 96218878664867)) (node (lf 119310502125705) (lf 1103509461182251016) (lf 119310502125705) (lf 119310502125705)) (node (lf 15973810352) (lf 891813890416492552) (lf 15973810352) (lf 15973810352)) (node (lf 3506557) (lf 1044936280431722544) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122439) (lf 981886982677020730) (lf 1122439) (lf 1122439)) (node (lf 12550824083) (lf 1116998273187381306) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 1130512368456482842) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975227967) (lf 1044912086343876620) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14161240211) (lf 109962706092076) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705591) (lf 1117018064799334500) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612367) (lf 1103500667773452336) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309867) (lf 8191327227616722354196) (lf 3309867) (lf 3309867))) (node (node (lf 8338730055520019054755) (lf 139652607492186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 128649974825046) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835899593) (lf 8191020976244990836744) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277151) (lf 8191237164420267802660) (lf 3277151) (lf 3277151))) (node (node (lf 24741897609229) (lf 1116987273641771052) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 138001058463756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 8191237149027105013768) (lf 2056437) (lf 2056437)) (node (lf 12214255627) (lf 1071961177267748926) (lf 12214255627) (lf 12214255627))))) (node (node (node (node (lf 548883) (lf 15301927012) (lf 1071975470918910040) (lf 548883)) (node (lf 846771849111306380) (lf 105565330915382) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 6124985642184786214924) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 109960223178824) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 1116994970223034426) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 1130512369127571492) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 828752501322055700) (lf 3326211) (lf 3326211))) (node (node (lf 86871553228934) (lf 12886425658) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551866527) (lf 1144024264971305032) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772442819) (lf 1130525565012131902) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 6272640667264605274138) (lf 3391803) (lf 3391803))) (node (node (lf 6912663591) (lf 9371765739143089799212) (lf 6912663591) (lf 6912663591)) (node (lf 109964519030918) (lf 9372063007504822370404) (lf 109964519030918) (lf 109964519030918)) (node (lf 1126030764498763946) (lf 738665111048454152) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3457387) (lf 909828290939273254) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 837764092583575563) (lf 8560289157077627813956) (lf 1597587)) (node (lf 16040468655) (lf 9371900852629469298742) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770998051014) (lf 1130531059751780372) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 206716307161176) (lf 6272586616372495335436) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433739) (lf 9060532310) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 954873085050912840) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844703002698) (lf 138001058676774) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211535) (lf 7969741118750436147220) (lf 3211535) (lf 3211535))) (node (node (lf 221205) (lf 15705047146) (lf 221205) (lf 221205)) (node (lf 106115624272048) (lf 116555078352980) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108474179749) (lf 1130525565817438282) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227975) (lf 8560289133987883630618) (lf 3227975) (lf 3227975))) (node (node (lf 7046832137) (lf 1144019870012129324) (lf 7046832137) (lf 7046832137)) (node (lf 44535120437257) (lf 134702523547656) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 7010528434717234380808) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424633) (lf 1044926379995037734) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000375941) (lf 1053942377423388726) (lf 1044953867785797712) (lf 10000375941)) (node (lf 12953460881) (lf 1053942375477198902) (lf 12953460881) (lf 12953460881)) (node (lf 981901281160872082) (lf 1103509462121775126) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056427) (lf 7010510422517748121612) (lf 2056427) (lf 2056427))) (node (node (lf 5570207763) (lf 136348770959462) (lf 5570207763) (lf 5570207763)) (node (lf 105015911211163) (lf 125357211287638) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 1130512369530224682) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440925) (lf 7969849205141493235732) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 136353669906516) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 9150639019429028773972) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 5682227753418909384712) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 855785095276511268) (lf 3473749) (lf 3473749))) (node (node (lf 129204227498147) (lf 1053936877918928940) (lf 129204227498147) (lf 129204227498147)) (node (lf 128106595131529) (lf 1130484879725854732) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007735) (lf 999900281473581064) (lf 1007735) (lf 1007735)) (node (lf 3408255) (lf 891809488611885104) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122313) (lf 1053944574500093959) (lf 1122313) (lf 1122313)) (node (lf 169328146415636) (lf 8043681238323460374586) (lf 169328146415636) (lf 169328146415636)) (node (lf 9002984002601856041108) (lf 1103509462390210586) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529086) (lf 7231799298206673846292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 172037) (lf 125355869110316) (lf 172037) (lf 172037)) (node (lf 1432213954964701230) (lf 139650862661734) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 139652943790238) (lf 134702926594110) (lf 139652943790238) (lf 139652943790238)) (node (lf 3440941) (lf 6493992586751244533782) (lf 3440941) (lf 3440941))) (node (node (lf 368677) (lf 139653278580836) (lf 368677) (lf 368677)) (node (lf 125908377215173) (lf 1144050653250650198) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030211084387) (lf 6493929528659879837704) (lf 61030211084387) (lf 61030211084387)) (node (lf 3440993) (lf 8560181053094384680996) (lf 3440993) (lf 3440993))) (node (node (lf 11068532859376786292772) (lf 9372062976718496792620) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698504387) (lf 1103490769752735756) (lf 14698504387) (lf 14698504387)) (node (lf 2056439) (lf 7969885227341442498568) (lf 2056439) (lf 2056439)) (node (lf 12482723851) (lf 972885284000301124) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 1138821) (lf 835595) (lf 891817185193279550) (lf 1138821)) (node (lf 3288719399) (lf 7822320307239519846454) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1103489670777962516) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 7010429357724455305228) (lf 8523800663) (lf 8523800663))) (node (node (lf 11610988677) (lf 1144024265575612488) (lf 11610988677) (lf 11610988677)) (node (lf 135802505322647) (lf 8634058113476532584506) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901705) (lf 1103500666968145956) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 738671708118220820) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 119859250413626) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751548590) (lf 9150566955237920948296) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 59930162520101) (lf 1130512371275055172) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522875) (lf 7453250302382673575962) (lf 3522875) (lf 3522875))) (node (node (lf 100066766635142) (lf 8043618180232095678508) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535120453701) (lf 1130480481410842632) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742821) (lf 6272640657369000624136) (lf 7315742821) (lf 7315742821)) (node (lf 3285391) (lf 1044936279760633894) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 1053936877918584843) (lf 999907975236288582) (lf 1409359877)) (node (lf 12819226791) (lf 1053942375477067830) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1130494776001740822) (lf 5839167571) (lf 5839167571)) (node (lf 136905775325369) (lf 7305604284502109274124) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695879) (lf 136348770959446) (lf 1695879) (lf 1695879)) (node (lf 34638576115739) (lf 109964048515144) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825607806998102042) (lf 1130512369261789222) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326223) (lf 7969759133148945661972) (lf 3326223) (lf 3326223))) (node (node (lf 156132396138508) (lf 13422477384) (lf 156132396138508) (lf 156132396138508)) (node (lf 5033730115) (lf 8412697198885266473044) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867796758692) (lf 134705073340496) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162443) (lf 7305658340891777351716) (lf 3162443) (lf 3162443))) (node (node (lf 1400875) (lf 900814490319781932) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 1103490769484300296) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943791) (lf 828759097586614280) (lf 16040943791) (lf 16040943791)) (node (lf 3539321) (lf 828759099868315690) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221666949) (lf 105565598990347) (lf 13221666949) (lf 13221666949)) (node (lf 483379) (lf 9371999931821271629878) (lf 483379) (lf 483379)) (node (lf 1531272257522515988) (lf 1130494776270176282) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 25502367852) (lf 7453250294686092181516) (lf 25502367852) (lf 25502367852))) (node (node (lf 10134659219) (lf 1117021359777448042) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 139650862661718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810645) (lf 1130531061228175402) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 891794095449096212) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 835670) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 119853613269078) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121032807) (lf 6051198663690790535176) (lf 8121032807) (lf 8121032807)) (node (lf 3424599) (lf 999900283352629284) (lf 3424599) (lf 3424599))) (node (node (lf 6862972516324592599178) (lf 981879283612598316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044945627757707400) (lf 1130488178260787212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007715) (lf 7453340364479616499720) (lf 1007715) (lf 1007715)) (node (lf 3539327) (lf 972874282441506864) (lf 3539327) (lf 3539327)))) (node (node (node (lf 109960357789828) (lf 1116994970222805003) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638307581975) (lf 9150485882748046737466) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 1130494776941264932) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310257855) (lf 6125012668180596998164) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14228299922) (lf 139649520484396) (lf 14228299922) (lf 14228299922)) (node (lf 106115691405487) (lf 954873077937373256) (lf 106115691405487) (lf 106115691405487)) (node (lf 6376071249) (lf 138001998348358) (lf 6376071249) (lf 6376071249)) (node (lf 3326257) (lf 8191102048734865047574) (lf 3326257) (lf 3326257))) (node (node (lf 6778298373) (lf 136355146301546) (lf 6778298373) (lf 6778298373)) (node (lf 15369543813) (lf 9371972930014716657754) (lf 15369543813) (lf 15369543813)) (node (lf 61030076801099) (lf 6051225685288554807304) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391845) (lf 8191327236412815376420) (lf 3391845) (lf 3391845))) (node (node (lf 103915728511147) (lf 837769592020877366) (lf 103915728511147) (lf 103915728511147)) (node (lf 129207314768067) (lf 137998105182220) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056419) (lf 909801896888844296) (lf 2056419) (lf 2056419)) (node (lf 1573003) (lf 108863999836230) (lf 1573003) (lf 1573003))))) (node (node (node (node (lf 1138823) (lf 15704342539) (lf 7969885260326791331908) (lf 1138823)) (node (lf 4228243499) (lf 9150485880549023481910) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 81372115501076) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 666609716033650700) (lf 7986667575) (lf 7986667575))) (node (node (lf 647215) (lf 1026937269984591883) (lf 647215) (lf 647215)) (node (lf 9076653869361651925142) (lf 8634103149472806371386) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644776148) (lf 1044925281758674980) (lf 16644776148) (lf 16644776148)) (node (lf 3227913) (lf 8781388850795878055956) (lf 3227913) (lf 3227913))) (node (node (lf 10404369013426299748362) (lf 136351925076026) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9371806279240076607646) (lf 9371972920119112007752) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13134568226422340206660) (lf 1130514570432561222) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3326271) (lf 101165405175834) (lf 3326271) (lf 3326271))) (node (node (lf 2617548809) (lf 900825490133680172) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852103) (lf 1130488177992351752) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 7969876236634862157862) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 837769595309211702) (lf 8560262136579375169606) (lf 2483134469)) (node (lf 3288719405) (lf 981884781170737206) (lf 3288719405) (lf 3288719405)) (node (lf 5839151171) (lf 138001058545686) (lf 5839151171) (lf 5839151171)) (node (lf 1121531563521802424) (lf 8559982881516640485388) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7600842271574581133446) (lf 119856096395354) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11585104749883086422042) (lf 116561118150740) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733439131) (lf 1103503965637296166) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277079) (lf 8191147083631627206676) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 128656283091016) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 9371927890719907987540) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 138004682096720) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 8191102056431446442020) (lf 3342667) (lf 3342667))) (node (node (lf 90067113590792198824411146) (lf 8043735273822407524396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 1103500665089097736) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773485231) (lf 7969786148149640167432) (lf 140203773485231) (lf 140203773485231)) (node (lf 3391869) (lf 8560262121186212380714) (lf 3391869) (lf 3391869)))) (node (node (node (lf 73735) (lf 954865384912748602) (lf 73735) (lf 73735)) (node (lf 12550856883) (lf 981890284366020666) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 138001058578458) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007229) (lf 1044936278015803404) (lf 2007229) (lf 2007229))) (node (node (lf 10403111059) (lf 1144050654123114616) (lf 10403111059) (lf 10403111059)) (node (lf 12685107373) (lf 1117012567241195610) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 1103490772168654896) (lf 8523604055) (lf 8523604055)) (node (lf 3162411) (lf 972858889278717972) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 125358956118106) (lf 12013854883) (lf 12013854883)) (node (lf 13490495683) (lf 125351171489878) (lf 13490495683) (lf 13490495683)) (node (lf 7047258185) (lf 7231790284410349322248) (lf 7047258185) (lf 7047258185)) (node (lf 3440987) (lf 8191210142822503530532) (lf 3440987) (lf 3440987))) (node (node (lf 8633913991695749628042) (lf 1026915279886385196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979607107) (lf 1130494775330652172) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 7305793433487435923464) (lf 811059) (lf 811059)) (node (lf 128651921014795) (lf 104465953325118) (lf 128651921014795) (lf 128651921014795)))) (node (node (node (lf 106507) (lf 116561118552148) (lf 106507) (lf 106507)) (node (lf 11437512780695877238806) (lf 8412670162993851039802) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151174) (lf 1130500274499485732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1148555360443547838) (lf 7305604288900155785236) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 8634031099575349706824) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520355442768) (lf 134704671424600) (lf 193520355442768) (lf 193520355442768)) (node (lf 3473717) (lf 999900282413105174) (lf 3473717) (lf 3473717))) (node (node (lf 125355869642914) (lf 864791195556429868) (lf 125355869642914) (lf 125355869642914)) (node (lf 47833655337027) (lf 9150639022727563657306) (lf 47833655337027) (lf 47833655337027)) (node (lf 109412288176133265261609002) (lf 7305604282303086018568) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 828755801064947750) (lf 3539301) (lf 3539301))) (node (node (lf 103915460059277) (lf 8633913996089433210934) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832722061) (lf 1130534357749841932) (lf 14832722061) (lf 14832722061)) (node (lf 1859763) (lf 1044909887320621064) (lf 1859763) (lf 1859763)) (node (lf 14227767307) (lf 1071965575314260038) (lf 14227767307) (lf 14227767307)))))))
set_option maxRecDepth 524288 in
private def p39786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b12645cc8b17460e7464745318cb6194c3278531226a021c8859145046e3414104815d03bd34168a28d05229b194c3268325050a0c5a8a2d10b194a44d48a28cc5033e2f2c023907ea21744d4298820319da01448a2910b198a068c8a6510b80d608dc0aa910b0325453683f8bcaa26b2ffc89a813b229944d6298914b045a194c32691350635453e3dd86c2a29b04c4639514b8cb6194c327820d0422022c1199146a28b14c432d86530c9e193405180a701520c6c1249145041a4526108914782ae077a8a2c0950a61450e328864f0c9a429c1fe8d2b1a3a34fc19a83972276352421284f4a2831ee4395513b8822019405086b10d121cbc26d8382a2471eec35745318a6234124f4c65b0ca619344f44c31986204c40438bfea22f17ec2f7806900d60a8488b45318a62007c01080a50166444c89145318ca6193489d853119da0c9418d8839814e0942298d13319b214c40f18ca503ca2ffc028808722822f2c04c8839050a068c662514180a244fe0608072a27b04ec889513b8a6244cc66c80a9015e08b467681e303ca32945ff913980a2026289bc6bf0f2e1b5a898c6b90f721a6a298d1391a0a0c9467691310a62194c326817f194a06746629137050a0c7a89cd1310ca6193418d91378a6208dc1168cc519da06740bf8ca4a26b0c9468251338ca6193c0c3c08b030d422604690888db31a3436c5131814e02b409d9122a25f011c039512d8f9e1e2e3e0878aa2571b64050868d0d69449e3298651224d061e11981da82ff05fc00d8186a253194c3288129811204a26a2c3cd00ed14c629891171a89449e06f812ca24b1ee4356512398e630c6097813118622ffc890c04f0131447e328864f083a106488ecd2b214e34ca88bc6530c9a02cc05a831e9a8b14c441c9117046e08b46628ced034635145e551178a6220e4329864d062e35145e58d05064a33b40d181a9198a1a4c6524d45907a01ca41cc6530c9a029c054831e8d2705540c9407780ce01da298c5f70bce35143498bcb00ce20f403b83d1079a14c2349c6930bde179c41c8d4b0c7a0a140d38cc4a21b119c07c48398d26351431c8d048d3305540ca46938b8a15942e286990c9a27bc32789eb0c860b944dc88391796279c2838615221a1e1434987d10cdd44362a691170a8920e641c883d00ed1a662a68d450906193432182e5221a1a6430889d293d302a40628331063520f62fb85e70096013429a469985ca190c6a284830a9a443432685651376193c4f6883d0c561eac34c878113d2141c2a29117179634fc1cb85c91a3a03140268074a22f0e8c69f510d8c1a19bc884d0670c5535162f785e71a8a442488691170c76352c4dc83b71a7d445e884864f0ac6445c4f5511b80da0cfc1c75119803a00c40be51178a9a44248868d450c9a26e44f789e70c2a141c88b87d10d261e142a2839f1a7d445e32689ef0c860b94337510d8aca443288ac7cb0d321ef63de8656a21b17dc2f3836b0a614426884910ca227194c328910f811204b2886cd4505ca314c8868d4b0ca21934887847708f235246958143222310a427a510f8aae2732886cc531a8a193c32686430a9a41a44f689e90a0e183c31687ab0d321e042a2847913a541a63069068a2170a146825109850e3412883c60d0c5a0c662a685c4862f0c6405c83168e1718241b484d708d51a5e34b870aa1cb4394386510582be0584301510388ae1d4431786958d2a1ed2880c60f0aaa18aa87fc60d21cd43f613690fb8f5a43e63e086fa8d071a0c3a08432a1ef186c1c0847ea1eb050c18d90f3817a13ca878c6230c0a0a9c31f50efa11a00ca876c6190ce11c163e68704a1d715a42e250e989fe1d2c3e0876ca1cf191433850e58f9a1be2847c26d0dfb195c84786fca1c71354331504189160e0482050e184aa063c13d47a38f46178a86fc6cf0e9b1ec43a650dd8c9a188433e50db864a172a86cc7610ee61c5286bc7490eb71f343ad50d58eb61f343d550d38c0a15a431d50d18962178c3af87b10f45433e23f87490eab1f343aa50cd8ca60b5416b826503b1432e8628602a1931ec437e50c7849e091c05f50c5805a00bc28950c382ca08d40ec50c18466075a85fc23103b142f626b8373080542ee26a83f308051dbe27f87af0f621dba85cc6070a6142de24390b5886e1152859c15902ae427a858c15703f6075a857c2fb05a942b603390ab818a01ca854c06707a201da853c08d08460d1c1fc50a581ae03ca851d0a31bf60e846f750a3a12e37fc1d28deca14303cc016818285b3194c16f82d8a13f194c16c509d814e02ac276509b8c9a42661708662a12f0edc1cf8df2a12b01b41c550938f2e1afa848c6570ef2423e3d887c2a11b05640ad8602a11701b4211838aa11310941fc50878c4213aa842c6390949420e2e285cd045e420621680be9db703742274e739dce39cc23c8edaa0ff019c03946418c0a190283ec6050c4218fa83dc067018a01d283cc06720ef0f3c03a44ef977612ac5e244eb89de02ec2755075895e41ce32b875b20e31f343de506f846a076a836c15d03ad41ae31685210f5a1dde3e08776a0d318b433790678f5641963e687caa0c7039c09350618c2618ba82fc447089200ca82ec5d504d5416e0ae82310335416632484db087a12ba82bc48d092e2ac282acad509162aea829c18f0361) (ReplayFast.packedGroup 6 0x282917c05103fa48b60ab817ca4571eec914c6af0141489e11785c4a44b331c15c8cdca447022c60152218186094290fc13110362f9a90ec64f0ca6022c0fa81dca43708e42e35219805a04aa90bc24b0419442e0aa910aa42b18a4156521382aa4846115920f80d60652906c13117bd1aa634f86a8a41703440815209857206fa8fdc43d09b612c28f5c64d0ca647aa349c06b0d2547ae09d822d0635477e8f381b183621b743d951c58112194432991ea9807193c32991fa92f31b8c601813d027602ec89386510c9a193c4bc8963238a477c62651c58ca61b8c0448651238a4746064812aa38b19443278963103e194c48e864d12f2017c37180890fae09cc08186bf0f2e1acc26e812b1a1e00bc17483f9014234bc2078d38980744a4371470f8f821c3a37dc7970dc91b8e3eb865b23a2316c3718b9f0346317c62b8285065a1bea371d1d10dc6300c033804900e602a48e285c8a40f479c8ffc25721f947463718c0323a2019c02490aaa3a32e7c37d91d123fd48163978384a3ff1bec3718c030fae17ec2f7864d0c9e194c8ff829f054a0a9c4bc891d12ee095c13687030e461edc8f381ad18aa01540aa9203849605f28ffc6e31806035c9018c57033e47fa901c7d70516317a355c7470e421aaa900c33f071547fe62a91b180aa03ca89ccc55107b030c10182509037021c061820322711b8e37186fb8c9e24ba371c6e3173e190c3278653123a206c62b883d18aa465c17286fa907b019c3278173033a25ac62d883d2155206e327881f0ca62474410881b0c9a25e43718b9f18be1f5c075827305160a146198c6123620ba435f87970dca1bec62a816b02de070462c91fb82ba08c40ef46fb8cb647ec856832c8dc71f5c62f82a701d61934327865312f2247440f89770dc61f043d691e70aae25c2371c25700be1f5c13986430df61c3c13582bd057e05ac0b7819f05d2070462b86e305161ea461986bd236147f662b81a318b547ee07586590bce193c2fc805908e247e6078894ca3ef31343358c52a3eb08ac0c951f38c5a47c632b87ad0f821efa36ec79d0db94496050912500e147be03991eb803204aa3ebd1eb0fae1934327890905ce25e28f6c06901ae044234ac6950ea11a4e11586928faf1f5c8f5c64f0ca624728f4c64d0ca60c9418b47d78c9e1f5c48451e78c1a18b28f2c23b0b91478e3e7875d8f821d723ebd1e30c32097432182bd0e221c5c3d887230e121f5c13d818f0c8643b4328864f16f2138c5b351e38c9a193c4bc51e192c6477e2718958a3bb167c2e347af8f621eba8edc6b5014147668938c5e8e971f043a551d784ae09b28eac3f91a15474e0ef8ccaa3a30c9462f46718c2e137c33851cf84ae09aa8e6cd0b0836344a8e4c0890c9e194c8e451cb82760c7a8e4c1dd03b600b405c9112a38f140c2a7906aa24f04e489351bd8112194432991bca38702243288653006e30548dec0d9025546ee12e82e705791f2e3e687cb21fd1c3612b82bd0e1a1f343d5862ca34331642bc8c68a27b44f48d949e9814e27a289ed1a1047644f4657819d034632145d891b7809646ea277c4ef173d44f611d864d236e468488b91330c9e17040ca840d005a44f48a8864d0ca60c7c1498c3f00c2332410a868ca36f08ec326864f2381458610a8217194d44d60308cd5199e458489a51a1a34246f48e18285236e315a8e2c0492375470e11e85c9047619343278653063e470605d85c0a337107420c919aa37f1934329813f050e0c7a8dec23d0b9208ec3268653027644f418f802d00320a148dd8ba702fa31de0d48c76a2f303048bc5121814e02b489051b5a36a2f3c0978bd6a36b04d40988c02a34346848d9823b2376006489e819d236946ee033864d0c9e01cc8dcc0ab0b8146d632988e30ca223b4025811d18a946868da81a32342014402a8b97026a2e6a8dad1b5227a068c8db8b9ea2bb1934327915d0b8146de328865311da047447151b5805a05f48d0519784ae465a8d9c23d0b911bd637a91aea363040c06880cb180546be03186b30dae02842d48190a35b07048d5c0a122461b8236fc7b90dbd42a602590a8a35319443278cd1214e333a8d3c14f0a8606428d2c7a90da9468e0818c38a34306740d18ba28d3f1ea434f411380d2044a8cfc6510c9e2eec8538bb8a33b15e465c519b9972429c65b519980c202848aa8108a32f09ac87282bca32b1f3438651938682102a8c8c6510c9e463e8538d22a31b09ac8c5d0fb0c59462665c85431a3d1a9e3dd86a6a30f19443278c5718d2150c8538c66a0e3178c32b90710f3d461688a8670a307445487f51819a4645f469c517f8f761b828bec42922d945ee35687b90d4945e60438047013145de20d841f1a3d1a4639a80a10d221ada344c68922eb1ac4050517381420e1435891718f521cba8b7c06300ca32da1c4c33908fa0e228b6c6510c9a13d28b5c02d03bd45a6328864f0836107c8b3cce3214e33828b2c579067212ac1f351278112449a8b1d0a71a4d458606480d1227a31628afc0d122a54576206868ca2b701240394be382622f8a8acd1550141454e8a980a0a2af1ea435e51558d7a1ea435851538d661bd684981028d1b028435a82410d1a1bd28a8c081010631628a2c08722411ae63dc86b8a24b449434d513588fa0422885c23700d60a140c94d058f2e)) (q (ReplayFast.packedGroup 6 0x3d409f8c01223f447c11282271961447e66282231a25300607a813f240a02e4056864f0ca630046628d131a92447c66c81df02ae067c652511f97a631cc040805f223e028435787bb0dc2029c15c814f1a3306fc0f08c30980303d409f920517a619443278c011982343c636924719aa0ae468c841b083e458e8b18d2e9a33491c66a814f17a631b404080bb015a017c328864f01421abc35887bb0f521b8439781c50af234bc85383f91a4e0ccc1a0854324963462923c0b9015a193c32981df241b055c0cf8c9a980303d409f805f0cb619443268421241a0cb460092630102028435887a90e5e491c9338cb1197219ac93252678172068c63fc19f18fd49962558ae0a4c72f4c8fe4c01a41a2f4c60091fca41b10845e980bb015a017c328864f241a25e462b926322a231648d080a10af2429c1fc86b1230e319c19983410f52318c397924aa4c72f4c92fd21d033e3152906cc010172483427d8cd3017248cc90e813117b7067c5ed520d994e48cc906524f8ca219346658cd10cd612ac5be5247817602e4056805f0ca2193c32983dd07f200c4199834103be333465391a91887150c9254c0181ea04fc210805f0102028435987970e36493c33582b905dd1c962bc83e48daf15e454b40f58dae02e4056864f0ca630dc07a8c3903be055c0cf8c3481eb1b5c61b80f518a6068c0d38c3b0b86314207ac6d7186e08749028c4d248e2f4c619808100be03d462384ab0af2028435787bb0e720f9207ad25f17a630cc04080bb015a017c328864f214e0fe4622802f003a0ccc1a08543188600ec1ce83850e561cb43dc87bb0e4a1a141ad801308a2033407a8c00a40b1b5c5e985fb0bde19343278653028605041528c41186630dc0d1819f034e30ec61a8c51243a30e415c85c318a648140c78a030b4227fa902c6d7028230dc0d18c3b17a630cc0a18c41033e30d490e8c39057219343299261240a2aa2930c64f0ca62a92902c1410dae30dc0d18c3b034e31442e18c5317a630cc0a18c41033e30d490e8c390102088c05d80ad00be194432785790b4a311c05090a707f21ac46248c4506661ea41d19204a4bf02e4056864f0ca6051c0a781df187149761259132a4b71f043d0c7a10bc549360f081bea4871944326865314162b841738a5e99af138c52e46d799ae1b5c0a19201998213ec65d4ced817602e4326864f17cf17042e446d78dae050c0d18ceb09f6339236bc6d704e647a45f3819f19092f9e5e9921f18bd1b5e5e981a317ce316c62f83250dad2f9e0d1805f0102482c35f81310f2e1b5c359819f19da0c945f3881b1909474e125832ca35f0ae41764cd797a603fc0a28cb38ca219342754ca1817202b43278653028e053c8e946e59a1a0e5405d80b307460ebc68492011a0d1b5e5e980bb015a1964328864f1966068c36b8c5b12f2067c62a921d034e31c42e18c73249a468236bc1a300be020490586bf0f2e1acc36b819f19d91b5e02f920b0d7e1e5c65986e500be067c0d391af0dae089489c85c319ae487465051af817202b43278653028e077c8b4c13117c11b5e359808101421b5c05d80b90ca2193432786530322170489c85a3235e2e0408e8aaca273336490e8ca48dcb017c90586bf0f2e1b9436b86b3010202ec05380b90c9a193c0a7821d0142064412885c103c207040df92430b460ae40a18d129967029c05c805f1966020490586bf0f2e1acc36b86e50346067c0d38ced2466094441e81e118f632840a7821d0b86070405081910b463292676c0bb017219343278c7f043a02848b485c119d932ce5e980b90346067c89c8c5a97a702e405686510c9e194c09e8bd324b632cc660525b817202cc05686510ca604ac92bc02d0329492610f821519b9486605d80b90c9a193c20d85c11a91466e2bc8d2e996732cc90c8ca699672f4c8cd813b1962045c4bc80bb0172017c326864f0106087c05086b10f521cbc6598cb90af217046624cb397a6466c92480bb015a017c328864f214e0fe465b8333068211f41c1839d1965466e328864f2335322e1138cd880df02ec056805f00de19443278c91214e0fe46478333068211f46458382a4970e741c25249a24e2f4c61b92231872045c4bc80bb015a19443278653248a314c2bc8c4707f200bc0955245817602e48e8c64d0c9e17025e9d127015a194432991d1248a49249258bd2a48b449c8e881a31875474692b9245022e25e409e80bb0172017c0d1819f23a231fa92cc421223d495e02f819f022e25e405c80bb027a49148e89257193613ec64a5257a43a495666a84fb19a5494e3cb871aa3a3490c3cb86bf015a017c328865323a2040a922c13d0276491413b92519a1e493e27d8d0ca49b464c1fc52458276449c92681a324894936893924917a602b43288653249704ac89380d9026a3002924d127033e206c61a52478ca2193c20c841d188e429c6225219a432077a922ccdd04ee30ea921c21d029e020c326864f0d661b5c05081910b46170488f8d48a4831934329822d2395448e00980a122461a12373c7690dcd31fe327865318fe331c8a3c08b228d48fe14391e8a47b035c91c523b845e170291bd23718e548760ab921c822301a4088523980d20504087523785723362394c7a90e5148d60bf818302ae083239ac7210e6948ce043864f0ca607e40ed5231a2f6) (q (ReplayFast.packedGroup 6 0x30c40508d170d5a0ebc3415121a242338a372c64d0c9e1b942e05121834632e25f9d0c7064a445a372c11d0dca12ac21584271a3e448426e92808dcb193432791cd0dca087c255811d0102017c326864f1a5a104c05086af0f761b842e080b1016e4592372c4ab0ca2193c3728bf3011a109c01283f8a3ab079492551cd884e17028c8c41300be0e8c26d8386a2cb02ac8c89165037d46460a3814f032a32e28b2c65903c244ec04c8053080544ee32c840697e712ac3728ced17e646a2372c64f0ca633440458c030dc94486685823b237e33e2676c6530116193c11a81df0062194421383f897e712ac03786590ca2193c3298bd3011a109c1fc803106660d042058bf31862334c11a81de986302041d1913a97e7193c3298213043202fc0ef80c3198d2f4e327865319a2022c60182350dcb077c65c8157033e324235fd22319a5070e328864d199630e466a8cd908fa19ac5ae406f97a602ec05c86510c9e1afc0378c67214e474493e40f598a6344c06882b9023d01be9229165028601bc35f86510c9a193c32981c301ea1b9485391cd05722a6c54b85a523a91b966959177082a464207ac1c3248a02e405d80f50d7e45940a19219028201bc6768bd324464544053805f0ca2193c05086ad0d5e1ee43dd869b0d861b8439c8c3117e6429c89080d1023e0ae468586e524ee49ce0028070a2433104623926b24ed2fce68482b917e5070e92280b9017603d435f9165028648640a092232242070a8b2c0f52446459492280b901764864298822119da45346645165a48a03d467686bf22ca01bc5e9922322a2017c0509273229a14c494992910c9e19448538bd301ea488c8a8805f01421abc3dd87390d5a1ee434d806f252a49dc67c5295817602cc02f8333000a0e2c1ca8070a5271afc67b529181ea4a3e9118cc8a4e71abc3dd87390dc21b0c8a89272a50f0f848d45273814e1944327926d186249cc6849275a14e1c9468552738ca21934327865305722fcc54d8a97214e466e335919a9863344c61882b903c2047c00681bea4db19443268ccb19aa336433589668d6f1adc050524d989a12ac6235219a432087c11091d11a2548669118ccb23a2322a8ead11d081e34fa890d1a908363362615cc8b251d01be659806e983749ac9364bf3825e04c460c8bf1103644849268c8e83872f4c07a922322a2017c05086b10f521af405c80b31872482c08dc273033101be5e980f52446454435f916500be2f846158145248a14c411080a10d5e1eec37086510c9e047403781c31a4d01be08e8bd301ea488c8a88ced0d7e459402f8be11856051492285310442028435887a90d7a1cbc35787bb0dc2194432784ab0236429c623812f0262306c5f9881b22420784037411b8236311426d928898571afc6159165817602e4328864f23a24964693921924d130ae07a92230d7e2f8409f8c3f043e0ae45e9915100be194432780a10d5e1acc3dd87970dc21c6c92291651a4e35240e1d0a7025e04c46978c2b17f615e489081e10385459661f821f057212ac88e866b05dd4476328864f223930fe328864f1a12343c85384ab1a152f868d484ab19a91afe9438be1248a03d491186510c9e194c8ea86bf152e30fc0a18ccb1a2649d42bc8d0a987f19448ea864f0ca61afc54b864d153645949228bd3028a14c460ac5a115291afe8b29273248a046c60a81430d7e30fa947cccb0442344a35fc0f524462f4c05d80ad00be194432781450a62088461c8cd508fa12ac9448cd10d7e0fe43cb833306821cc41c1839d199945965f09273248a2f4c07a922322a2017c07f813f24ca332c689822101421abc3dd873924ea4594685527581ea02ec05c80b3015a19443279274a3ab047408c8c150286491460a8531027e03d491186510c9a193c61f82211872335423e8b590b4e2d7261fcc15027e33b407a914d24e62f4c911915100be028435887a90d7a30fc944847d1a0130565f09273248a33b45e980f52446454402f8ccb1a2608840978131014230545f586af103644843dd8c8703c21a1437091d497c32f8494351f7a2a219443268653251e2a6c08f80d123ed4a3e91b82b918723354335847d09c94a3633582f280df2f4c07a922322a206fc0e1814b194a326c2bc806ea517119c24e5287a48a03d405d80b9016602b4328864f24fa49d693a83f8a50b119c2524c7b85724a12605c12f18152f865f082b9250d2f865e980f524464544939805f248a322c05086ad0f721a6c6768cd3074604c45f0881b18f600e4038524d82964932944c05f02091a6605c80b30d314a1e5e980f524464544939805f248a322c05086b30f2e1c6c05c80b325054a1602f80a10d661e5c38d9283833209cc17652818ca219343298a9b152212ac93fc47d188d49f607a922317a649ee4bc9279a34231ca93bc57907cd322e10f8c8aa4eb00c40ca419384e6064a939d245083e104469f472b8d061caa938d14d1a0149be34f8744a4db15e41f1526b843e0ae40078011023e0f7c0e25269a14e34ba933c47d2331475607a922319962f4c8a880bb015a017c328864f0072052c00981c1066615e48ea5177a2ee34ac20b8d32a4cb343c0a08c40a4c71ab4050524b85722642923d2490432332a902c5c31a79344662d8c718b8631c207ac0bb0c9e193405c85c101e930062e18d1081eb) (ReplayFast.packedGroup 6 0x1b0c370873907c200149358ccf19fa076c5f8920d83c20242647cccf033e487464747678ece4a9c88f841101022f6a5efcca719fa2f7a8fbc66b16f9300627d8d488ecf0e8c208811b0102017c328864d0ece343c6588c011862447c2a180a116fa1ac43d4872f09be0e1a600c411023602042138d0b067247dc925853f180147de3968d478f761ce41f04c3597d633f466547678822020402f8d47223e028435787bb0d864b343b380b7023601bc96247678102017c05086b30f2e1d9c35787bb0d8602f4058811b022e47dc906921d08fa30d40cf8c36a59b1ac43d4872f0d5a1ee434d83a308224b2e02f927307054b0e02f86af0d621eec3d486c30e5e4b0c1c14d47884e1044040805f0cb2351c050821f0446329c964ccfd080d351e21380b70746104408d806f00be1abc35887bb0f521b0c39792c307064a042e192c518a3314429f8cc108fa30da628cd4708fa3142963c0b7258b043c605c0bd016202043278653005a032406b81df023e0ae460552c3823602040078339023e0ae45e952c18142455408252bf8c9a193c95ec23b0b814aee0d18cb6a5730a4c18f52b78ca2193c95ac08d07f14ace13b92b18af227fa957c4291a454ab6035822b017d4aae5fb8cfd19a5306e36186e10e72306a954c42522ca4a9e326864f24754a8695084f4a54b193432782390b814a8e11591d08b4f02042d34d3d8b86069c69e52a1885210b4695529f8dc20204008833b038a15cc83a4c1b8102306a94ec42d1a7d046e659811aa52701bc8b6527d844e020402f80a10d621ea4397806f0ca219346688ca724fa4444667527d8a86492c669513999b2022c6018cc5033e44e2938c219044632aa919c64d0c9e341e11a85c08dcb1944326806f0d1310b427a45a781a209dc8cc411b8dca046c2d391910d11310e6218d06a32302043278651214e46446a48d27083e088402f80a10d5a1ee43a084331a711a2608d85a719aa02346018cc124661a228c8c64f0ca2429c8c88d26a4670234114920ca3230e8c69c4d1d9982352432786531a4e345e2a18aa499fb08a491945a78dca046c69785a71a1e33f4683ccc124e2172267ec11b18871a24037864d0ca608b493e831a8b4f1b9408d8d490836020402f822701421abc3dd86c30dc21ce42d39223183633522d3c6e50236352420d808100be089c05086af0f761b8466085a719aa15e415c814f0389169e08d8cc10dca352420d808100be089c05085a70d13068c67545a781161ab43dc86a5023602043278653045248cc0ed8bfb03c2329208dc6e50b921b942d38689023613ec6868c3fa29a33f25edc05f1553028435687b90e820e8c219411b81020ae494c821f24b2017c05086b30f2e1c6c03584dd02360bca35ac0a10d621ea439791908d131b9494985a70d6a1a2404686510c9e02f41fc83410666084c92c808100be028435887a90e5e2aa411685c895531b94618805f187e32c46218d068d130234328864f017a0fe41a083330426429c92c808100be0ae405082130c9a194c35987970e361a2433582f31552345c0c78cba8d131acc3cb871b0d621ea4397925900be33146958d1d0d120e7427183828d6b1b9492c80810b4e1ad4618822100be028435887a90daa193c3289293214e13ec691822100de017c3268653197634340a78543063e09cc0c846b58dca169c04082b917b61ad28a1c3410186102a5edc66b0c9a194c94e46b5998a087c92c805f01421acc3cb871b09ba1a2632686531552063c17945a78c9e1b9492c808100de193432986b518621a249118be1199608dc18f8273052630e4068847d2332047454685a715211a2635a868917b608cc1148d139962068c66e4bdb8d121b9435a8c31252601bc326865317b6447c10d8225063632ac1928cae97b7193c046865303be055c0ed81e124b2020402f80a10d5a1ee43528bda986314c468946898d6a193c3289293214e1b9492c808100be33646538ccb044a30c4344914298631b9466c8ca7044a2f84949808d0ca2193c05e83f9066630c28a1c6bd00de1934329831f04e644d461c91bf19911ad635a914304521b942e4529d89b62a428a1d293011a194432786b5017a0fe4199821317c230c66188cd28d6b1b9435a922317c22ffe9118cd307464964040805f19161a0a35ac6e505ca447c3279293011a4964040805f0ca6028435687b90d4a2ffc35a81db03be07840ab8bdb8b9248cc5ed8ca5806a02425edcbdb17bd1ad633586e524b20204172911f00be028435a87690f322f8465385430b5d2ffe046808100de193c3298cd903b6077c0f08157194a450c01c809117fd4a6e05086b50ed21e642d752979a6619343299296a53308ac2e45297a3122aa294ac2290b914a4e255921989f634b267cc1a319f20c9467146e58dca4864213929323a148663729219252708bc11c9290a43348648e8529199d6068c660524b881e017c19c924aa503017c925c3a3070948663728d2f1a7202c42158d272432343c9068cd50ca601bc326831b07461b94697808100be492c10a8ceb24fb0c94680524b881e1a0a90cc6e50856349c1d180b1081e020402f920d19aa087c341c0a10d061ab2906c64f0ca6300c0ef920d19811b963728239045e084c05e80af095619443279121214e0fe419983411a2e459665d81a319c9345e040805f0826)))) (q (q (ReplayFast.packedGroup 6 0x453463f821718ed31fe05e80f518fd48160878c3aa29b193c05e80b10ca62fcc0ed81e100be457405e8c7f98fe32aa689c42701ea45346898bd381ea046c040805f24e22f4c8c8c0a10672230a8a6c3a301ea020402f8c7ba4921a0a5f9ccc7106b068c65340f580de03d41158835081a2fcc8e892590ca219342788d3897e710342088415081e4a9488e4835906a03d41159223010201bc02f864d0ca62fcc63d831f04e60a4c8c891d10a62453466951918102017c6698c2b229b088405086b10f521af402f920b189131ee5f9883501ea08ac911811b0dae4744686927319a630fc69f46d7a55e2ffc6698c2b1a1a1b5c61fc6510c9a194c15c866b153530ae69f8bff8856348a5f9c83501ea30fc41a80f50456488c040805f17e6474461580a11a1a49ac07a822b106a2fcc8e88bfe97e720d407a92230102017c5f98d471856028435787bb0e7220d46a380f52446046c0408c7b2322109494e921f1a59351e2168d3897e720d407a92230236017c5f98d0d106a2ffe08d86510c9a194c5ff82b9153619ac69f4bff906a1afc07a4bf38102109c6968d0d19a60ce410f80a11187351c3574835a4d203d45ff8835229a4a4c6804835a4d2481407a806f0c9a08ac329831b17fe046c328864f191e2fcc12588c3037220d2934cbff01ea01bc93484fb254a49cc687917d1a1149ce911811b00de194432684f50daf194432786531a4e33546a490a705721b5c697526997fe03d4911808100be13ec9348c2b014249ae35787bb0e7203d4911806f0ca2193427a9191823602046a48cd52322487c6975269a54603d28cdc087011a101a621c42b19ed2ffe5ff864d0ca2466c27d84eb1885487e19c9276a41b0e0c00783390212311a902c0f5229a4a3a8cdcbff01ea453421684fb1a01323e328864d0ca62a6c26f8a86982b11f40824bff97fe03d49118c8f1856046c040805f0ca2193c05086af0f761ce460a8ccb1a1249d46184c1581ea488c6478c2b0102017c0508bff02361944326864f0ca64b1427d913905722a5c60a8a9aa27333542148cce97ff03d49118c8f1856046c040805f01422ffc35787bb0e7244e468784251a160ce41f0513981ea488c6478c2b0102017c05086b30f2e1c6c5ff822b00d631ec664c2b9250531ee9118cb319a92ffe1d18c8f01ea046c040806f00be028435887a90e5e2ffc6188c7b199233c263dc6510c9a193c620847d16b20e1c2d08b5c97ff020407a822b00d631ec5ff80f4999301ac14591f5005a0452647c0f52446046c040805f084e10ac6478d09199e347c10f8caf81421abc3dd86c30dc21ce49024c8f8102017c65780a1191e332410f8cf0999303d49118c8f199132be647842d01ea488c680842707463324678811b0ca2193432992c30572137c54d4c8f885a03d4911808100be323c05084fb1a1e087c66a4c8f81ea08ac035805f0d621ea435e819904e60a2c27d920b189932162bc8cc881eb03d4329822d00de193418d8325195e01bc32680f5045a194c18d8325033e487c64240f581ea323c68648bf986232c4328864f0ca6150c45e88bf16f22a5405f8229199609140dc89d6991f046c03786510c9a323c20684f5081a1944327913924b2352420f841b24d2483289cc40d254d323e64780f52526046c328864f0ca602c405e8425253a4abc65d8d2d0a862de42bc927d15b634f612581da991f03d465d80f5191e34f488f811b0ca21934327865324d60df4853913924e60ae454b919b153549ce09892aaa273020402f80a10d5e1eec39c86e10d86046c89c9205223949ae07a811b00de19443268653241a34fc2a188bd152a2df415c866b17d6335269ecd3d1975323e07a811b0ca219343298c8f1a7232ec69f866b15360ae4669921d033e3252902d26b07c1323e07a808100be109c2158d2d1976348c19c822301421ac43d4872f18020e141d49204980314fc90247678f761ce2392c08b045202fa07accb30ece0e2c07a8cb1191e34221c5c6510c9e104c207916281eb1c943b3811b00de4a9c88f920d0c9e1944853808100be028435787bb0e72046c326865318020e2c93982b915364b34040811b0d5e1eec36182b9023e0324036806f021e03d2939c6af0f761ce408d808125910e2e1ca806d06660e2a600c64f0ca2429c35787bb0e72046c040864d0ca649cc94382b915363004966d27725994a1e03686af0f761ce408d808100de2fac94352738d5a1ee434d805f24e54836328864d0ca6349c695866b1536231415c8ccf17d708a432786530116076c3a0c24d017d1c963b3811b0102017c328864f016202f420687411a12429c2158d0b223e30c405086ad0d5e1ee43dd86a50e720f840028beb0e4a332a5f5c64f0ca633f40ed920d17d5323e3278651214e19640cf8c8717e3206c2034741881a1d9c08d808100be1944326864f0ca62fc488f80a10d5e1eec39c8c8f214e4b143a092c9057249dc54d92cd8cd634ba964c65907c24b248d447418ece017c08d8bf1081a020488f80a1191e1d041ca80b706660e3a962c6af0f761b843618081223a44e493592c48e831ab43dc8741081a10ca962c6af0f761ce4206811b01020f8488e4c8f8236194432686531a4e32dc695866b15360ae46474bf1881a02f405880810c9e194c213842b1a3e32dc11180a10d5a1abc3dc87bb0d4a) (q (ReplayFast.packedGroup 6 0x2f432780b10ca201bc096802d03be032489385fb0bde0a940e184250d69218e2bc8c388d6b322c20680d312f2017c35a8bdb0106028435887a90d7a218c02f854318a61bd613b81028d6b103405e80b100be193435f8d331972219c623814f01061bd20e1d1270bf617bc1528653017a193c058865100de04b401681df191603241d1840d00be2aa435a81c301061a0a554cc8b00be19346a48cd5198231340418543029e1bd613b86f514a51ad6645805f0d6a2f6c0418aa897b733642a18ca68d6b322c02f8bdb01061ad25edc64d19b2329c61c866b04ee294a5e9c3a3081a034c02f8c73044e2f4c91191510d052f4e0698c7312f219443268c570a862f6c8d0842518da2f4c8fb4bdb81a6497a5e9c0d318e6315c2a18227081a017c3268c6d0cd6234435a438981a601bc5e98389254d2d7632c919a87130e24069806f0ca2193432980b1081a109c5ed8bff18d6351c6969127025a021462480c908fa2d7454382e918012f6e069842b081a02dc058822f00de017c328865317b6319c041821f224e04b40508c4501921ac43d486bd0206300c13b8cb697ff034c2168427081a02c41c4822f00de1944326865317fe219c6348d2f0106087c893812d188e032423e8b5d150e3006173919897ff2ffc05b80b1045e01bc32886531802305692b812c98032ffc91180d3081a316410f87a097ff034c2168427081a02c4117806f0ca2194c6008cb910ce31a4697822301062ffa600c42d081a02c4117806f0ca2193c3298c01224e04b401681df182a087c60cc223194d305619c80850746017c35f80a10d621ea42e1872f18a20e0a600c0d3081a315c11186bf0a7e31c21c4c0d300de0e245e9d12918c10f7e043840687134a9c069842d0856109c20680b701622f4c10f808300de017c328865301421ac43d486bd0712300c6008c6b1a8e449c09683df1891300e069806f00be19443298c67224e04b4622802d0192040c13991f49803034c037805f0ca2194c3d08c691a5e449c0968c4707bf032460a438997a6020c10f840d00be028435787bb0d0a10ac21380b107be300465d83891a590f7e04180d312f201bc02f86510ca6319c65b8d1f025a053c1ef80c901b2004c01b8c189803034c2168427081a02c403786510ca61e846348d2f19722ffe893812d188e03245fbc27724cd2f4e069806f17a6488c8948c5897e7450434d483581a601bc328864f0ca63184665808910692f4e953822f0162109c2158bd317b6219c1118389810a1034069805f01421ac43d4872f0f4231ac6a38c01224e0e246244bdb81a601bc328864f0ca6319c41a8cce97a7034c03786510c9e194c62b8835194d219e069806f0ca2193c3298c6919a220d68b5812c8f4302145ed46e599a2487464846bf80be0214348924a81eb32c461886510c9e34242a18b7881a720d407a80d300de194432786bf1a46429c696841923011afe07a840d254a034c20b841d1a5a4aa469c438b8ca2193c8b1411b9a46429c69640f581ea172408d838b01a601bc326865304760c7c35f82150dca09cc0408cbb05264a946248bff1a8e034493346e583460e2a35fc38b01a6334c0458c030dc9046e41a80d30102017c1c580f50f42488c92380a10d5e1eec37086c30d7e3434069811b0102194432982b910ce047c00680cd037e07840f281e318422fdc64a92a500aa02ac04c4863a33a331241ac0f50b911e861c580d30dcb068c65d438b81a603d467240d381a6104420a840f07161b9488e46ad857209dc4fc40d58ca2193c8b340d381ea1724356806f0c9a194c069823b063e035495282851885035607a80d510c64afa06acce108564afa069c6ad01ea046c040805f0f42034c91192a5248e109c2158d1f1a1232bc66740d38d5a1e845f986ad0f42167c07a811b0102017c32886430c9a193c329821901421abc3dd86c30b9a153441a82b9152e2a6c08f80d501a62a5428386150a8a2d6692d8782906b1ab43d0883510c710ac95d47a18b3e03d408d808100be1944321864d0c9e194c66e8ce1214e10ac9198ce3254a331c9129271152e2a6c050857b152a1abc2e686150f7615342a286c30f06047c3e080d501a61e82356c0f50d5a1722360c66b0a862df2356c6c10c9a193c95e86c1254a0e8c07a808100be2d6492480a10d5a1abc3dc87bb0d361b0c4318bd305722fce0d18cb097a7046c040805f023e000c03848638102017c07a924901421abc3dd86c3036e046c03786510ca64894431811f019203449024b5996b21b0441ac64d0c9e341c41a4b5981ea33746638ced17a51b0607a85c9084e10b45f99223017a0e8c07a811b00de017c328864d0c9e194c63b831f04e60a1414986c118f6085461d8b5903762a1a63dc3a301ea020402f80a10d621ea439786bd241a30ec6808c7f24fd30ee675847d18751b061be8cd519a230e419c913508fa1b0439a838298ef0e8c07a808100be31ec2138bf3244603d408d808100be332c6638cd1043246425f9c0f50b9210b407a929101ea2fcc0db8c7722c208746554c7797e601bc32680bd0ca6344c18d8427074603d4040805f01421ac43d4872f18ee31fc67c8cb898ff020402f80a10d5e1eec39c811b06720f9c8ae81b9191d31de05e805f19c60ce41c18cdb08fa46fc61d4bf38ca602f405880f50102193c5f981df02ae) (ReplayFast.packedGroup 6 0x41c2086c5fb0bde0354152806f045e04346308c69173e316403380c5056a10ac41a42b598ae30cc13b86e30af615d432886430c9a194c0698c6718da11f451d89f7146219a415a8388821b035408684a900da10ac8be822f0cb20f7c062838a895317ec2f782a50386454432880d30952342c6588d091a1e310423e84ab1462063c5ab44a981a64a9c15c840d22de1ab492684a901a232e468f8bf71a5d1ab6328865313f2323c6608277189912a620684ab249a3304068886687bf17ec2f782a500de19443298ba7173a2ecc27786ac821b08bc2fd85ef054a01bc32c8ba9199633446538c3900ce031413b810d08560e2e1ef80be821b30e432880d3199e335423e84ab1461035606a810d0dae12a437a917d038649448be837d0dae454445f88c324320e2a461c2b90c9e194c20d857910de234245fd17d0e5d1bd646180c50c9e194c37a8d0b1962342461888bf0a8615e455446f58ca2193415c8c011a664a5c33586f49803194432684f517d70ae4326864f0ca61cbc2bc8aad0cd63472397cd4909f634fa36bd2790dc512a606a810d1186103405580690386454432886430ca610bc26c917d22de1b5c6858cb91a3e34cc15c854301422a5435786b10f761ea494f872f09520e1236bc10d22a20354217917d0386193c32986d717a732c46848c310a8615e45aec0f51553047455246d7857245bc20688d1081a02ac662814f01421abc3dd86e11a3110be217837d0dae25e690c8d2e8daf10340e186d71a1e33046a4806311a348ac60d46d7895613ec36b48c380de19443278653174e2ecc5dd8bcb057215e454b84ef22fa345c5dc483596ba02fa086d2a703860432361ccd9199e2f6c92740d599a220d462c915101aa194432684f519aa12ac93640d599a2336420d8ca700c6070c0508cd90836329c031806f1752031435887a90e5e035489c833917b6334c1c28395072e333403dc04d00f5035635787bb0d860354665483580de2ea40628069045e20d405f8027021d20d66688cd3081e329c03181c322a210b421588350141218e023913e906b3344667833918b23354255840f22a2230a0e1c1c3043e087465841c39832332a086c42b22de10b4206915101421abc35987bb0f2e1b0c38d810d03851e862558d00821b10b4055806900de1e841398835021a2e7a41ac0ab00d201bc41a8bb3021b01cc00c810c906b02ac034806f021a0064605807309dd1e8621687a1235e31ac27d8c6c8f4310b492844a9872a01e20e1c6af0f761b0c6658cd118b2335406ac4ab258d034e21692a680df01bc89480d5038601bc3268653046e0c7c14280d318bd0fe68f59241064a0a820e1cbd309520354069806f0bf617bc3268653045a0c6c18f832523b20a820c9c42d2549046e20692a481ab034c06a8bd318c1035608d819301aa172421392a481ab046c32786510326429c1ee81c3257603520e1c11b03261e843278651011a01bc2fd85ef0c9a194c2549127025a0a9401783f9038610946248cbb1a7e34e413b866b08fa28ea3d0c0d300de109c95b802f222647f237ac4f51a5d1a464318c528327064c08d85c88327064c952811b17a612a606991fc871312a48384193823601bc02f86510c9e194c05880b7017a10342158389224e04b401680c903be1ad43488ce11a3e311404280a10d621ea435e81a30206064c65b46918236194c05e80b10ca201bc1c4812d005a02dc0ca86908d6b49249238cc68d23046c8b29121081a046c93887a08713034c215840d18b631a46358c6704321e8208dc0d312f201bc02f86510c9e194c1c4811b18c230c4044812d238600bc3488083044215e468590a707f234242068d0d07464492348c11b106a08a4665411b871201bc32c86510c9e046c348922322521ad404683f922864ab2348c11b01a601bc328864f0ca61a4437a808d214e0fe4633802f02591bd63488389023601bc89480d300de319c35a806d17d51a4608d806f0ca2193427a8389223e046c069806f00be1944326864f0dea0f7404683f9005e0ccc1a0911318c631cc6369187073a107c335838511a21a4237ac06f0dea44a45544bd380de44a237ac389223e01bc894837d22ee034c6398c5718d2150c35f46b581a649ea08dc38901a625e4328864f0d6a1bd49118c8b17a630ac669857902352f4e05b92231552449c3288653016201bc096802d01922f4c20691f504e634e46248cd308fa2ffe04191989553034c63546f581a61ad45e980bd01620e2403786510c9e194c88f8aa918d6449c096802d0192077c8c786f497a702f405880d312f201bc328864f0ca64a742128c6b1a5a04b42bc802d03be334a554c3890d6a034c3268d3f18d632ec69c8543224e19ac624847d16d11ad605e80b701620e2403786510ca61ad45e99223191630545544bd38d6a0e2488f840d017a02c4037805f0ca2193c3298aa9224e04b401680c903be1bd41ee90a7235232dc622808310cf09dc8a946f5881a034c4bc805f10ce020c05086b10f521af45e9857919721bd46234bd380be314c37a8cc490cf103405e80b100be219c6538c39010a09dc050915523452aa620680bd0162034c4bc805f0ca2193c3298c6718e6429c8d08c69243a33f40ed808518aa2f5c0f080a1007245ec04846b5817a02dc058838900de19443298bd3025a00b40ca81c38ca6))) (q (ReplayFast.packedGroup 6 0x4b400d80a700e504b60e1922301aa01bc5dd8ba9025a15e45e54195838601ac06a8195018a16920cac1c301aa01bc5dd812d179601bc9118ba90836087c8938b9d00c2021405086b30f2e1c6c10f806f04e60bc43358bc5027a44a2096c22b00d60224328864d0c9e194c2e08195017600b409645e780de2ec20e1c0d5038601bc2f38bb28387035489385fb0bde0a940e185e7818a019c2d2c0890ca2194c8f7438980c2018c61b41c3822e1f5c893808900de2e9c5dd8b9d00c6088c042827702362f2c20d85791752472490e8cfd03c22e8c0e18b9682370214031806f0c9e194c1178bbd081e028435887a90daa046c0c88147029e077c5d4411b845e01bc326864f0b82170c2158bc90a7e2ee206ac0d52446046c36b83892446318462c821f047201bc5cf91b718b6179c63380650472488c62c915118aa078c8ae4389823603540378b9f00d603140c941bf8472483a0c9d12f2275046e0c98d0b01aa488c8a881bf0b92046c91186b50bce342403280a10d5e1eec39c8339254a10b468784ab07c1064e32d81bf065a0354911864d0c9e194c1c48cd1057229a453285a5032634cc2d08a628953103c20d8d3e871306fc1c485c8871b029c05584f4871303540df865b065a0e24911806b0cb24a94055842d071a011c25485cc8713488c1c481930cd112a62548074837f32cc0df442f874245ca0dfd25112f203540df842f2446454415b86c1081e1b0a360cd390d82334a361cc8b0c9e194c36184fb1a92335415c8579029621bc370d1ab038906fe06a83df24461bd437285e70dc206fa37ac21f24a91b96115840d23a11b860328d2709f6348a2f3c42b254906fe15b922322a2179c32885f70ca6028435787bb0dc2170c29986e51a72334c64a84ab037d1b9605086b30f2e1c6c27d822b244601ac6648cd4837f0ae40a581bf02e22a4a361c4fb19351ab6045906e8d23019c0258074895b12b48384689a2b646d207ac08b0cb6193c329914903b5035606a80f50b9119a6037864f0ca62f2c5d485790572299207ac64d0c9e03d4333c0b923811696328865314be19345348cd71a5d13be35980a0871b196c329820d22d20ae45f1838d095647545fd438d8ca2194c52f438980de19443298ba909de0ae452f40f581ea44ec15ac04700ce44fa07ac6510c9a1a241ef40d58c9e194c06a80ad017203d46308c6918ae02140318223056a1b5c639921d19fa076c20d8c5517ae07840e142b5847a344462b806f173e068415b8c5481eb035415a80f500de2ecc05d80b30cb2100c19f83c307190ade02590ac856b03d406a80b9015a01bc2fd85ef0c9e194c356911f056e2eec65c82b5054a311c13b838919a2077c33386911a610e2665c80631a660204326864f0ca60ae40a78a0313fe16942d0912b03210ade32980d50172193c056838903be076c0f08cfd243a1ab407a8081056d0e2606a85fb0bde0ad415286ad01ea0e2405380b32276011c2bb85c4856f19a415b442f80de2f2c2778bc5187e2ea467e842e8d8312ac61f872e8d5b491406a469183421b9215ac0d50c9e02e405380b3015a194c15a8cfd03be006c039806f085f04c45cb43df80de2f1427d8bbc856b03540a08659014e02cc15a912f080d0ad603784ef178a2ea415c8c8e81eb020406a80bb22de4a9c8bb911f056a342c6588c311a12328419c80f5188203441ef8579199630d490e8c87007e448a1efccb101764a9c6188d090a86193c3298b5c81eb02ec9538c3101fe499425580f50af204c461a42b58bde035405d92a7017202b42fd864f0ca60ad465c8d3323120f7c1528c4704ee27f415c8cd11a7a283a1efcd2d028213ec69742b581aa02ec953911f0bde45dc8b780810bf610bc152913b011e33f434882b507be23445ef43df84ee0f7c15c8c38856b193c32982b505724ac21c4c06f17520ae41c44691a2ee020403786590ca62f2c6628c531a5648dc13b80d113fa466429f83811a9627cc254c3cf080510be06a80bb254e02e4056864f0ca605042178beb09521b0c66a46698b8a199e0628023003615de1e48074895312a40ef42b780de2f2c20d8ba700c60ada254c0c506f910be03786510c9a2e9c5e58bb909de1b045e240d581aa0e2e67e913a86fb008c00d8072856f01bc5d38ba3172e088c0e1c03f021b48c404840d5a2a2194432680d5021a1b5c15b81c306fa10bc27a925086fb17ec2f782a50ca2193432982b906fa32e46238d3304ee280c33591111a5d0df615c837d0bf617bc15286510c9e194c1c5842f09522a5c348857904ee3312254c37d0716194432684f5095110be214842e895312ac926827719810e2e15c86510c9a193c32989f913fe12ac2bc92a11a91070e15b810d0dae193c32981c317a6342a0e1c5ef021a0adc36b85fb01aa0a9432982b9038632e46238d33231209dc4fe41c3856e043436b85fb0bde035415281c322a22fac8b682b9071245dc8b7838b07be234466243df84ee311462986910a8649821c5c0ab016e1964327865313fe27f42bc8cc51a5614fc20384031a96011c83b438980de193c3298ba7173a4acc5e542b7821a1b5c2fd85ef01aa0a94328864d199633446538c3919b209dc15a837d222219443268cd517c219ac52242b599b21944321864d0c9e194c6678bdb13fa28fc5298a4f056e12b433385770ae2) (q (ReplayFast.packedGroup 6 0x3186026907898bf180c84680330a16061262dc27702053156092812901ce1322629c13f021d0fe628883f898a3129c2764c4d805e0bc2624c5130c05311e312867a988b0d2c1a486028dc3020c10f82b90dc1310e5da82ba98831e4c3af84ae987f16e433d4c3b878e01d261cc4130e6d30de0619144986b00b40794c33864e198a615c2730225308628490b8983704fc1168325050e0c5260cc5b30b2130560a18314981708143314c03863a097c84f42f985f202fa5f1c14317c5300619a838297f716d405f4bf7948a0dea5f5c42905e12f8e11d908097c310a41c84bdf8a12164a5edc33f17af10a484a4bd384ae0aea5e5c4d708d92f260188182978b0f0484a4bc1a26e0642345d0930d152ef61038662977718143314bb988fa04225dac7170bc52e7e5cf831497670cfc1784bb189ae198a5d6d08d03092ea62158ba7867e42525d1c7890df12e7e11d867a973b0cd41c24b9b8cf208ec18e4b978a5e0dea3acc7590f292d7609f811295530cfc1bd4a45868a0d0c3014a3f84d628ee13d89f78e0a1be24bcc04920fd23463b884fe85470e54251429b853617d4151410d80fe0432461c64523091c36309870c8d7f105c35f48bf81064822437c08524ed1f36042921e8b4f088c2d347c980ca469a3e3c64523051f1632290688f87153485147c180aa42823ddd05720a915de03685768f73104494047b180fe32923d4c64b232d1e9e32591ba8f471914876479d8772425a3cdc653215d01c602f80708b07191c2c145818c8e16022bfc6470afd15f6323857c896f192425b44b38c9212ca257c649095d024603f80908383020c0e0411f8102047a1c2c06507090f8e04283e2870701941c1438780ca0e1a0c8c063032104260308108820b0184082410780c2041a1f0c08507c10f9604283e4838b020c0e243e7810a0f9a336c6450cd90aee32582ba896b192425a44b18c9212c215fc64b057d0af632582bc8cdf191433741938c9a064a3c9c7b10f451e163d887848eaf1ec43ab47098f621c223bcc7b10ef11dce3e087a68ddb1f0437646cd8f821b32343c7a90d0d1cde3dc92628e471ee439b47178e461c5a381c7230e051bce39186f28da71c8c36947718ee61dc23b0c7730ec11d663b987588ea31dcc3a846d18ee61b423c7c79d0f1d1e1e3ce87868ef71e743bd47898f9a1e4a3c0c7cd0f111c863e687808b3b1c842ce47998e421e6a3a3c7210e8d1da63b487988d1f1eec34746858f761a12393c7bb0e4d195e3e486568f7f1f1c32b47a78f7e195a3d2c7c50cad1e7e3e186568bc71e9c2f147958f4a178a3c9c79f0bc516763ca859c8d1f1e4c2ce40138d1e004a345c68b00251a1e34380128d0b1a1400948678572087c1764863846616cc17d81de906b0344081c06102051e8603591f48f2f19248fd46718c8a19c239fc08b21851ce604590be8e5f022c860471d811642c2299c6070a65163e327858e833701ac0cd419780d6065a0ccc06b0331077e04581de83af022c0eb41d9811607620edc08b03b51c6e045906c83bb022c0ee46818c9a1a0233ec64d0cf90b5632982d48cf7193433d467f8c9a19fa31dc6050c7511b6304846c8997194426545938c9e164a266c6510999133e32884ce89931944264411580d2045203cc06700f102660438098821f01a408745378c0e14da29ac6070a6911ce304847288df1824237446b8c1211aa238c60908e1164632785908b2b193c2ca458d8c9e163203ac06700e918f6302863c8c7f181431f42db8ca60b6a16bc65305ad0b4e32982d28e33022483141278112049a092c089024904ae044812a89a31944268438f80da0e3a1c8c06d072102861ee80a080df01bc8cf46fb868e422a37ac04b20f51bc6035905a8dcb01bc5e546e380de2f1236bc06f17811b560378bbc8d8b01bc5dd46c380de2ee2360c06f17691af60378bac8d6b01bc5d446b380de2e9a358c06f17451abe0378b9c8d1301bc5cd466980de2e5a2d2c06f173d14c60378bb2883301bc5e443f98a1e00ca1c9c79d0de10e2e1708208871304c40978e1c825b020409642f180da0e4a0e1d1570e3104b608f812d0389064e2d98680825b1bec36240d58ed21c72050c0730bf617bc050912707f10286039864d0ca6028418b925d014204b406a8073045a1934329831f0ca2193c520814316f2063c90040d5825a1b8c039822d0c9a194c05080d4825b01cc05091e9025a01cc116864d0ca60c7c05d92a6825b321429840d5863e050c8f487a08143035403980a1025a031488b8688825b01cc88b886282371c8439f40d58bce02861c5865300e608b432683250636029c059819304e602840398653045a1934192831b0286029c91f8389010a01bc5d38bc51752106410e814f04a207848d640a18716194c039822d0c9a0c9418d80a7015a028412880b3225e196c15b820e814301bc5d38ba9043a15e408d8bca80e702842f3807301a9028606a806f0b4a035403782f1025a070c91186b50cb60cb406a8073010a449c0378b9d00c246f45cd80cb225204f45e2841901421ac43d486bd0206041413984db248516960398bb285e301cc5dd41c381aa449c2fd85ef054a196c096832d055101ce8e2806700e6029c89441958196040a096c1c301aa04b40378bb3238a01ac855412d81aa070c035819523ea00b488981170fae) (ReplayFast.packedGroup 6 0x10dc8748454a4070054011920305514a5e0358067252e4a7479dcf3b034e363a94ec06b00ce06840d68da4a52f01ac0338dff1f5e067c7ba52938c4218f42b4806d1fee4a4640a87f90702200a947c1a3033e3d12946c19f1bfd4a1e0cf8f50a5070054940c02303051d6630d875921ed49fe2b18182a4fb01ac0348301053549ee1e88078a4f341fc00d819aa4ef1a8439883a3259549d62fe860102cd49ce0ef81d904be49c616f82d4a4df04e40875257866a0e641c14047808e495a6a2c04d1a8949b600e8025005600c482f846ea4d710ac84a5269846e4ae2933c0ab015219e42e052658c4a19f2262c4c5221d1cf61f185ab0ed21cf2931c4ab023d4986113928ca4bf0d3c301525d803603ca92cc21d0321495e06080748dd3070437487990b55470e8e185aaa4ab0de402a8534a4a31e943c7857ca49f1e0437c524d821e0a92889c2dd222549260788948a48f03c43fe524580d6483c01480bea4871eb43bb851ea1a3192412e811d21a1490632982dd0cc548fe0248076a46f126438552338bbe09ba915c357237f141428f45d38ba617548df52258c4a0c0433f521f8c1a18aa38ec50917be1c742c6521d87e610220e5c5090396163a1b8c4dd095d0d861b08371006548660c78f96a42f00d4086520d892e32c2905c52f080948263aa8480a2ef0b9c8bb4e5583d63952902c1710a4d480619c9122a3fb00a40cd51fb8ad218f28fbc2690c0541de83b90eca3eb05d413747958f2a1d4422a51ef89da064a8f5c4ed0d0147a62cf866ea3c70dac85c4e7b9cf604c470a51d984da475638187b70c5d47460438017011600a40c1820ea39714848e4c77b0dfd465e1709196a38b095413651c38ed2476a8e0d0c9239d46de0988e0c9c6705d48354e299c5238b413b8e329a8f351c32b4eeb8dfa473a73cc6070cc539b63d690f9239d20362828520900f39e40988e79010e022c0978e108fe310e422b47e9815e00a40cd91a9100e39b43f48861004e005c07980a320fe1fc4406811d1dd646dc8e091a69dd70224775818f1031470613b819f0f5146de0438089026a353a736c80710c2009c00b80f3015e00a40cd91a90fd239b43f84861811a022426991b6900f200440387e8900303c440048079002201c12a826d0e021d4487688609cdb0974044880d04da047437c8e6d1cee465413b82bc900f097413687010ea243b440351bf88ae46f613691bb8e061d4a8dbc445099d46d600b802902f946be043808b041d46a605680270229469e04380891cee04d471651a38f1e1c4a8d0c7a50ef6147a73cc0870116022471781351cf1467e107919d802e00a40c14ce399c615fa8cbc0870116485a8c7c08d011630628bbc64b22ed1a5e30986968e0f1c3c383469784fa18bc34b87b68f63137425846a9806a01c435487b0a3131a5422b5187826a04bc71d4d179a2e1e7a8c2c6610661460e2d985c8a30339040988f0ca2fb08c48bdc15d241d45de2cc81b90f7a45ce8ca82baa2db058c0b28602a2d705549074bc5867e2f128b4c0d1225d459e09d82cf0249459630a866ea2c73fbc1d79004a2c310ac1c8515d845207d48adc15703ad1f2e3e587aaa2b314142924bf397e60e0a8aad1e30961004e08d8012a2a30aa431f514d80aa03e28a4c22d04a1450e9378432a27f15e42d6513b811608cc05f5139846e066a89ac0cb01a2382a897c061258144a612482e1224f02541065125842a052c0f181c0a243107c29d8384a23b04e406f8114820f4564083511782760b3c1198314a2270bd412f82d2a2230b9c830906721cd440e2818520a1db10dc2428456a18711d422b50c1886e121433884570e9a1f4207ec0d9024903de07e801901ed42fe3b186d319f942c61b48472a15f17f485c50ab888a1c2a851c44508d51c7611a871ca143158c31d50978ef21e32845c63b0be214ca840c56319b141e612a870304d541de3a887bea0e3134c222846c9977165c65d44b789c612da837c44508e141b63278662a0d3159485c50638d9a020403f8cfca0b711141b984708b031e943c785808dd71e04375505586e614d27e6d0c923ad3f262f0826c9a97074416c4d498912440a6a3c6d3026d34fe284858c9a7b0b9416a4d3989aa0fcc2644d338eda13fa698c36f217134be28680329a5b19b4695c59f0b89349e26e84b29a4702040428d1f9936347621c8d198ebe345e3a684569a2718343174d1184660c6a687c50d0a1600ca686c44509911d0612287409a170b7c3314d098b7602fa67ec0f1026d33e637981f099d70b0c3314ce5891232c2671c78f0f49338615f8cdda32a1b2a66dc1d10b1d3366284853299ab192c040808319a9335e3258cd58f7a095c8ca82be99a747c43154cd183a20b4a667c2fb1991333612585c899970b94664c5b30cf9331e12b82be998b12648694cc182ae076265dc0850106328265cc17103e132de3d7878c996347c43174caf8f2e32943af4cab886e18bc653c7ad0e9603c422b4ca58f5e18ba650c5050b01326e21c84b4992b08cc16791ca992300640be4c8f8cc2100a645c4d5099d0efe19f83bf21292d665ac854685e70ae41794c8780aa060a642c21905d931fe303818298f708648ed80d505d931de01d839d070a2fce5f9807098e331c47e883b31f9131c61ce83a71f9931b6262871898d714ec2d54c63818a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b49668ed09cdf1ecc31842a385462e5c1ce8e6f08fa200a737c069259a39ba6aec39525212e5e5cb8021002a443497680670d120a8c8ee841d1aba0e5496a8b9700d64bc41d48ee31d5a3b9470f8401210a068c75d5085816a02946198c0b04a13b960338689072a4b5401a92f31d764214619806b1d5a02d4052805d04a2170c0f08ee5044a0432842c46521094bce03581a31d594bc60338d62a5df1edc31852ed89f60a8a8eec2a300da477427d8ed6a3bb47745cb4ec58e0609c26aecb971aba47747634d5d9d8a019c5cb83a323ba3572762cb9700da477476252eba5d6371c1d98fe8a5d70e9c1cc8dc4a5d3184431752e7a1fa18b25cbd2cd00da2e5c9738ed907723b5a973c3a707463b7a5cbc06d00ce2e5c6b052e587464012971c3b91fed345669083af1a294b861d383a30752413a293c59b02ea09c48e48526a5bf08f40d192ba8f971f2c8f352dd85be049296dc6210c754b5601280150c12181c1bd40a181421b1294ec625253947568ea91d6a3bb119c8ee529b8baa09b2941c7ad21f2471293ed27d07720eec81f527da06a0ef481c4e7f9cfe04c470d41538262388a0a8c15302a21e225cbcd65073e358a151c067172e034c96a92cd05463592398c73122e2424c8ba8007020937061cd8de29b5714142cb8520990f37046d54b97a4fa4a6c1d3839d25062e5c3ee806b0046409c96c852f190d4b667b8819f1f594a6e069929b0fba4b6a942c39d20554a0e941928501a64b6296dc06d20694b66411855510294a161ca80d3253601b406984a3207d4a0e1ca80d3073a0ea41d39283094640b2941c3a701a60e545cb928507521f748274b978fba2e5c94183a91dc54b5e87c8270a5072e5c036806b1d52069c76e4b978fba2e5c0368ed6972f1f741ce8ed3172e0dcc96b92831d2d4b5e035819f1d592e5e1ca839d1da601ac7568b97033e3a5a96ac0d325354b0e1ce8fec972f009400a8b96a40704d40978e368fbb1f7490183af07760ee41ca80d3016e02cc25192c309da41c441188030ffa18c434a90b68fbb03ac90183bb07721f7406988231006184431887ad0f5643e43aa826d0bc211fa969c60d0cd94b2e1f9858ca5670814128520381a6480c94dc497091622ca901c06d0fba019c93e8dee8fbb034c3ee806707420e8c1cf82a31c053c1633c85c48fbb0e5c1d1839f072a019c3ee92031bc9381619c83e08fbb0e54069929b0936009400a839525360dec29783a3073e10c403392c31b224acc033806b1b4e199496592d30cf23c143ee8e04a5a701ac0338da70cfa170c0ce8dbea5370e7c05b80b324fa4b0c27692cd20e1381603580671b4e01747028f05044a4a6a966c021002a03ca965c06b00ce369c0348d750c4a19cc33b8f05259a376a963c7ad258343e413552a582e6473a8ffd1ff0c6135566a78d4d026235526a7c135025e353a93ec3952407034c2514fe3a59e371a3b5c6210c79034e3f992a5090601b40338fe30c720a9c3f2825501a61fe424c83d710061ff41a9843708aa1d4c381836b101e05cc13540d39fc60a9c95286390ed618140338021002a4b1c2e685c5064e480c12580d30fc2198c0b784d701f2491c6ab83bb1d393f8e952806d002a008c7f184990ff24b042b19291101e060c0b98f509fc749f431e9297102a3f8c03592cb1f294b4601d807106ba1c9c34e52058b364812954c2e104960cc293ed27d0ed615a40368025002a1fe41d183af0ac60dec7f4527d816e02cc03580671b36373c954927d09e5357e0368d5f07460ebc7684d5f80da019c6b083971abd4b3e1d183af1fd14b3613b884aa59714fc80852c98c460a9c31e52c780da019c95f9043077637c2960c76b00ce18f494b8fe3257f0e8c1d08e06a55f0e8c7fd52a580da019c96092a507b21fe2952d2c10ff24a9487892bf0ace4aa495752a5a58e4afc15492a4a58f4b04311863b0ad21fe2960d2bf0ed64b0c94b92c10c754b169548fa4a58301b4035801500464b141d192c11f494b161ca806d00ce4a446f752c380da019c70083a320794b062b1819f03063daa776c4791dd931de19a8c76a57f01b403392a70ad20f6295dc06d00d6019c6d092b99e6e06a47c152b1833a067c6df50a1a39209aa782c06d00ce38142a18dee8ed73c143b592b121414ace05b80b309e5428694b80671bf6005401190a1033e18ec93f8f70a143428495752b1a52e434c95352af80d600540118183101e05cc79e52a78ff2122c4015297816e02cc94b4f058ed6413403492a71e094aae393835aa5534aa43f252a780da200c23c9036a54b02dc059900b0c7e4a5e31084f28213064489b8108a3bb008400a80f8a1d31944871476b8ed643a405980b709e618e48034fe380da3fea3b5d0e9090602dc05988290ed623443f287f309e63f8c17287d50f453f8e7f182e70fda0b7419548d18c4618f23b5d0e909064a5c3b587e5054e1fca3b5c82911a2186427f876b20ca477433648d184e6480a3eac8d10fa937060ce8dc0a52714fc6ac50e9a52618e487487f3054e01ac3fc87e5254a4a9c7d792a9831e2052953c06d00d60ea40d38fa2a54b01b403580671bda37fc6d2853f102943a694986390906126487452a385f64a8616e832ca53f473c3f64ec19d82356c0d38ea2a53b01ac034830b04be0a92874c06d00ce0f5c1a987fd1006) (q (ReplayFast.packedGroup 6 0x4d4e5b68b931a9318446a4535186da102a9a7c49301e2115c3a98703238a284287ec48921f94a0e9419060a69b1d4c38191c4a6974bec5b550fd84aa03c487e9060a6930ddc9a3c17b0a694d162b2836b07ad4d0e3d791e6a683177c136533fa19209b23c9c7930f194cf60b48270a6771dcc3d691e6a67305cc63453378cc607dc1f592f2820f018408351098a7e442299ac6450ee61eb490f533389261214459533181e209c2997cec709f63b2a996c0f12657116c8dd8270a653491c98f48a181e24c7a44ec89d11b2304c4504581a652191c2c08b2d09162bea994caff09162cc2992c2350b8d309e0ae823103bd30760c791de9827006c00c81df0172049246cc0a9014e077c016812491434c9426a840b113a0fac32888a10c0e0dac33182e103ee23644924bef8c4219fa46cc08d22ce23649794be981b203ea586c491092612145864bd18922121449b48d98d0219fc310823503be126c01680fb01e21eec98f48a1811a0fac8b3932509aa102c44e83ef0ca20dec45082e103ee2f4497986810cfe188411a860b03be00b42e680fb07962fa498f91f92492253c32388d897d3253c5eec48d12892f461f5808d22ce0fbc1bd92f30d0219fc310823503be00b42e680fb079603c498f84931261228604691670cc6228411492f89143077c01680fb115204d4450489da64a13541f583ef0ca202340f082df02460b3c0e686630bca19fc44e9327006622c62058059049a0842454cc2709f63072450cbf509f62fe244ec01501f601b4035806900ce0174303860517a2228432388b101e2229444e88a91136183446cc597196122c66138c1d182630245cc84130446485a450c8a111b222c407884df184d2f465f48bcd17de2fe45e88bdd083a032c23e8223225d4c9626a83eb012a4c928d1d1a30b054c9e0e48121017d4c960ff81f90ca24c92820c5a120814c96046916726474be43314d4189fa35028b3c23322ce04ec01080bea643191c2c0c5970b014c7e76f84fb1dcd30a67e48456983f03c46a38c2909f6307a2c0c5050b01338653280f104ae338409b4d4781e2351a98ecaf315e24c0632292ff8c1a32c28f8d1f10c614be62f292f58cfe4bce68385c89dc308d42e4445389fa114c27c90289a8313ec6a0445388a613e4770473d88361cf2888c61922211c36325870ca487153c92152198aae4862179c21f05e531ae20f8c6aa5bf17fc9804091807e024293cc22b24f137061d48dc0a457165c915521d89aa487225bc43d096d22fe10f88be90df106c43747cd882e1f323e4c2210f9149be0af92fea4d3016497c5223881e4bd28acc13d25e533b609e8fce98e7030c96f4c698b2e4562633c13f24d1316606f926e9737050c5cd419580c206523cdc2dd0f35315e040864f0ca2021463490a718ce020c62c922318ae33b49888c72a6371944329812b005e193c09480bb256a04ec03944c5827a131298cc13d18d91cfe2c3873e8e3708c438d5317868211c298ac4cb0c02427a989c0810106331a7a4c42d1b7708d405f4d8d9b7636340d18f489b7706740cf8dbaa623150c40b530f88520efa986c5f505a533e667c8790a617097c14e530986024992983c55302e2166c881530584560662981c02d0032060a980c2d505b60b7c39f5299833208e494c52ff8506065a97ec155032d44c68988070a5c310b40a1867909e149660a792589723186c3088617172149f61d187dc8f8749f43e1479da4fa37fc3ce8e02a4fb4b8493e52fb81e24302262c0e709894be60fa852f02ae060297bc445099503f609e80fc821b105408651098c1a442433652f5866e0f8295cc31f063a0b7484f473982ba1ce2948d2b903464a42623c31b188e0c52979c425098e13c214cc50f07e21632148c08d00d20a6414891050c060d3c01952f1890a123456452ed8be217a42fb85fd220a484296fc1f925bb014c04c52d58102034489152bb818a49ea959c07900ee02ac953c01d2129490e3078503248618b244dc493091a226a8eec4d708e1443621c84549abb0c942e642a39aba0a8a842c66d20ce18ba7e7c4c7024d3c8e0be85349e331824302849a9cc316bc19291dc9cb7113c3014e3d826a04bc71e4d1581a6208a632c5f30c020a925cbd24102491f763ee83af076a40e23eed01d07764082151cb97054601b403581350fba3e8c7308c651036067c7b44c6580da01ac7d181a31f9d1f7615180b300422e5c1d78c65024e04d43ee806d00ce1b0c68a8bef21c5390e26a84069a2b1f745cb8e430166008409384d500da019c36183fd1a2a198a721c0b30042049c26a806d00ce1b0c1ca840325aa198a632c12f00da019c361806b18ca480c7898f1d1e46100484281a31e311f763ee8e43054601b490186610cbe2e5c03680670d8644349538c332565390e5cb806d00d64aec96e8e511c86068c72d4e4380d601b472886610cbe019c36180b5014a30cc128819f0402390a3eec06d0fba3fda96ec13505454aee05980a50042005496e8098a56702d405292b2a54f4b7c03692bb2523067c7a347dd89f61f728eec6650639443600a8023177a05f2772d0b91da317f42384d5f8b3232c25cbc06700da0e549538def0946034c27d8dec85470a8c5cb92cd1abd37061d08dc09abf019c6af8d6285473b441d782a300da4b3476b409183d60242768c2a3172e) (ReplayFast.packedGroup 6 0x429c0f081df003600b4018816502ae03ec95a8535015602ec21383fb07fa01d42e481f70496198c18d86890daa1b948b7911f0cd200f4086536da6da077c05e9375a56a0d3c1a090b8a6e34dc40ef8233046a1a029b8c64d0c0e00c40b28157256a14d421383fb17694c961149324a6db05940ab8532a6d308a4770536783be00c495a44b7896e2cc29a1d3430fa14d7e078931ca69f04e406f8126a63b18bc614c7ad21f21d2c61452f1a376115a86bd05921ae43b294dc645267543563d6862ca1832e4c5bf86451151346668f843909263462839c7730f3e1eb4864929b0c592b6e2488d1d1a3d22a68398d1e88a71e343a6878508b2115c1cc854482a71be413541458e9e429c0db83dd10c605141f484270f8619741ff83fb0b9217140fa854d02a6114c6538565093622a43dd931d2182487c3d6875d0f164d8456d905915a1430655d8aed20822b52653c8a921824c845618ae715b2124c65391e6a1834c845744f67a5ae1eb276dcb931702124c3188ca78872329a454caf1158e2bcc4548adc9a3f10e41b848a988720dc430690d488a706dc61f85f10c4a14d4454845326e922a65638af115a610dc9a7415383ea07340db83dd0ad2158c28988a91a3e4dd4329845302a6097c3118edb0c05347e5638ae51ece2ae2454c621187d1f0e21383e9017602dc16f8653266e172432982df1776218c0db83dd11524d7c73c8d1e8f3b1f0c3ce4ed588723b5464d4d1fa6ea099c86092711a3e4bc42498ad4a1830b948604d1f822e347a9afc1f90816194c16f8e7906a6194c16f8bbb158e2bc42498ae501e205cc9954ed5a1ae1152454c1f90816218c0e681b7011a0f74019812706ee015c32982df1776198c2e285ed0a9a49c41728ed5264249244545337a2e630fa98ecad715c22bbc55e838109b640f290cc26724e222865f488a09dab2b1c76a91e0a18343049ba51e1970210e499b50c181e24c8457490c1159d3b569a591e10f953ae626e87ca828b1d3c43181b7011a0f7495a8025005e00741a7834101f648640a281f50e8214d4997865d263a4d7c18783091daa3ae29afd2b5005e007407d8341039a07240db83dd24e249cc2fa867f1daa4ad41a08eb8a63b4ad41a0834f03ea14d412681f9069a4c749af4581a3f24db42c0535fa56a00bc00e80fb0682429c0db83dd26be4d9c9ba81b707ba054a229d32115b2283456780f1238a4da482c415388a64c8456c8ae91a3e03c426e81529ecf0d5c0b98f6709f63d8a9afc56920fe0f5a98ec62126394cbe95a834103f2102a0a2d2190e9e4ad41a7834d028a181c2e492f3263a17d433a9270a63b194c98e4145839a1d3c95a801d0306051298ec603059619fa93fc653061e4bd20a2c3dd0e9e218c95a8025005e007407d92190ca60b7c0e6927f042202340e48095028a02fa76ad37508a603c49908a0d25062b9a75ccac715e22bcc5728add092603c426e931d1d36147476a4145839a07240db932f028a0c240cd82ab26ea03c475c8ea5033a3a3a997c1cd039206dc09f927305564dd4078932ea4ff2eec1ff821124fe173290cc74f256a0d041a7834d10c6194c1ee811705a20b3c9af81f903ea14d498f8aeb8a6a06dc205865d0c064dd4575802f003a03ec0db937095d700bc00e80fb158e2bac5798ae515ba137407881731d352bae3408625260a170c1558af115d64864508531fa56a00bc00e80fb06820d3c1a681b707ba18145f786031a0e17142b4863326e6160499089488b0347e42c0931ea6eb2b1c9908ac2a6e74d9c9b8c4531a3d4d7e3a792b5005e007407d8341069e218c0e682df26be08449b5936fa172158c2b288a0a2c7458c6e6536d88a64c7a68fc0f12642347c56c48a189461eec4508924a6d74d9495a5369a1921d7a9b3cae515e62b1c56e8ab901e213741ab8ed4a6cb00740c1535f859e0b7c32983ff26454d6e5748ac326b62b6286ad0d50c594d6e85f8d26a5eb19fc8b9c5e50cc5218e0e682df049643948b985c925ea218c68352f5849649c42fa92f4a2e70b3c19650e5884e172253dd3211541227666390e5239d1d3e26a889d099610d42f585f30bfa4d543a784d50ca20f7453d9172976b17240fb866294f742640db86630cfe19ec0fd82e50b3e2b1c990935b0a66158c53d864714b62b24562825717a618445da4a7b8c8e29ec5998b2f04ae2f4c3078bb58a0e2ed29adc64714fe4d7c9ad8b40a6c70e042a24c438ac614ca3a7c89d09aa132c2f58c430e9e45ca9b0c5070b42160a2b7d0650f121efc2b7866ca6bb198c0fb92f2954f055c29a474fa6aa135426585fd0be617ac21a865107ba426c0db86630cfe19ec0fd82e50b3e4d7429a853306a615342b19361090a11543a787490ea21e3c8ca87b50b062f4c2e885070c562a9a9b0d36101e211629b0c74f0e921e3c8ca858317a6141c545535da6424d729afca8916be2f4c8d1c50723454d763238acf14c22b8c9adc25717a6141c30d8bb4a16f0d5c85b53538ad21732621c89d26aa135462184caa66f03c49a94c43988617ac8b9c4d50ca24cda05ac0b50065310e2fe85f30bd610d426a909b0ca206dc331867f03f60b9462185350a66158c1a98ad301e2352422c8aab0e92095c8b953598a3a1162621ca6515a62b94575864b04ae186c2818c42a6af0dac29a535589aa132c2f586511a15))) (q (ReplayFast.packedGroup 6 0x4266226812309953f260b991029c77194c17d92f50cfe1304601c5f50f352fa62a7862c91431c0438187510cae176422c488386161f1e312867e8f873f2422c4633886e345a0a2c3d3009a0f6204ec2df013a18cc44587c711060ffc1fd820f02f6051405d92b5005e0d3c07d936e828b027416f863311161f1c44183fb07fe083c0bd8be902f2009404687c3028a0fa42e280330ac6159413388a105b12fa616982d70bfe2fa49b7488391061f1a0a2c08d084e08ec0a247c7813a18cc445802505be02343e383ff041a083c12293031c76426460180bb02764ad485993649807049c601509985a60b5c1329381030538ee16f8e37061e1f0c0938c3f0bea427a71bd30d0cfd307e570905915ad1f1e3e382df013a307c09d8e36983f0b7c60f82d28f8f0b7c04e87c71c6f427c60fc5ed1a151f1e32982df17760274319888b022e4e040938be9005e099c95a82d3266e0b9460f8ac715822b0c5658ac909ba165c3e34c1f87ba02740168e370306083c047935b0b2e307a71bd1e12696124c306935e91170b7c329824b0412083487283ff177a4ad42f6802f05b20b4c09d81268c67135431988838c0e342a3c8c7410f2205e41044633813a0b7c26a93150242048c1f583ef0c66220c4454cdd8aba329a445cac710fe0b7c0468741028a1e44104815902d20b4c11d85cb0a9a329c5614883813a135416f93150c66194c5dd8cdd002a2fa4445933300da019c00a80232652126c0c1820f07fa0f5c2a6888319c305cc6534cdd811a02741f584d505be4c54090812307de1d043c8820902b21f0c1694ca78c8e2ed6282859715d74244290488584aa4b1a3e1c74123ca05123c8c7410066025c106463389aa0fac16f8653011a426412591290bd617b4104820d09960b4c04b812105ee4a0405f44538c8e14142cb9250828b1d0489380be813b051404e8452828b18cc26a8651028a02741ee86070f86020403f81b7176a205c2cf85070b061e44369871726261f6e67e885c8f87020403f88a310e633f466e93128c67051404e84d507d6023431983dd036e1f0c99088848f87020403f8ce1114518ce3289099049617ac26588d922ce4be22c0c08100fe230445190bf1935027604e87db27020b3c2c088630c6602ec21381270b8a158c2b292188c6718cc1fd87db10c64e045f48581256a0d3c9b746338b021f6c3e192b5069e0d049c445818b0202763ed90a7028a02743e18633256a02548c9409d8016000404e808100fe0ffc1fd8e371c7638d41cb84330e8a1ca41ad80f701e2382a319c7db004a0b7c0e4808d0f864cbc05f927f25e516063ed938117d2218c16782d1028a06dc1ee90df0cba0fec575802f01ce4ad421386810b8a1534653865301020f742b490c50c0618cc9b985812642227a575d0df07fe218c3ed9381059e0b4401281cd0ca60514040808d024e00cc05d932303ea4c7c1a7834d07f60ffc1ee8aeaa64702ec0e682df26d6084286fc7db059e0b7c32987c3256a0d0420581f9264522c605393848fb70b7c32984d51cf21f6a3efd0df21d91f6e9aa812309aa0fac1f781cd05be05140db808d07ba1f6c0199327012e22c23edc7db26421f7a9cac7ad0eba41629c9d1d704da09544fd53919ece18ba9c7c4d70c12342e3298d0aa1f743ec3185317811a00cc0799316a71b125c49d538b81760c729c4c535270f07f42055385824e02ac01792b4a707137c5aa5381803200749bfc12701764ad29aec01d0682304a652c60d1949468e1708bba982711c4552c0d901e52a3626b836926f203642384a7b89ae0fac304865126ba02341f5844509ae132c9be88d922ce2fbc60986092136045c32881b707ba4bd434081fb0cfe167c11a85f10c16077c016937920aa29ec5469321156a125c31787ad0e1e1e2c66385830a0e2a72546cab9151a18b4317855b091e2d82546c7ad0f661c3c3c38cc7151a2a7c55285510a064d8a53dcaf114f64c8466391a3170d4df6328937b89ae182468548918546224243ec2a310f94de626b937786d203cc23853718246073426b9327006602541ba840aa6db0474663536781e2435a9b0c13b063534ce3ae8d32a6b303ac1364c4784aa09ba012c025188d4cc62468b2c9943165c650511f890a2d8a86cc2b119013f36017801d01f1311e05b92b495430d3c95a474f8e8217220a2c74f028a114a25bc6470a0e183c92d90d488a706dc1ee911f188e12dc9908fcd08a629fc5a3811d198e1c543b08d2688a7447c62384b707ba06dc9908fcd07ba06dc99080f121b210e462383dd1546114c68c8aa088a706dc1ee93710a9a15a454e8a710a0e18542d0845326c13f360db83dd166e2a4c5bb80f116e24d847e6878c896f311c88f81b707ba4d9c9988a8116a2047466387150ec212da998d11f188e4d9c0db936d07ba03c486c84390c922ab45558a9f26621eb48f3854f15494cc687c874b0ee64d64998536d836e0f749b8843901e24db486cc11d19364364663536da6da2a7a9b8d16f0b894db62a68569154a29d40b9850306ae148c22c87510ef94d9e0db8a9716762dcc5c080f126ce2dfc903854f16f14d9e12b826d0df246545e982e505ce2b7452082e104960a9c1944c47a2de1a0411981df00624ad405d8ccd188d45be213823526cd447e9b8911f017a08a4979511fa6da15949b88607184e) (q (ReplayFast.packedGroup 6 0x329a454c3dd171e48ac2cc86470f7a1e043cf90c901e222a43c29398a45703c41ee93ab07ba4c840db91130c8e165c3de87810f3e43249cd4b8f81e2191c1ee92f10b321ef43c08b8f0b3e114c2be850717112e3e32385990f3e43242e2854d24562e3c3c2816f188e2932978c3dd271227924f3c4931a2d275e04e81f317d2486404e81f325e203c432383dd2682165c229879f0f7a167c2d090c90f024c341ee89e721d626dc56d89d6a683191c1ee88a9275616643cf87bd21921e0497c93ad0b3e4d042be53ada1d62dc456d8b1aa757275486b89ca9153191c4f18b750b3222a2978d219013a03c40f992f107ba4e26229859f063248ae32385970f3e1de4653922b02ea26ec87589eea63b05d465352f187ba2ddc86b8b64a4f316644d3525195e647328e3cf230ac646f695a8e3b884e17125f4cf2324fe4ad2563c9c516862d245158b4f02ea18748e34abf8a9a440a4d5c0c524f126068de845a8f0b097c88982f50c460a9c39c829c8adf137c33641f3811a027426a90990ade38ec98a859f130207cc4d58ac711060f745f489a1158a2abc55f85990a0e18743c25097a19233760b79328996f0e042aa848f27112fa61ee89831452288c50b85990a0e186c3c2c3810afa1e343c285590a8907ce2b78981110602740f989c516862d24515817526521e4e66e86fe83e7135498a859f1106194c1ee864717d22fbc5dd82c3099610d465b8255212e16640f98b410a0e1e4a84bc6471382270c2cb85050f2718743c94cb787ba260c0f98a2697d30f7465b8be89a93048418784cb0be619fa65bc59903e632dc5a041f38b3214140ba857d212e07ca65bc6470a0e49425f4c9c1138e270c2cb850517d232dc2be49818ade135484c809d011a4c744d5898111063524078921914aa2c9c5b5848725e14e269c4862ea6df1c843d5498189aa4c542cf888307ba35244c0859901e2191c32b879f0f4a1c0c3a6878f238a15f42ee850708ae28d42448a509a9303c432986070cc6158c5f792db0586120c26585fd0a6642e40b48353265526060788981238a1c0438187510f6e4dbc21b8d4908ae121c4dc536f93a24dbc4d9498181e226344c0849522cd4e263d987870a894d8e138935b8e021d4487647938f2615f299ac64726b6277c4c386f90a0e4c7e12a861d0f1121fe229887ea62b194c340867b0be6179467584ca90ff191c078921913c64e2452546eb8a0e16849b1456f8ade135437586072482023404e909907de0f7498a856315962b1c4d0887f0c8a166469786570f4a05a4381878f2646167c13585df0af94c5626a86eb0c0e49042b7808d013a42644d58ac915962b1c4d08aaf0c1a19142cc920c9a5f14dc29983771a5d48ee306920ca0ef15342e64c5f82e61482375c56f09aa02741ee90770c8a1bac3029241158e2b0c62f89a099bb1dec98348a59382114c2d089c28dd70f7404e84d50ade41dc26a83eb011a0f7491d86eb19ba22945a74cdda3c24cc40ba8cdc8dd71bac5a18b4f0b364cd2375c4d507d602341ee86eb114b2d144528ac902ea4c8422982dd194e06dc2cf931f26291bae32286eaa47727044e289c72476165c99ac55d26694ea68e48270a477271c913c48d137941de5a889c9168e191c62fc59702ea1e943bd81f295e7489c2e64a11a47617324d5c4d50ca6317a2b7c09d09aa4c743039241011a194c84c8c5f243203c457983dd0ade26ac26a860724820f7432280f12746284483b8ad3274f4d3487650778c8a16643df87a50ea21e3c87692f915a128465088a090b3241da4d5c64515e216643d2878f25f22bb22b7c0f10ca6027426a808d2132317c3039241135626b432289a3274610dc30b84df21da25fc3a4875104aa15ba579caf3135e191c2cc87bf0ea24e968768ad6a5e310dc97891c4a747158c31193a1893a18ea62fc36b0aca102c85c91790bfe4d14036860706d6159420590b90a6e17f42f8805118bd4c7e2a68121218e171a6afc175110b221483046eb8c1a357a0f9c5050b2e31a429083530a9a102c2e285cd011e167c11e857d0dd607ca98ec09d263e486407884d527464e8432989eb263a26aa9d1c65317164c7457253a182ea166c0bf82710e06195c07b8c06a73f191432b539d8b361bf298fc09d24324c7a9cdc0f1238a165c4c792f913114e668e28a4d25f2291a98fd31f0c8e165c3cf90c901e205cc13849e78b2e279a98fc64701e2135498f859927231e7c8649390a72f431c196539182de09c29c4d1c50b321bf29c2c55b26694e063029240a6e7431c2e4536f892a41829b5c6210cf54d7e864826ea6b747144c34e3b85ba38ea5f4c60f17d14d561a986450ee61eb4658934b23ce0ec457f534b8c1a19143b987ad1962479c241854d07a54cde2cf85c8a667153411e85caa65f05d4994c25504d5497e1a6925e9d8b3b1432b49e793de4be44f353278f4a1e3c97c53238ac6171298fc653134e278c98ec2dd17754c360ba82709e4700c400e8f22a4ff02f4055927ea5f3141c2d0857ca5eb17ac3315079a0f2195a940c9ed2502295a963c70304dd4a060ba8c4699f30b7412f82f505a9328667c8ca0a4ff09448724f23869e0d047915219892647960789166a17f095485f51e1891a2cc28c9c49322cf174c98e5127869e144a86fc0f10ba64e4285fc16904d53a2674481311c4d) (ReplayFast.packedGroup 6 0x2c6a43ec67b0c16415c6584791813a429c1ee8be915d2222c3c8836926951e4632387bf0ec248ec5889059160d0d3e04e860909a649041a7478d81d647121a7c09d088a134c265887f07d60fbc43e834f213202343c688910f211e361ee84d306e6111423880eb099618244d68aed0b32141c53d9315114a220c2cf85f1142615f482a82550f1a05a49af4a7b8c8e4c9c57a487d869e027443e86470f7e1b441b9844509a611c407584cb022e29ea3c8c12105be4dc43c8499f99621e7c2ea933e90fb0d3c04e8373088a134c23880eb08d6120c265887f022e166443e899f135244043d686cd14f704dc047840a90fb027422284d3099621fc1f583ef0242426404682df14f621f43c848a58ca633ac33f434f813a0d3c22284d309962294546887f07ba134c2cb8647135a2aec0ba879f0f7e114c98e87790ee2167c634931507620eb457a84ff09be2b52546c8a515cd27b62838cb6914b0d3c04e844509a6132c43f888b114a134c222864707ba1e7c22987790b3e4c544f6846b06a646fc634855b02ea267a4f6c647090627b498e855b25fe2af24f6c9af270a267a452c647156a1e7c3d7849722022b8a445c59724f121fe1b48a8d0f0311c4027840a869f4df404e433389a611140f9c05900aa11c204ec1f306661e041a7809d10fe471c5a7487f83e60d3c04e8f23256a109c05e8781066627145a4860710fe27b492090e50b8a2d441fd823d0a9a2a9c889816f23be063c515487f83e62d841a7478589ba1d7c3e88d270a4b43fc08b8d3c869f0ccc3c081f3167619245a18525013a27140ba859b069e1e1443f434f9676192493f92b5069a0d3c431887e8a4b0ccc3c08b43013a27142cd8b4f03e614945a88883158d14964e2859b02ea2cec32490a70c1a1e7c864877904d6177c9aa852490ff41e4515478183e61e0404e91c7013a0ccc0f98ac313da0f7456e85c50a9a21fc445859911492b0e04e8781066607cc1ee8ac50b3e114c5614ac5a4fe22c48758b4d07ba22942cc8ac4969b2d1c4e48b4d160605d42a88ca6958b222c5628b410abe2bf2562c647264d222e323887f264e2d0498e89c290ff2d1c98e89c890c71814329825f0c46180a3c0c33303e6429c1ee878113da222c303924110c60fec79192b5017a109c87285c5047a15342b28aa722262e4c5628b3d16a6271c43f8b4a9727126c0b789c91362270c82089bc958b191c5c985990f3e2b148649328972727244c18c1d13852a9e55381d890ff166443f488b8f02191c19981f307ba222c59e8b450b2e3462445c1f313da222c56ec427256a00bc2e082dd01720bdc11a812705ad222e0f98863066617242e282470a9a191c4458add0c2618b43d68777172638ce2cc8772972727044ebc59713ad222e8898cf903b200b4018937e90c7218c4454b8f887a26f256eca27263a260a562ca2f1452289443fc4dd10fd1e0619981f30f022b245b083331106281c56285070c262b0c2cb854f013a38cc4d0478183e60ccc56e83dd0f022cf45a98b4b09ba027443f8599138d1e065c78647066607cc1ee809d1726166498087bd0f024be45974b93938626fc26e85810f9e1d7482c89bc971f191c19981f3214e02744e485990ee61eb45a6860f172618b41b5855516052b7619981f3171e2b7268fc76f243d2e3e2cb864707ba2e3c59e8d198f7e1d8482c8b329a2f097c16d4b8f971e0f742cb864708a61e7c3d7859f220e1efc3b0905916692e4e3cf87af196218b424184970a9a0f4c5814b8f8b2e191c59f860d0f3e1ebc2ae862c965f12345974add8666191c5a38b4515ba166404e89c095bb18349988cb095a710f4599487fa5f244b42c0433390fe0ccc4f681f307ba2b749b38ad29717166c3b94b73886e2d6a43fc33303e621fc4f68b61813a2fa24f6c1f3013a27b243fc33311060f7404e887f0c4219ec2cf84530c8e03c45b085990f7a195c3c087030afa47142838a4696c303c44e58437266921fe0f98333013a27b493f888307ba22c42cf887e91634ad41a08031004a0234340867b061a0c3c2fa81d9017e22c42e4909f01862cae330840a93db0b7417d86811c6e109c2dd89ed25692b969ca862a95b742448df4aa78a1a2a9a4f3c70320b9275e2828c5e939f01641bd48a98c1e32c22c0c5a10c2a19b2199c1f307ba22a404e83331e464ad421393230b8a15342b28edb01e2464c5bf8adb164d0cce04e88a903e60ccc1ee80f10b021e144eb864513ce273c2cd81750f3e1ef4864875b04de095468f8a40939f0f744e749ed806207624f3cb7307ba435c5b049d797022e344f692810c924e722c0c0f107ba16044eb8b2b13d6166c86049d793ae2e2a2c0c0f117022e344f68b930c9210e42cd89e6866722a41ee81f30b0202740788b8f24fe4ad4018802f003a061407d927f256a0d04199864501e2429c1ee8ae51a2e166c0ba879f1d2e3a547498e9b21921d34209806506b209bc2f0825b04b2115c34284750e5a495a68bc0f1139f276486b89ce965719145958d1913b12e3e5c08b8d13da1924595c1750b363b124f7c5690c81275e68c8b72915303c432381f307ba02744eb921911523c8c95a84270b8a4c8c2b289ef165616643de878125f22dec56d8b229657276c56d89b893df191c5c189ef165610e42cc84911a2d22a61ee922b1152114c0ba859f0632)))) (q (q (ReplayFast.packedGroup 6 0x1c7a9f4c24b04214f9e1338114838315e40e052b7a56e01ca629c2a118a60a729edc49727b50d4630085ff06a14f9611b920ea7c711f48b453e181864f3a9efc5091a7e164c0ab93c8a7bb0fbc2014b7389ba282a569cad316e62cf29edca170926287a9ecc557164923164629388a7af05bc8e753d585424f4e0718602a7a302a4053831aa79f36dc2e453cda0864afc82853cb87420eec6e353c98b2616dc0eb53998a12164c9168532a37309849e44db7815246e24eec9b32731274e4ee84db13a523164628db6a793098c019466f8c1a19ba842c60d21094f1e53382e714254f167c98f55033e37329e1c13f063523160d4819d1b3522e646284db11713f1e6e88fc703463e5a919c4d92685435e8e78a84a133435c5164ac9a1322aec2488ac8a133124c84c4bd197a248ca9e0c967277f136c4ae4db79f024a3c6db53bd84d2291252dc05701f11f4652d82e7140d1c2638487d0a777188c9dc40db81b6037430153b984c60a729d7d3af1f02069c6db53b79cda479a699c4dd1a654ed60a786e0a7670e047fd505d856241723c8c62d23ce1e429d8c60f16d14ebe0d281af1b354d0e9a192d2a75b19d430142f985ee0be29d5c42907b1478624991e0a7334e644a7539d892a25129cdc8eb091e239a913d227091223aa4d9d39b092a12244d9539b937a123c4d84b3189262bfc2478b3095b70d5c56d53999282121c4ad414587b2051483f48a582ea22929cac0a9014e0c721a8c3511a314e266c48f3503463d129c2c22d06394e0e154863ca6ff0eec5d051558c2e138c21e91550cd94df618685bb0cf92e3e21c8b8e95a710e45695371891a25529b3d0c7066117562ea8520a6bf0da4201535d86c611c29acc48d11d54d562f084b08a4b1eb43d5875d20ca14942584e6f9cde1482652c671194a1f42904d2090f5526b61858625135932be2468caea69713744b251278eb6449a737c77b1cdd4d062cd859713894cfe3aa87aaa61b10f498684b0935b097c4d6930aa1cf185c21e84e322aa439a99ccbef262a13b296dc49d25b54cd6154876aa663126431d532789ba4c8626f8952a63b14142bf480d82e6203256dc64715b5203699491c910194286850880ca62f063c2a35315a1ba10b45f7530d8eae1202980c42509d94bfe213925f25694be62e682b707ad4bc662282f0a503013c07c527fa17201640be4be98ca62fa2919d2331269419e2b392da8cdf18bc833866e995f184465752798b3e13649b55257817a08d48f5524d885a13b2921c0e3022148ee3b98d2d8f9e34b2699cd33095d48ce2458944a45712743204d2d8c2e137c696521f86c242e28efc28505a5410682084cea38f00b4018844ea37f02ac27951938ee61f3c3364c1d85f630728afc5b90b8944b60ab8c1e99cb1844672476f8ede18ba893c4390961441e2dc84ec8f6310e43d851018c26183c51450d78922287a860c2550c2609ea84cc497155d42461f58402a0f334641694b0d961a34f44a7506b8c1a184c3078a52a0bb043c14d50578f2e136c6995053884a109c9b55041884a13ca76dc2d505ae022c68c4e938112022c16b4d3d891a125c49b4d1984ca099c0194c1d85ae0b5404585f51839300e6018b6099d70bec1954cb78c92191c5bf4c1f8452076260ec2fb219a0b5c11a867c982702f42764be985a62e4e39f860296c30bec33f4b518c1a47625a6c06122bd2d262418472958b10d42f08ac495db094c1354ae78be6117c31d4add82de09aa563c4e325a52b169ac8470958742340be4a8d84be0c2c16a4a7b84be0c2c1694a1189be13fa4f1d17907ad1d5e3ab875e933f18343098a56915b267c2e785db23b122968f3888ba0d61eb42ef92c08bab1754850409d9ece18c2012c09d004a224449747bda392440a3c0c56b0b991d862cd924282cf05cc9944025813a059c012457d887a12ba1a7c4dd27050096012860909ae15f495a8031005e00741a6931682cf0d3c04e8609088a134c26581670c4222922bed2411a1649fa0b3c09d09a60d3c22284cb0c1222446858761111602741a784d30c8e1e943c7879f0ef21dcc36d844509961d841f58121213215f42f8862302ce14143de83530a3e153446541678c12194c33182c9058e342c9ae808d115a1e041ba803302fe4a640b3457d8c12194c33182c70586342c44883dd0c06140489381610afa006c2cf8c1306a6232c2e4854d047a46fc92689e325f22b8a4f1cb8913ca29340b79052919728442e248ad81a6232c26f88ac8f7b134c22287818f02304a3b0c4d3088a158c1b985370666304a229d0c924650d3e04e834f0ec24e3c44883dd08a6167c3de8447256a02f405582510b911ef61ee84530b3e165c323879f0ef21ef41a993388f7b135c238840b186e17223b0c09d271e02744488761069e191c1ee8be916ea278c2cc87bd0eb641645b149ad8e720b4a458d09f05aa08cc0ec4761813a1d84448c60909ae49023c8c60f0c222da23b0c09d09ae1e441a786090ec2342c1ee84530b3e49fc45847618ec20f74229859f0c8e165c3cf87af220d1d8632385970f7e1d841ee8c1e8f230d3c04e860909ae342c3c8487f876e0ec41d2901c90fb17fc1694791813a429c1ee879117d2222c26b86470f3e1ebc43e8369081645e41eb83d50a9a120c318487d8c8e1e943c7887d0b3e15f42e88507241a) (q (ReplayFast.packedGroup 6 0x2940a8806b00ba19dc17d883f029b3e4c13b8fe08203123441140b3814a00541398069055a3bf2052c015014a0a8c3fc8499016502de9ad91d681671ff492393a6814b1fcc24188230946127c00a861f02a2120402e84d30882150202ec0150202054497487ab0eaa1c143d6875d0e1e43e412a87d90c3e029405b80b300ba13b4a2788090cfe2d84324843d20b20b943f6929f24b611fc20b833d21822f4c40a814d043a010c8914441890611022a0c6090a8249043f6448182a2120c41192e90f561d543d690f9002a095424f84a30c3e029405b80b30d2e0b9433f84d909da12042698ac5088318241b7880f1abe426c3f040158882136405980b709da054400a87e501a64a7433bc8230cee1fb200ac0b3016e110427684d901a6127c22284d30946008400a9376902b18448ea467784ae192c246861125d247543d680eb21f21d2c83891cf0ffa05a421b8ce5216a496c28e83530a0214d44074541890618a48ea849f01d641ba220c1510fca48943f94151902a211c05281510cee200c40e8629016e02cc27982ad1052120c97487ab0eaa4194308806d00d601a432284df0ce2421417282270b520a9412985410a863c0423f84410fb2454a0cac195006e44c2423c1510cee200c423881c8a8301b403580691f4e3bdc2a0884988f61e22423c67704e6485240ec48325d21eac83280b7016613cc423881d1051211e24180b7016613cc41492e90f564194036806b00d2137c3388ffb1f2a0b9477f829b1095207603584df103a19c241fc273055919de411944d01a5054696680b7016613cc036806b00d220a4322883f0c1a211c68987ab20ca200c26f8671207a3ec47838e730cee088c23d8eff0196040c0a88bc0908f514c41fc829014a20fc45982a321a6223a41fc4df1a29207645c8f948e1740347fc853f1f25029605287f284fb475c0978cc6814b0294414870b04fa514445588031012205430585f10c5e42143d6859f0b421d7440e9059105b0f742c6470b8e1622aa13ec8ab04fa120c24684971136428c1b4888e8cef01ac0348fb104ee3c1a13ec5f304fa134c455862900420054079846d26f2128a2cac369094509f605b80b3014a13cca2888ab105218a4036806b093e3ec481e8eff1029029645585e5016e02cc385827d09da19dc41f85f50f36182c312862f0f5a43e42f285f3014a005464584d507e6426c04c88470ee616544278599105916562ca91c4908f192c3238870907f12f45cb427d91561c2ca288c0304fa17cc0598021024a15ee26a84ca84fb182c312862f0f5a1d7405280150af60b8404c827d108e212441f886b823a1e5a13ec60b01660084887825523b209f4172859580d601a409781351c5109f630586250c5e1eac38287ad04fa22f22bdc60b0c4a18bc3d587050f5a51541728675117a09f4324875d0e1e182c2f88847107e10f482c825717a6496c1ee857b036e1654427427d8c921d54382875d0e1e43e402e825504f609f40c788af10d610f482c879723ae473c5e9847f02a20ce420b8043043a4b5245ec84921c222f2a2ac6250c520ab4195470b891a1c2a601c0b30042300ca2a8126a8b3170c1eb545589aa5152a28c8ab28a25132a2bc0f1238951562f292408e170a8c44785f30e155146a289453891a200aa28c6250c1617cc31787ad21f21f9400a802105461fe48e29379248d513e26d8808a897095c15e470b89061c2c44d529784ba09ea884c43708fd3bfe2a19108917301a413b8efe9157208c0698621252e22ac2f285f309aa512a455c8b909be137445548978546225aa26c82909be200aa25cb970995225e44784df112d51261b79068972f02cc0108b96a88f192c12b8788a88b366c2a18dc6a8870f2c2385189a31218aaa20c47d17e550fe2cb87770f16440c98ed31d02d206dc104543d84961732a1dc5b31a7d50e612585c699a30b7c6684ed19da214d2a1bccdb03a221f2a1ac6731a0d4c762cb931ca6bf135c9af540f8c9a39e28b7c58922dd2a6e3228a9aa5131914a0750a389a6428a256c6490959454e03091528e6301843985277875e00ec0384bf3a4ee0e8c8499289001e000c5f95169810245a2a19c04b21dd50c607891d6a85f19343314d098b723422a16c3eb099150ae1828303017d33ae16e8cea84870844107824303bd50a626e87a2a84f021c0468408a84b1684807542381120234267542189563812a0fc2890c0550762f985f501d10d9e2858367217102d605780b4a7b717fc2f8829ea1334f6c84c541b8a1a05e429954199f12067c6e153b1841e084429a82450a1a14240ef4b9197224ec27bccf791c06067c7d95417841e084412281de99af06e466b5415851e180aa09c5b727f617220f7c1b903dd493e2ab8ab68aff06e49eb924f0afd44f635e913d0cd150461b9840aa81f192c3238aac953719243258a9aa81b0d9c2238470a81719ac7a754098c9e39e27dbc0890116427a72acfb71caa3d0aa03cdb70b954fb604693eca80b050c16a540385624032a00c0a3015e09429ffc22903b54ff627984cca7e302f49f853fb845208bc2c7505d805a41729fcc22903ad4fde0268076a7331424299939927eb016485c4839817220e29f9c5c31a7d4fc60558250a7df3c8c95a513da26644f40f286b4a4ff17fc0ac927e992300b464853ed868200ca9f5c5ad0f32) (ReplayFast.packedGroup 6 0xd627281a7035a00d443c888d011233e4a3282fb10a60b9446f82550c3228fa01ac07d11ae13940d681af034e02bc014920f006904662cc81ef23821bba03ed3d51192154c467403580fa046401a8087004e022c0448f0f1c923cc409991b11d4104660468087004e022479c8e531e2a04cc8d88eaa80fb021c01380891ca23c4c79b813323623aa201ac4e5006a021c044807d1c9638b415c8e4f064a223203ec417037206ec02f9216806b017c046808700fa022c0448f8f1c9a3c447c68f7f006a046420b8339037606f489144e590a2153427292c910ea222400b802701e600a4057920f11a52166045808904be0b62272c4e5015e233c2ac88950052483c42c934491a7021c0448d4f2526233242cc0a3010e02244bc88cd0a7e469c097889a90a341dc272854d10a202bc0518017011600a4044825128d21fa4191909f02fa17fc2994851a0ee21d404580890a9a21443f4946705f60b6419288590bea18f4467485189ca21d49ea80b1015e2234469862110a2170442c8db091a715349c148cda40639fa45bc087011622da42cc0af09ca4f5405885c10052066ca31853f10b122de16f820c89cb139443ac0a3002e41fa436c08b01121d961858d1689cb13942a68765119e4b24444476589ca15342a988c92592221a272d46109ca1d9442cc0af0052066c05880ad011602246cb8d7910da170445c85ff25723674a3482db05722162436c0af0052066c0468da3011636bc6d6853b0b222332272c0af0052066c046808b09ca1d946d18daf1b5a14ec60c88cc89cb13943b2c53f1031139601380ad015e00a40cd84e5022a35b2272c0af0052066c0468da3082e02246bc808b1b2e199403280b1015a01f406884e51b5219e46ce821f057213b4253811f1a0a13ba272c0891af202346d18339082e11f425584e521821d92428c0af0052066c056802710a218844678115116e14fc29d8d6d1b5a11f43398da890a317c42fa80af0052066c056808b01124ae416d886d117221d442848b9811a022c2c94875919a236c43a853f05ce3672436d1a9015e00a40cd80b1011615b42e088b91ae636bc29f884d11a60b9c4364daf9b2e15e46d64d739b5e15e46ee48b9815e00a40cd808d1bae35cc6d188b904ee2132a36c46706f510be032842ea8d745c41c254698fd25196045808928c9519e045808905be0b5aa32c2dd05ad518e6fa853d1b41518605780170052483c6d081a10306362a6d8d3d5011636c40468deb1bea15e446650b1893242c2a2fc66106d61594205853728bb206c2e64f678aba05cc7b391e6a8b71bec2035455806200bc13454538946428a768c4d706e63b42406c59710195146017844b1013322c40484c8a89f1574780544d85be50140e69078a80b00cc0918edaa7ab022c0468bdea68f0de49a353c18a1a05e482a53bd84b603b41364d29978e34a469d5377874632329adc4d91a714c76304931781e223fa97bc3ed0b1934a61d18d28a5a70e8c69245dfa582177c29152cd8cba102a962c41108654aae955869ca53f05cc5a2529d8c26462c9944bc980b22f241bd52978bbe09aa923c16f0c0e18240b989c08bab166c2ea51fd83a2444a8ecc095042134de27c84fd1a6d2aa630386091551475605d9082a3a705d44b650e18c12433e0788944a1831d9c1f05033a84613b27d5d32727813e9e12b81b9057d06060e881d503013e860b993b69f0f187498b4f4d8b6617127a0c7d9260a171a783c2d126322fa2390c2550c3a063c56e85470e421be2781c313021d0d361a684c3256904fe14e82a1027e4f5408740fd991603f426445d582ea17526c7cd8f074e3da2780c1730ba93bde232849c9d0f135c1b9846a9d0b04f4a024e7d831e4a5a643ce7d190e365273ece7d0346067c7a64e7d9e8206a47c3425984b209b2452c60d0b36229273bc6090ca2134c3314e7389ba4b4a71ac661041938c695b834100e538be02b846a9c5342d421b90ce85770b9c12e82ba9a2b074416b82d30bfe03946768592911f04d44474ce5826a04bc7164ca59fba14fc7c44c0395de298c1738a0e978308d40ef4b97a85619fa45ec4d708e522e645c8fa10a763eaa45cc53f0a7a40ca459c12f026a38d244dc89b1c1d22be71081311d0922ae0988e7c913704c473b488f825e38c2445ce2502623a1a438c17302de261a427c04b1585212e8fe80be909300e403848478332483c146910481b7036c079483fa2da075a414c4a7024d208e8b6872e903b0c8c33145a5a636169240ac03500e1203e12e82bc901304f409248038282044a3fec083010238ba3fcc031005e4ef23f9c04901f11fb6211834705e113fe210841509fd1f9621085b08d170184031827e820b09fc08280610d151f861f98c8a8fb308e40cc47d381d6481a2eac7d30ba217523e9c88b0c591a5634a92e88f1f103c219418580b2061234bc48d19490416082827e8cef489c47a461f89ae102a2a5c7870fa515062cf8ccc890314143bd878f263a1482220c2e123a50cf602c93ec80d301a476d80df00650a8e2a1853d1ff9076e882819682a349bc17892f100620a340cb410183b6075c0b2858c816714242c740a58a96212413f406b8b66163a02ec4d325ed00564018015014a017406984f901a609cc036806b09f602cc23e92c4816701a4781405d8fe6005408080b31046))) (q (ReplayFast.packedGroup 6 0x388c0a1813d1c2e382c89a822304ee445a890ce1f224244fe70b81431c9d448670f841117e635348708e21020e383c0538223021214fc93d8e24a1c313f470f4699877e38621c3d16d03bd0df69538074820f041c05380b906fa483a083c0b91a9a45ac0cc8e0d1ca2382470a8285020d054623e8386820f02e408382730331041e8708e251a9a385c05d8bcf179a1a6470681a91c2638542e18e27020e054470d4107844e107c083847d1c4604f47059135222f02048a94107820e020c37b50e19a9a43840d78e12a1c335340d690d9a4263832860c27303350d362c7834ca0ef41fc6a650618456484c0cc8e511c193f1e00d920e9e6f170c7094f338572047a084c06104ee00248ba9199234a00340c84009800e00240844f31846e3c561208e0e9e2703849e94eab9c3e3c3c0628d4d033e383c0548eab1c363c4c9074eab818a3534041805f1c3e02ac05383a317e611f44248e230d361a7c39b8e7b0442385c7558e269e2700c405582f09e1f103c2088e1d0fda386a77bc32517353b060a18eab8cf213ca750c56d03bd3a2603380c5017d39fe10c87369cf7020c10f91749ca3067c70a828b1c1d392e7288e4b1c2539d62e18e269ca34aec6ce4e4b9c96393e27d8e229c9739240328085081e48a43b38d9d07a2351403c8e19014e02ac62892229c93084c10a82171c2245ec7074e3d872e3864026839500ed38b61928e149bbb04547044dd7882a389a0d5c1ab1c2536c61458e148dd308843744daf884a0d326d6c2851c290f0e19c83371c3638641e1807a9b4709cc70891171c1509060ce8e0d1c3e090471281a31a9a42a46cec4fd1c41366620a8e1e98d715b42d54733834a389237bd17d1c21090610d841100ca0e84120912100161a0a120c6f7034a383c10d824103c21044032873322e21da48ba8c6b010615b439c8e108def0e8420886f70e8e10ca6bcc4111c3d35ce1e0926a99df34242e44cad995a37941d19026995b0e5c1ce8dfa952f191c54b488f911e39ea643ca0d05ce298260bd3c715e92fe68308a4c91930b7c4644bf581e22542554c0f111d12a5e324864b152d1fce2b585c481d30ad4205402381d2008c1258bf9155103a6074824b17ea18243f98c1698bb10ac0df803105e1305e30282b1056e35e467f8d7319012fe632e82b51a8a102a5fac02304962aa2086c22502192fb606591528047181412582b100451fde04187f697ab4b4c69a402397aa008c074860904964a046bc8d7319fe2f963028609093d2f56302860904960ac45ea80f71af12f5609a8be491bf0cdc3c785790e861d9c1f14023990e008c1ca88df040632246498a3f26ed237e1ca865d11be324c1d184070df6323246fc3950cba237c2054023848a092c0f08023192620f43548bf48047321c0748609049633bc656802317da04d48a68c168047181c02c81830046182407481e1229a1aa45e6803700e21a8c3a38bf9025e2f523e4c2730f912fe627d843317f2103409e8c5c9b0f103c8a14c87990e33be1258203195b181486c4c8786a64b3262ec6070cbe09343a08725010e467a074c0e9187b182407b40e98042009c01685e50bda18142f5824d048a092c1588d7918ba03a461e8c87017e04ec14f8cef03364c7413b8cac990f321c12586050562181c9818c8119f6361c6cb81ad1a053176302824b056235e406f812f18b9365e30386050ad5361e6438039081a0e548a180709af318141588c0e9ae735cc8704c87803209341258c869ae7181c3028609090a123494f4d4f88560bc2643d07f15511aae3558432975f45f4909820e955318141588bae947f014c55448df8cba181c3048059080e0d041bd48db844244fa46bd12f0e62003e007838291a7233c7ac8f97033e3742467c8cf034e06846c448cf9e6a06b46cd48c985b204ec16948b7a75e3f1a457c13d097a04a240cd27f02fd13c676084f11ad2068c75947dd81ca0492278c7dd034a35620ddcc87103206ec2788c87103206ec6c34819990e06ac0d681a11b3113c60d28d84837b4fec2db85c681a717142da80d30c7617cc7a6908709e604f43f040d381a63d3485d84ea81a717142da8af30b9a034c7a681bd103204f405f80c322b213c240ccf4d09d63bdc40c4897828613ca446c3a3072e37a2278ce4309e106f600b802b27aa06f41bd48899042173242fc0c500f521161d690349043031403c481987e6133c573849c830b0dec01881849027006c018837a900f37f41d4903681a73d3444b80d28f7f10dc24484568aeb0234045808905ae0b6c3308601099d156e078908e871338f4457401f803e02341c4887926be204c2ad87fa87130e2400f88130a9e20621c4c017004e03e49ea88010a9a20841c4880727aa02c405780870112191c2bc85750f7e3a24847879f0ea2178412b8255219209c40b485370b820d4c22c885f10da21121c4c08d010e02241c48e8090f3135c1b99426803f007c058802b05e1214e046808706d61012428c0b1015a023404493fc9097198420347f7843e454a3eec1a7035e3a8a377c2dd1f6d139616e87e8806b15341d487dc803f139401a801f0fed07be8db8e74837b02c4056886109d9007e2a692c90fd2007c05680b1014602bc2a692c91096005c04580290112519417d92b90bea18f419288b702fa06ee0d381af035a3cca03ec4172401) (q (ReplayFast.packedGroup 6 0x384071812d00022f3c5e68d111c1e44840c08e1700c6382c040809f036e0bcc30183c30cf2388c35b811b284238742c291a68787000495c82871c290bce33a8297257104b60c08e171a22383c03180df1c160204070809f01561034179812d1c36161c1208e131c2a306c19282d904a104b66888e0f05e638440a7840d0156060470b806301be382c040809f019210a4211842b1c46387471384ab0af21adc096811b056621bc1e18d4d0346385460d8e128b0f389c21684271c463874256c4ab23210f962128e1c85e710346888e0f00c6037c7058081013e13bc8ed86b71a0a1da408d82751c4e0bcc21184251c36150c635802d004a077a179c0df1c16020404f840d1a22383c03184ef1a0a1adc08d82751c4e45d48b880ab019200640168e1d05e6077c15992631c4610a470d8e1f0a860ce492583851a9a0e5403a42f39c3a389c2068081013e018c35b811b23b61da42b682f30956388c2148e1b0a8616aa179c40d07c909d620680c9005a10ac21684271c36388c70e84ab24c60ce475041819a22383c03180df1c160204070809f019200b417281811856341413a840d085610b421386b71c36388c70e811b0956498c19c82b90db20f9a13cc001034a069c7098e891a9909d66158d050302037c70582e51a22383c07080c9005e00b4890913504ea38748cf8db1211238442538f3284eb00bc0c091351a9e386c06f8e0b0102027c6888e0f00c6038407191210d6e046c8ed86e71856494c68282e5019200b45e78bcd0672161c6d885c11c221994339814f05720bcc45f86030dc2047c13c82750a021664256458780c600045e78bcd0ada0f9c25391a90c06161c89f51a98ce613d289ac18101be382c040809f1a22383c031802f01c2038c89086b7023630ac68282e5019200b471191a91c3a12ac93182b91c2236c42b683e7067244d28d4ce0b233e469e2bd92b4a33f018c2b68589227f4ed470851359a9e386a890cd4f1e1f35e470d4c2b81be382c6888e0f00c6020404f84ef0fcb3c3c70f46d98ada36c470841819c4e037c7058081013e344470780631b321adc08d91db0ed21b6401781811c461f942a1853d1c3638943f6838f1c3a0f0470f84ab244638623f2c66b05ca344470780e101be027c01680010fca15b46d88e11185649620c0cd99005e2fac70d8e1510063444707854300c6037c7058081013e476c36c82e501c6038400c802d179e2f34139828f24b206443018e11029209049398e0d1c2614240c0915c9b63077c93881d89a2336c46884ea187ce0acc7504e3d8002044a688c02d03351cbe1d18e3d1a99027e109809f0d9300b49074249a4e21ce416d409f84260084013802d0002383c10b821d1c263844890809f0e82076204fce0f0446385c89082251c4e027c7608e22813f383c10e8e11044a389c2c48e1d0ada088c70b8249059e382c159809f019212ac93186c902360f92124ce0f042e384c0008027042644847448d4d0446385c01080bf1c3e087470882251c4e027c017802d179e2f340ef872f04920c5468882630cf23f1c71180e31a9e3824a208e1aa24344847075131885a393a890c2251c4e10b488bce2320c313ec70f4fc78cea161c3014f378cf617c42c64eab80620bc463bc4291c9d316e1e284f71c4116be18e86650b5d1ae60308c5b18ee1a6c34f86b90206001c3e48e2718ba386c20886f79cf61bda63bcbcf179a49dc70c8a4500e20e541d1838f1c35316e01c90d88f93105411391748d33018c70880830e6e1a6a148c001021d016e70c8e1b066a1044032808d072a000421286991c4e016c03380c51d124ab4392822d1c1e384470b854328d639ea02dc08d084a1a647138e1b1c3200045e78bcd1a9a1cc42a18e0f242608ac95692ed1c1a016c8be9305241e38440168eab069a0a447044731882231da34cc425000208bc744945882a3098c0719414801f0e8c20f80650442020c27786b721261cd40a885431c1e4c1413990611c1211f40078bb882a3020c110841f00ca476c36c86b70e6a0e8c00081511c12418470787c9022507068be920f1c22051c11081c086fb42a4706819d1c1e0d1e03c807701523f1a0c6c2df0421041e398838281372f5c006c347067e1012000c00d1a9a00041ca91171c3602ec053837c801b000470f91171c3602ec1dc83af0d323882000ce1f222e386c0838e0f00021054209840f1c4e388c70e8141028604f41a38e091c2e382c13b800d1a9a20d40d390931c4a1a846b992771c31003670f8001081e387488b8e1b21c238841e386fa8003387c89f8e1f031a00046a69121020e383c031809b044645d48d28277032200348a9409ba22e386c0838e0f01760214040809b1c3a382c1a38139027604f47048e171c46042423b9095078e3882000c1071c1e3cdc0408001000e382c09c813b1c12385c8988c5a9e6f041c7079135233e389c0838e0f03463cda8cfce1f222e386c0838e0f00c602ec11291750d3e49dc5e28e18a2f7384c73a8e24831b445c70d8e1f031a35348bd83c71b3945ee88b8e1b01760e420c6d17b020e0634707517ba22e386c0838e0f017645ec70c8bc5226945ee70f81071c1e018c93b869b031e1ae439b8081000e382c08181391c1144d60d38e2498030e5c60051179c3e445c890ce090282393a88bce1f0822041c707912108fa) (ReplayFast.packedGroup 6 0x387c89880be8357383c00687328293013483f410780b6389c11c81bf22d6006c706907f001a389406281aa8137086c8ba405b8b3e1714006c09b1c4e016c70d83c9001a49aa02dc05b1c26392470f80111c12041c71083d106f9041e208839f08f2041c00588d68137016c7098e1f0136367470d81491e29041e1cf810681370f24830809a80b720846318e1f0792386c27d8e4b1c46016c70e409b8136388a083c479020d06462088397173905261e88346825b3aac907411fa60a387c084ce1501ab09cc1458285051a0a0c70486b91c2d027e284853480430cfc6b94011852200261e18e1b1af200440108e2701aa002409682751c11008600483c31c3604b470480190042384c70f8bf3215a3532010c3c31c36008478a40118012008470783c31c3604b4704809f0022389c2a181091c2e08b47988e12802300240108e0f025a382404f80c9047608d470b8e1104ee2ffa004c0211c1e0f0c70d81491c2e0024116823b1c2609047134009801203540e28e26801304b470480211c1e004470a82730292385c1e18e1b08f238840048e2300c2027c00086b70f32063c08f8e131dee0c942d78e26823f06740d181a5023e3832008c12d1c12027c0648010829304b470480211c1e027c06482770023070c0088e2701aa454a008c0211c1e0f0c70d812d1c12018404f8543038a45d48b891a504820644709801102920e147068e1f07460adc6a641c58786386c01093111c1d070e0e18e130152008470780190389070e0108e0f0786386c0968e0900c2027c11782291c4e38442a1808322564962010c0091c461b241188e110472389c041809f025a382403086b70236008405e800109d900860108e0b0786386c25384c70f9a3872004c02d0012383c0e182372182002470781c3046e04b470483c31c3611f40108e0b01ce039404f80c9005a2f3c5e69199010602147088e1d059e309c0cd858b052a180a0e1ce170786386c064812d1c12070c5dc91570012383c03086f6838700247078273005a065a004c12d1c12002413b81c31c2d00261e18e1b050e389c2a1812d1c1211f404f80c9001246620e1c1c31c260f0c70d82871c4e150c15c84d9000209cc70a8325063a4dac15742b98786386c0968e09019208a41168e111c2e09dc1798bb8850f070c709822f050e03560108e0b005e00b404180851c22035470e4287825a38241e18e1b08fa09d604f80c9225d070e0968e090786386c23e809f019209d4713912f005a020c0428e111c3a070c2c48bc084eb0f0c1208e1a8387008470583c31c3604b470480c905660b3c70b82771772070c64240d5884e16240ef81232569008606a8020823f35348548e2481ab107c71382871c1e04b470480810786386c04f80c91c3e104470a93e322a6388c13982771dee385a010c41f1c4e04b470480810786386c030809f00421adc39a80d5084e10b470e8e231c3e0ce423e872f070503560968e09050e383c06a82771c2e107c7138ec1222d00860968e09050e383c06a82771c2e09cc08f841f1c4e045c1e18e1b005e006401080270002103420e8417017e388c70e867924ce162418f8d19257103561e18e1b1af2384c06a8e17083e389c0968e0901020f0c70d809f0192466423e8e23030310b476040d5823e107c71382871c1e04b470480810786386c030809f005a00042d892290b4e03542c2914f0ece11f470882b31c4609d40ef856d0b12387419c8c5107cd047e20f8e27050e383c0968e090786386c064802f000202f411d82351c2e384413b82b90302035408f841d082e129c7118e1d256a16fc27a441f850e383c1e18e1b0d8e107c1438e0f025a38241168e1704ee1b6220fc3c31c360a1c707841f0d8f0904709441f825a38241438e0f0db2385413b8e170786386c20f809f010201848ed87690d8e150c0008e608db30f0c70d841f025a382404f80810192454a363c3c31c36107c0968e090102027c064827322a50a1e2d8802d0d9208c411b8e111c2e0a1c06a45b187863c3a2c3c679071916160968e090102018463d40d5825a3824040809f00c2476c06a88668aef068c6a643c3825a3824030809f005e313420684231c3a387c04286b70e8e0e3c1ca878e85e744dc92c428784e6065a0c0c6c701aa09dc433412d825a060471382391c1e0064054822f1c2607160d190768303071409681811c2608ac707806301be382c040809f1b3248a20e2c0df1c1604b40c08e13045a385c1148e11057208ac707814f017a027c064802f22fe453c0e2811f0ada15e425392b51c3906060c08e0f1c2a0a2c71e4181825a02a400c81a3048206946a68e1b0aee3892096c0270042000409680bf0302385c6888e0f00c6037c7058081013e00bc13c8e2505e6386c84a839507820f241e28e191c3e3534710803b034638547098287064a4e5403884f70d36388c39b86791bad0bce0138021000204b405f81811c2e3444707806301be382c040809f019200bc1798e270a86090420f8e131d12353470f8e1509de476c35f828718360c9468287691c3a0acc9ca811f0cca129c2d8856d25690bce0138d111c1e04b413c8e250042000405f81811c2e2f3c5e682f31c220f0c2e085c30b12384c70f8e1d0346392c6a643c381c2038c017802d0cea3f1c30181df03b2144c160824d0a560842179c02f01be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c9ce4adb89ae11aa364c4670d912af604191ac91f7015ca3648df9922453246dd4551889235e12b826e917f4ea4881486f837e1722433c29f054208dc08348498c2647ca3f2c64b04ba496a3dcc7a50cae1dec38187b88f9b166c0ba877721f21ee694b85208ed3003c2fe87e08e6f39b46894735891a4ba2399c3f90b251cc674e81351c8909de79a8f4f04ee3bc2397c5ff04c6098490f472b84ea144c862925c8bc7140c30d85e28e4b11141f980fd08e11bde2cb8ada8863125c21884e11a3d1b9e1b585368dc3153c307918c8db343fc15ec7cf0e1e1d749aa82bc84f3109413c412b824a04ac09e84c88d93015c7e6837a83cb023c0f28e548d8f311484a46bf805a00c4697837a8d73015c5fb46a181e2252a34cc64f07e64b2c85d8e430bfe014c5fb45d78816135495a84048b6342e402c922c8b5f16cc98445a78aca33622c5cb9f0cfd16161738abc80fb021403e451f8f3e175c28f45779a0e4af416944f585c239da277cc45071d08d62c983fd041d077601881d703ba08d414c429182e60a4413844c58c4215aa211c3f31831107e288800e87cf012c03b43e58c9632c21e4c17304ae46321e1c4d717750df62b1908100b2308218fc31f06fa0f0c27d8f3a87873cfc0d38d9286fb06b40d08da909f6369218fc31f1ef613ec7ba431f863e0d1c0cf84fb1f690d1e27d8e06863f4a347d742f385f64c5206fccf922260bd406f917d05490bbe2db8bfa85730dd48ee42af8c22183c5ab4291a392148a146c20b0422198416f916f080d0a1e205840704f30d0495a4275805e0074079424189262cba118c06100ca39c2114c4df16ad07160e0894f090a256a0e1c13d260107062498bdc835717cc300829e8267092c194412d995a0ebc6f7411f85ba0492084c6230207316414f40d584ae165c0ba8fa7037232e4099826e80db0da445e405b8dfa337201cc1d10b250046019851103aa003e1f98592801b17fc2f8829c801323ec49982e7121d001e0248c3a800b101485384d50815000e5868ec88003000c00080ab0152028c0028e0f042e089413c917a800b000c0028e170432016a001c7e50012000c70780059b5a00040548198800700240088e09000202ac05480a3001a353402f81a304f2067c7098e251c1a38541928e1f000e1cdc8ba869b22e249dc01c8e19000a000c8a9818f0f72003a003c0830102368c0034039800202ac0068d4d24ee01c470c83b9074638841df8e1a801300447048001015600346a6805f1c2e00247098e1f00da383c13b81a7033e389401c8e0c80db002402dce13001a047c6a64009801200346a681a90346016c70681551c1d016e00080a9001a35340d1819b1c1d002602d8e0f000202a40068d4d1c3e01b40048e1280db00340848d4c80b709cc0088e09000202ac0068d4d00be067c0d381a31c1a38947098e1f0073001c39b91530d36000c93b80711c320e8c007cbc51c35001e70f80111c1200346a68083000e38440819269212638643509276800300040078e0f001a15da007c001001e08e48d9400f800200346a68009a2d606a470640019c26003c70f80011c1e08ac09640019c3e384c007806d0002070c0048415081e389c70e822f011a02fa004ce1300b6389473a8e13007206ac708821d001a353402f808322ea469492c82730386003c03680090002070470e808d017e08b406a8e168383384c01c81ab1c2208740068d4d00be07020e1c1ab1c2208740068d4d1c26003c01c805f081a108c2158e1d1c4e07062bc8083238506ae70f8e13001e01b40008c770e49003e70d8039001a353470f83a30822003c0e08e1c81ab09dc6ee400f801e000404692ad1c1e386c0068d4d00b6389470f819f1c1a2f3c5e680d50cc608040bf852f081503560068d4d00720fec3988e18801f386c01c805b1c4a06ac33080d50b86389c70f800f175e383a0e0c72b2495003e0f0840d001a35340cf8e0d03ea3844007814f0381035602d80391c4a170c713800d1a9a387c1d193f1081a017c0e18e0f2426383470a83251c2e03543788e1110921a7c73d41c3801a353411286bf1c3a109472741ab9c362f3c5e681c303564fc20e1c1e100b600e42068e25001a35345e78bcd0b86389c70f866303ee08047088e0d0296003c0e0c6e91c4615e41f241ab9866385201cce1f035600e4707800d1a9a0704114825103ea067c70641c180b638942e18e270072383c2a18e1b03821bec70e800d1a9a38440e1911b1c31070e20d83af11bd070602d8e25078a438471041ab8072383c02d8e25001a353400085c3048e092c7138e1f044a150c70d806d03560f0470c803b03861c940e041c38852316c71141ab800236640068d4d00be06ac37d84291c3a388c0428e2d1c2e19ac27786b724a61e6417785ad11b60acc2b693ff1c2107060068d4d072a387c20a869900e106ae03680bf0056425201cce1f00b638948be8e110002170c7138221010608ac92281ab1c3600346a6840d00be003c71184251c3a0ce401c93f103c246ac0e04039801a35349098e0d007208ac9078147260a45f402f8bcf179a444c7288e091c2a4b5442384c51c1506ae115812d1c3d041e882920e80b700346a681a7035a4364707400d801a389400f81071c1e016c05480ab04f1016e0068e25020e016c713801f00ce00040d58e13045e) (q (ReplayFast.packedGroup 6 0x19241868b190c8e2ca426a91a5235222841a9921d01e205d40278051180d46a6160906c999f191418686471652192458c8b03163e22648d28d390fc2048c5988d15217605fc52d817301e2301a598c0150fc2048c69c83f3059e1ccc2c88be3115b024c72148a1861a46942ed86550c8a49c4450487d83a221f401c48a181e226ec45091f4907f1354685430d8c8e24fc8d2830d0c42181466786430b6620fa3cdc01527aa142487191a921750c3618686470f362c9c59886470f360c3457f80f1115946ae2d992caa353003c1bb81d5058a43ba3cdc30d161a0c3424d91a50b662e5466786430f3617c441fcbaf19911e6e2d992cb199d0c3666784d3088a1e6c2388375061a46ca1a2c5290c050c3632191a5199e1824222886109a61e6c23890711a1600441a08345099e128c310830d107e3062008c0150fc2048c008505b89a6416a63dc50900d51e6e6678c7b08ce46a4027921d0f3546a666791a5088a03cc09187e10f371e6c3238ab898f7333c2698445234a46cc1f984cf024631ea1fcc01507f122b63238655115a2c9a5d7c4d507e61644160866287eb0fd45d74ccf8c921e6c559430d861a16fc33e479b8c9246ac3238b152352469466785f50be219cc3cd91b783861632667c6492356191c58a8ccf234946ce323893ea35b15347a651ab802a46a427484e7234a0beca3282dd272d46a68d282fb0d02191c2d9893ea34b192c4884a6d891a29b28cfc4d507e634e4266844d0249466612785c8a0eb192483a5191802a021c940803320be46261b18ada9e273c4c087517f866a0d6a8bdc5cf0bb246228bacff91f2645962a1900ea2af3ddc700819f1f61454e07893a6a29f3d5c27d8f529d470ab41974e8d9d16355c0d18e8c9ab73a8c6ad819f1d1944d62b4876aa0df134c8374ef3833e3bca73ac2551ce93bf628182908d2b122434a9134829b053477e514b88ce296a89ed13d1ea144fe7a88f35227b150c7ad5137a59617f469c5135891242d2898c1a91b4d44ae3ba877f232a1bcc38180d4970f111438c483f8c060b4441f4b23a2562e1c2af8b22a25715642a98b1c911b22346ff92852071223693e888d1be53b961b984d71dc938ae2b393309a6317c469849f793ee09fa0aac50d02aa14ca0f7ce2b03dd449e098812f000138ae09a812f1c55397e09a8e5ea08f028c03a441b882a108420d90469c83078c720484587362112890d02d207e0e5c8274e3980fe021471c4b4d81022d3288bc2df05a5440e82f84709fa711e423b8fd2a1df194430190e1889a112c01950d9a42206fc2e550cda29a296c29a50c182e64b1c2f150b18072109c66d50a780a2060a850c511039e163a849c2df03a208327a4c08b1e910b3609d82cd0fb93c3e28181731e1d2c3e26e84db161d42462b48f4c9cdb39b431550778c122ec2830c2fb206b0b741694fe3a4720a927efd01505463e5a7e3c42d0b913ed68dc941e9f5f0c5c7ef435f86be35e27d3c083042a45d27d0cd3d1281392e2b28e4b28360d8279dc1d101653cde20392dd08051ef60b992a50aa61ef2799c5c301653cc629785cc9e2b08042e64f0f8aa6148a781ce870bfa415277bc5531b311d66245843d09b61d62760c5b30cf513e608e943109f2449c37c4eaba3761fc2143c661050d3a8609e81289cfb07fc103853507fa164a73ac61325cd39c614685c89c7f04d40978e3e9cc3183c2ab862c9cbb3d547e2819d1f2509e62058279080d1b6626e86d89ca3483c8be822b0415392e72590b89c7b38f41384e4f855e4b9a725cd0f02f614da724d41b243d1b6608e86d89c8b09142e44e3d81e22a1271ac0f1128d38b6078894e9c4f41948b24e258fba432c0924e2384ae38860b98d989c3f24ec2cb893e9c3b198470dc04727ee102a70cc0f11225385e111821f1efd385679081311cb9219e15888669c2746ec1374e11a4322d1a643cc8715d111fe21e84e308fd383e17386709c1b184421e84db0c564cfc23f4e0ba6962e0a704ce9321992f3e30a8bce81bf098c06f456f8c2e15ba446c3a1111938161f794509a2b0b7c68a4ddd8aba3e826ebc4150865364e05c8d929b77105c70244ef8bd213ba6d6c64f234530062088c009b53135c9ae4da3a29644f26cec4d721610e2e125838a972318a45c84d0d89a634323fec07f0ff9019e033943284870b841214d998b2e428265cc59b1971364e18192569af313549ee4b918c1a2e426b9c2e127d1307616e8c1c9a9b13548484d4989d2352268fc09326a1344619f834908e1341658284df163132c62c68593085636ea656c17f0306055c71a41c3898e070a642c05521dd31ee07980f700ae428a63bc4c7211104b60968cad074e0e7c1cc8de2825b04b463b83b3075637b263bd01d0772377a096c12d203d31ae7f18ff689df17c42ff85f709dd08de11b819898b748d41084c51a46e17cc6624c4d8c3a39f261dc563259130ae90792130a1a14ca2a7c60f0a9e166c6694c1b89ce30fa1ecc3db17660f625ffd2090c552fee2818f8697e750f431c92a897bb171421688ca825b04b481a4bad86662eb2099c2e10265116e078845a81a7034c46545218a42472446b440989aa0fbc1b28408979f141c2d08546979b03c45654bb989d23cda5d7c0bf09ce16f479b4b9f8c4a0a7478182a0973b084410582df17812cbe1b59068891f) (ReplayFast.packedGroup 6 0x40608085909db722842e640fd888a134c07e4e49814e46fa717cc330b99387631484a29c27182432884450c05368e0508da297a7007c2a68bad8e821732024c04908e12e3618880be96230c1c18480be960f13cc09e84ce8493135472184c901263212081c25f2616040c1244aaf8412429c1064a71804620e2536ce2f08d91dbe30684dd0edd29ae246895c94430f749af4899888a22624f9d225085a4c224c9c4891291230e62c82a4913318243288bac901f19143238b8c8f4f191c54f478d85fe02fa374c43701e2384c22b46d989be1234842457b85be50da1f2c2f916310af6173942909ba047415e425d924627cc5e9825d07ca29b46ee82e709061b642bd8b108a37137412a86132852230c3e587cf0a364b022bdca0520e21be43c643e59a261eb43d5870f07ca0b9c4078a05023a2c1c44c43e59a261eac83287ad061a29c45c5899309ea29bca1482e5088109765868bd313e6184c4918d130f5a1eac38790650e0a29ac173825d222219bc13d87a70576045c5578a21029e108426c8613061a0f945c585970dd2140c3f284350af5288668987ab05ce1eb4337859f20ca2882535c9f317a6344c3d690f928ae29aa6afc4d719d70b848364bd3816e250a583c2e71a261eb438787371abe2f4c0b48a1b13692abe7078b0694430b9c1869429171633344da44818b2e120250dc1b7071527ce05b8a21143637744f94a5989ba3412502c2e720ca46543d184d9140a203a461c4dd1185281608b805c913304745884585940a161452c40b79132248c58280b71132248c55782dd1cee188455cc2fb19922d8455c813d08823072557c0b71132248c31086090c9a1fa4724817f19d6111460d8d0f11420f0c0ed8aaf1c3a2312557c0b71132248c675893b1c9218843f48c1b1a1e228422284d30b9a153431c8aae99d73b6c44c8f2719d61daa793c0b71132248c7248edb0c9a0f0c0bf83270642437499c87d9014e01e40dd8ceb8a9a33aa76dc899124602dc3f486211c97332418285b30c12193426b9199103a2e5a724c899016e248c3268e1f85c20f0a697c25f028204f412482a49a334d3c1524d0f89d22fbc09d805c832716cc66481930bea17c48db82d49a131934170907699df19349bd4899928224eca2788991c3d2c6e2ab8b1a96930d4c0758b4899d724ec47e880d127d333e18087e916152abe236846b01d6239c1a9852681bf515436340b7955e02dc16e82fb28ca037c5f782f30c4233245d78c1d027a329e450832c975f0bec22040df816e2abc67582fb055a189412f9113244a037c8be8fe295730bec2908b60956b4c64093826717d12abe55a8aae956f47247874ab5999e18843028ab5016e19341868ab702e6154c6538ab90b6633245d7830b1566281421c8152999f486455d4015802a440a665c0151e9132c600a90ee990b00548704c5f802a3212603c0151c952f8e00a8fb4978300546584bb9802a3922399c0150e651cbe00a872e8d7f005435f42ef802a0bba19ec01506792e5e00a8cee96b30054a264b29802a5012590c0151a1d2c7e00a91d4963b00545cb4b19802a41e2585c01528552c2600a937295ff00546844351802a0d4257ec01527d90be600a82f895f700548dc4af9802a4d9a558c0151a3129d600a8eda94e700546974361802a0d8250bc01522751d0600a8740937700545f148a1802a431a3dec015210502fe00a80be80670054019474f802a417a319c5b319b607442ff85f118320b640e1867a8a43441c33e43f58f063e1a05bc0b709aa228431983f515f61484326874f0b36468c4d8474f8f7a2bf21fac3f512751a662a9880c8c6718cc57d8521016e0c341198aff0b2e1e7c86492a48c672ad41fac52107ea18cc5858b090aa63382319c633086e0c342cb8b2104ae03c48604633861a121431943f5816e08ce00a85b3231e0fcc1fa823317721d3a119c5b307e6108c96581010be208cc66443f5802a02f405580bb07e918ce07886328c873154266452194e229cc2a98a710a4202dc53985030c0a1884321859714ea16cc34c4643861a1e943bd8c5e8a4329dc90c8a6a816f0c3445080b7160a2ac42908af915f6285c57e86431375148655888a1016e2c14290893a95632ac45354b05a5920a9c18093091433170c1974521960a2864589817301e2140c2a98521101a166c58a88a913692c1621c830d11fa054c49e4ab1914202dc1868a7114de10e4539815313e61274878415382e6140c12a931f02a502de4508621016e2be45358afb15fa047412b81730aa636643d48ccb15fd02de52c8ab101e202dc5824ab1861a10e455a80f104ae2adc8608ab09377140c12e861d031e154c868927916b122b62cd944e9153092c8c148a191422c345808afb061a226457f859711522bf2450c911115a2c344dd85971132228257bc1df178208cc33e49bb861a095c2ad48ada4322c72450d1e5164d22662d987f28c8710f457b4363a05e40942558f26861b191432486430c8e4694186889916322ca41b1879b8c0e22842f9879a914300541f985090b2607543f08b3121760b241bb836528090d8e3238645061a2ca43248b1911324694450844521760d8c1ba8010914300541868645163e191c5948649163222648d28b0307e6333c2f585fd0c02164c965803903aa26ec87088a1024222b417748a18c8a))) (q (ReplayFast.packedGroup 6 0x27e2927c493144d492e07889c48a3f18b43d687af0eee147a22cc5dd08b147d628385a11f0d12265a3848916c944ce66e89c8a247011c63182109cdf184c31687ad21f24714075924b253910fe21f91229c671e1c2a44d798fda0f524ebc6471c6511ee00c8114808711ec02184b7891a256223dc47b00861234480447b8c26010c149862d0f5a43e423d9457124911ee26b86130c5a1eb487c86470906471407584731a7a47d41b79370867705e429a4043808624ba0b5c3651af1010e1498647008605ac470827f8b3247c20b5c293008618c43d690f902d6241430391e511fe135c1b98ac5120e12dc12b8d0b11f105ae282859702e639ba021c9d70526010a082d0890049033e7688aa88087184c31587ab0e0a1ecc3c387ad21f2191c12a9329238a010c0b591330d42141c0c7931f04fe1524067833b08f60412925c1691da149160788924a43f065c00d8076a26743e49949133238904164028104a42f128c78151c98aca1b9a4ebc92b0526184c31587ad0eee275a8d4c39d1ba144ce0b480eb1da134be1c08e0c999f0e3c1a4846a86130c24697425d8c520972591c2fb199d2c6e58d8b2288ff185c23f4e0d891a38321a6c4250699431e2b291c89e0f118c863487d85be21f2698c5671a61381626a8e04963f02ac58f4e398a1646a26d4c0811c71338e2238da898570b3c7834b298c8e338a084c2a7021110be03f842e80fb019403e43c98aba0f22115c22b1855079611e81e48e4b135439245758aea2ca2411d133104501a67498068a427192c7754b59a8ce2d6258fc0b1163d2c667498b18a42324bc2cb892aa3eb165c8fa52099226122448a52038df601ca900c1c5201947d679391f2a3bb124c2468a22a3b703ac83747bf81e21efa8eac255130147261b78536a387184c3078a46a383124c4a8505f8242417c26686011d09417e09084ce99cb1d040fa88c891370094266442799ca226a149c4270a9a0a4c82f91bfa2be1b9c1b58b2f0b9a206c883c50b0bad352626a8d489f6b15744c94f278c1e46fa114c4dd0451278e26b836926be102c3f689e2884f15341498427220e4d7a213cf27084d3d262498a28884f3ed4149854d0b9a232c2e28f49084e47027dac2930a9a173446585c5084e167c8e08fb521090bfe02882fea3831b9c1b5881b080929262498a2e930f29244c38597131529262cc859b14910f9616e83e496874d044e08599168546fe30886131469260607889809b83047415f40fd81fa41c255ac13d156900d601a8dc11bbe0eb46f651bba796372c1d48ff6a37322145174cd78b32335a8dbd28314990c6609e88a0800b001482f83190525304e05c8c1286330dbc2a683190a6e0d9c6a792f8a3670dcc29b43798c0e14b41bc51ad9a9e2fac33d51a986ca42e2433d17d10cd469604a8406a20718947f19224800b417c881836b234a417c00291a92359440e82f8005220646928d6c00520be18a42a691032236173437a849b0f3a493a881d1ad0a9a42e4285915f220546a68d6862513e60c04912801f0a9a46cc02c8365287a2bec8d48c911fc546ce2a690b90a16440a8d2d05f227715343738292a223050415251038a9a173440d85d686230c442dd9264a1c30dcc85c50d1a0ca15ba863c0dd14b50d860188360a18302f41784b03817233021b0c02f003a0d82433d20f04560822397c49f07b10c86190866287b7142459743d3a64a07621b0c01f0a9a0d8459090b882fb29640a2400582fa417c314800485ff026440d9406800b2cbc2f885f70bfa15341b58c21003e1cbc3038b0310ce0bfc24f83db07a60ad400242ff8a9a0bfc7724b03965e17c42fb85fd06d630843738607287a1714465884f08564d1252ccd4f0b891afe9a280510aab1fb4202437988be180a17fc0d701e6015400f854d0a6e14cc1bc8b20853b17fc870417d9a7a3874314817d0562153482f90af22210a4e2ab8561127905f6860854d20be38748578d3d16060a4c881817d22364fdc36b90af0c0e17342e2879d1866167c26a8a59210905f68578d3d0a6e42e4286829d088205f214ec0f718b201441c442938a9a417c70e90af1606434417f82930a5a34f49fb86d7003e0d941bb8afb18b2181c07b91a9192204fc08785f3052e0504195900b0cc2132c7648a590aaa1a82149c01f20be153486882ff06ca0ddc57d93f7215e14cc35f85f1053a0a4c469429d853a469490742ff8a6e42e428690c7001a0bfc648810ea15f0dcc8578e869607430469e8e1d20be181c2a68b03220644ec9fb86d70b9a1714619859f09aa3eac84251a982aa06fca1c817ca34b06fc12385c6a27714dc85c85ff0be2143486382a49607434400f854d01ee44ec1b2837715f62c0c2f88533192205f4916815522260a6c17f81250b9a206c1c4513b8a6e42e493f85f11605444607b8ec90aae1a82883d2510b89440e2a68d5ca1df175c71d840494e714dc1b28a72a1c349fc29950d18a9a50f2581c2a116060a7a6a6cd4d09e5431e0df92130b8d43062b093d8960705549f24a598c522c3452c91e51605264e4c984931659429e7248f36a107155c5b84fb58aba137c7da5079a2fa45ac1044f498aba3d225a0cb5f21da2d023d3c64b0f4d417e2ae90258aae25a20d5c1ab020d3ed62ab8b5e9e93155c5c4472b8e56036a793c55704812c6e2ae85611635) (q (ReplayFast.packedGroup 6 0x25c1b6921c86e339cc416837080730fcc01c887d0bfa2cc217cc1d119a242c489482f89a9b0fcc22283691a1a1f8409e8d4ca31330a44c150278a8239ca780d21914490f261e48f0092fb4b2c69c859f24650f262cd93b90c1a3d9c1e480f112fa22444c14bfb805e049a5a4d12b1b552a8e2cf8bfa8f93191455146878d0e1f223e1d1f10a3e2d24813451d81e209c428e87c28ba30c2c9b9451f8a3e17442e791a0a0e74a6c5fa9027a0e6173c2ed92e68f374f543cd4bfb8aa62fea715c373252d042e131810a8a1f1824813434d8bfa0d321f8c50f07e1111e22391889a6334c47154e25a6363892620c649188130ae1648c2a8493028c1245191809e46423cdc64f0f3539f62848e7c8eb319243ac442f882210ba881c3012205392e8c78e4aa7832aa42cd92489cd739ac8f853b982e64a7268ac1d11a2a38da9dacbbf19ce06a464b4481999a167c24053af9d0a13ca9d5c2e50af7167c2bd53a9855a0ca20b0c1610b1d497ea2a925ea73b022404684cca72f427466548c384be230c16a482d8b3e20b29c5d09d15fd4dde325864715012cfe21b9446950b2a149b68b3e984b03dc32391f918494dce2d992649c274a449768d8a8fbb111426987dd1c253f1e7e384f2a6df4ee491c829aa6cf13ac8058ff9200a37341d1888c86570c041954c2981e2174c614862aa6bb479c9b78bcea6b30314108419385ba0bec0c94ba38a0e2e8a7e2cf551b9a06a47e250fba1f6515a3eec7dd16f908d616f81d104694d5618b8fe11ff2161652e85850702300a9a8c3cb0935346668c9270a3bf45f48ef534b98c64f3c03d4f33a7f23cca9a2d4191e9d042e312810aa68300d41eb80b6a67f29146244bff8c222ffa998d1c7220903a66a280e8a64b1354a17531f8e82460a98ec203012a2e5a6bccd79191d4c469ac88f4971b0c4c5c640e98cc203a2085c31302160a92980c2b5056e0832976d2911b4206746dc52eb87da02fa927c8c9024d31268468c4880270ce40098dba95072a0c2428a8e8b7f16fc2de80be971f27044df89c3171e493a972d2e523e14ba6326916d15ed4b967a491f282e305c457543f58aa61414a1f83f4a23f447c5a2505b891a2452504ca0910d627c200ad05b00294b8e5b58485169d4b662428a2ca5ab065c378816100d547be8a491eea37f15948df52d387e61c72967c54d18420a4a966c6490c96245a963ce5b0a694b0e8768b5aa563006c04c4b4ba7560f62580cb3316960e0458048b38b664ac4664429f8c4a0a7c91c867e915722cc4558000a4a7066c89c9252a583192c3238aaa830f1ab40c3867ca57f200c33f52b9825204ec09e867ea563305433d4aa18816013c04c840301562a8272dca451cb5480624f9200a54f0bbc2c748b9811a028c79b4733a54e22e21fbc03307ee1cca957c3cf08d54ab6308860f16bd4a9e2fe94229e93183c3098f48a49f140c3f251a786a61c925c1c6450c922e0a8c9c3690c3d44b605c81d922590c76169831d225b0b4c09d909e8d2b1f4452e8695182d448637d8ba90b19413e05e819aa04f135c836501fa2c2171256bc6fb208200c456b501b9a1a3eaa80cc0bd2715389e71387489cd7212492741dd8a1e07741f84ad78a1e39aa52ecad714120b9c52e487f8c8a464a403c80707764afc6f84845908a21fc80c902b073e4082422d121108a409c1d0901ea0330eac1cc90388fa31f445654e3b89a238ec8d34ddba036376c1d19018a083425493586fb017a0402735d3c90b1938c626d8b7687e30fc42c94b7da082132a551c64b154508a61148b7d09b62da2354c6a91cd5382e9a58e0b09b62dba213c4270761380e5d4879c9bf31964718840a9b4f14bc2b54da59b4a369a6f2c59919a5109e896837a877b109c6aa43b7895637e21d8ce031bca0ef41d883b71bc53f5e37d926b1a7d3f466ab819d1ab1380e6f28e0307660eac6ff4e039bd20ee48154dfb805e0dea6dfcdbf1fae0e8c7e84de59bca37ec1d683af1c0537ee6fd83b5209d4a7e215867aa51b143429a442783de067c213527fa4fe4a32942c6f10fb202ca898d1311b353e869428fa0a52f2b6c43c874ea50b34f4942502d89d640b2931d2eb24c5367e6d083991b3d3ffe94b853d0a7e3ffa94bcf8d0a763e626d2d2971b4a0ecc7ce529787720eac6cf5293816615aa946cff925ca3732898cf8d07463e42816c88d201537968169027077637927c2c7a122720cb27a5cf85256236440d18f4a9f0b3e148988f3c9f5b36447b883a31ed536d696c819f075e3d926d3cdb51b4d3e7e7a883a31ea536d67cf83af1f5906162978184844b08741128db49f473e8c6d2839f1b413e8e1d383b91f4534166828da6a4fb369c7d283a31f5949ce7938cd2a25b0cfc3ce4c7198e2068c682cf9f073a3e92587c1f5225922365878d04806b00d44465259a4b249cc1dd83ad1b8949ce6e883af1fe546ee8dd927c98d731ac93992c31b954a16245895aa4ff49fc6e5839f1b8d49fe1d392e2a4fb374480483a31ff949e65f0916126d5498e9318feea4e74b3c1cb8dc4a4d34abc80350159ffe3e6429f9014a4c737341ce8ff8a4bb4f9415047d7823a1f5a92cd0091b960ed47f640159da221e41b984d7281a102c02880152782026405592b52179495e307861115a11656838859520dd27b630889eca4a708e433e5251a39e) (ReplayFast.packedGroup 6 0xfc494c8f8c87e3067c0ce8dc71f86318c28f423b85be194c30380390a123cec0e8934907e22c64558823b1a9623243e187192759037e06f9094837323d40dc891e9ad71eb43d5875d20ca0dc26afc3972589350e8e3908c9a3b0d3c7184b778222044c00c80a720fd11d67ec8fd31df611d477c447996ee34746a1819d25da11e46b64d439b1611e46b54d1da52206a40d18eec9a2b31148d64b7796ee11e47778ef31add14c66ea839f1bb101be329864d062e01cc1ee85310b0a01ba688c6f1260a082a686c0191bf5331e05480a7062a4ce25e6c2b526b201e2458d12d024e22c25c7c22d21b92e061cf8dbc96ef4bb47a34b73846e1f6486e4b6d9aaa2a141d188cc8ec324f449d876111cd215642a838e96932f848b0867a96630e3c7fc4b21a4d2373a575c26321952b86312830126de4892566c3d1255d2b2e8e988f4827f17cc09f4ac1a88611b23e2c0050f89012603a8c6100912ab61728132915722ac4668397150b449c8c38e8294d345f49f282d29493506c019817b14e5090e00d817b06ee025c04f82428677143419d474f8bfa4d1c3a74a1b8ca213548d14a15a5fe19ea2a5c4df0a95282e6a18cd2941303dc774903f1f662fd477f86a090470fcc9cc46bf97c21fb41c783490991019e2b2860706d647245978e39192217f42fb85f11642019c35f46eb82de1ba2261c6070c4a16cc6648c7b0cf634fc189830b1046109426184ec8a97185c2c0854b0dd5214671680f710a1281e0788d1d039d201e40393cc86f32bec1bc49ff8a124b2a4f8c4ef223642e24e2c6450c922dda4d4d20f238e041a4cfc36506ee2bea4cec2ef0b89262e32f9319220925fe0788b4e88a7166c229497d8c8a192c4ce487d812a031a195c2e1065506ae311860503560a6a42bc1a31d15215613a8d1090a348947058ee690133c4c862810e8213097c17a810919f11f7613a8ce28faf27cc27692248fa3192c323891c827f17f4300813e8f6305d45a4479584be33423acc4370c361e52392c4910c2a0e0426f8e288e1b137c87b45178c4a145a34ac4d708051a1e049840a8bdf4a9c17781d325d616322f4cd392596003c3f08e49027a332a229c64508a51756097879688a705d422945bf84c200b431291052205148e1f681008207189418581028a3f011c205451ba606453228bc30b2615114e3cf845315d510fe222842789ce50b2206c4a5084d0db62f79172857b0a642c781d500650ae6018936484bb16fc97b40fd87e603f20ebd1791af105c62cd8170839f04743d8416d85c2153a064c55d01910046671844505720042064c1d700861754064918f02da0b7c0e88d1518320c3c1f6931e82db03240eb804304663c9c31687ad0eba43e40b38a09141503262ea81cf0192075c021860909ae0b7c83640c983ae03240e7816d15c22854534811d195e2974386416da3ce1eac38290650f5a43e43068a9b03ae010c28f93bd04ba39d494e82550d1603ac077816d0a2e496c21a8bcb09060db47399429057a110c3b788570d0d0db652f8e0f159909768f387ad0eba2dcc50589f10f9621ac52e41cf8192075c2ea81cf04ba25f45e68e7484bb075c835862d0f5641943d690f900861d6426e8e7327561f2a0e7c0c903ae41ac31687ad0e961f5c8f387ad21f2075c3ac92190fa2146c50340c983ae18a42ea80430a2a135442885e907e641ac31687ad0eee1c3c0e784451a9a1c9468680fd0fc2202412e835309b2120c08b813d0192189c72484f30fba0bbc20685010b22148c0db817702da331c534906b0c5a1eac3aa87cb2686300c52e822721ee215c42a843e839f075c314804320d618b43d6874b0baa17a426a885110fa0db485d83530d2a1f5c0e787cb0bfa4d6a43ec1d70086175431485e91c0a2c3424d838f05564d523ebcacb179a4e923e1c1d106391d665609457141517560eb80430f8608cc3eb85d50eb216cc9af91930b920fb4061883923dd1d6628a80b703ae010c119897f134a26a44d182550a061d623ebc7d70baa1eb487c922702ce4622119d18f0b6608cc96585fd0be22cc466447c38f86175447b47c38f8622940eb862d0f5a43e40b3897e9093136489b47c38c1a184c43e43e58c5215aa0ebc55d03ae0f262cb944e83af0f240eb83e509ae1f0c44886092136295c4cf8aad251218b494e87ad1092145c3f28b6d09ea10f45c047c387ca18246af81d68a3f135c3e1851f234e2a6a1f2c7d707ca1eb23ebc6311e9218b21f2c1d707ca43e40b387d687cb22a41f245e989aa214401c43e5a32e092c1f282e1232e153c1e4897d0c2617a24beca49185228ba2f4c3c90c5a1eb487c85e91852515c52445e98e1e43e486b8a8502d2286a2a7c4d507e643a42f585e90992322c965813d234a0bba1f2c1d121260fc4894809707ca16d42e441d78a9e075c2ea93b91315075e44886290a2a25f41198e4b0b6617cc2f8858f1b26075c00d802d26f21fca4bec3c9277221f22a7c54f138a0f240c9897c8a9f153c4e2c5d5243227122a7c5150a9e184c4ff85d5244e30a43158995171e1eb24ffc3c9046625f62ea92191391153e1e4887d04663c0432491dd185246242a78a2890fb17544c7448185c2092c24047d785c24864515889109ea41dc4ff87d714810f261e48629199a167c3e282e5105b0ab409941cf801e25f40e78c8486db)))) (q (q (ReplayFast.packedGroup 6 0x26c7268f91078a3e34208821b09523cd4355809089530efc1e680c50b4a086c7248f31016d0efe04d83c51f1a16947268d9b09521cec84e84a7030b029c09a8dbb077d026e1e285a5043603040618d9b1f02026c7c580530cb6231403881af006e3e5c75283cb08ce02540c2465b9f220f147c684110436450a04dc0c11b363e3410d803b00e21a6c351869f0e8e3e440618f810822019410d878f1f1e070c78880811cfe026c7d38f891f32196c7bf46a59ada1a8a1e2c5a5078a1a9472680c1018622da352c21b1f221a947c080c51b361acc3f6878f1f1d1ace25487448d4b16941e2823d17c20f1c45b43c5878a2f82256c4fb1f2912a610d869f1029086e7c880ab072a086c7c983ab073e3e2c5d38f8c877f3a942548f8e84373e4405584ad04363e5c1d683be843712b41ca916104363e621dfc3bf1f15086e10d85a58cd23e5210dcf91082a12b41ca80ab014e4c3c37d8f8b1f1e42541d78085005e366c06280c1021e3e047268ef50af2086c0309230895b3e448988f8d018a03040328411072e0e847c08e4d1f163e5c03f85790d4e12b47cc821b245112b60628f8100ca3e4420880c11c9a01fc2bc86a51cfe3e2439186691f2a12b47c78dbb094e4b82256c0c51f020304726807f1cfe3e241a0865b1efe1694256466989f63e4232dc58924cd169636f807f1f2202ac10a9125026230e42b68f111f2a131c95a4579812212b68548f34895304c478880d91f9d103e28a80b687bf04d475242218c424dac60a867c842f30bc616866282974464648844e821b18947f18bee81eb00143e540a181e224d2039ce9d1ad2067c7594013810a004a031cc8b24ea321201fc5f7269200fc71c853321720daca2e865b00c601d442f80a901ea0832031c6510c9e46f40398da32216179a01fc659029600fc2979386807f194c327814b184e4c6c62b865b0ca217dc0f0853506d60d9489185a50d621acc0318217042219a4050803f22de1b5408686e4842f194c3278c270d66018c04583fd012a07e403986c50daa1af42078217266e1b9493589bb0d8612b4371414b8bee196c326865303c20f7c107853504120ff4631807301421ad436286b105ca319c2e1814b095230c435785790442018455e43df8faa17dc65983df165e011a3eac52f0cb2102a1fbc12307ed1e66328876189aa39e23abc2e10a1d11663a884588e23425c3884247848e3b82397d0590eae11fa38fd249019238b22d5ce03076114c66ed85ab0a6108e611c916a8ddf03c4516447988f23d2a335c4df0faa15ba2dad0f91a5916b600d8c348b570ee41d3901688433e8c93e42ed894e13aa001c4a50005003667c911303aa097c37791fd05ea0b74084864f0b5e17bc00683dd0b1216d42d585c911420484210800520ee0bb46ec91e70f5e1e140b9895e85db03dc002817f0c9e16b41768e9117ea4f0494d45ad99463a7c331813507fe391a210c5b5222633e416e82f5001a16242e4825f0dde228409085af0b5647f42f7817f03aa042456585ad05da382c7be42ed856615b4139842105d916ae37782dd1d0a2c22210c2270842498433593ea85db089c159856d04e60bb438f87990b5610547b945ab84be1fb42d545b587da00322d6cf5f09f63d722d5c2270b5a16ac3358f6d14d2150c79f400d85ba444c0ea825f14d20bd42da85f11de600322dac2dd04be1bbc67c82f50b1a16d43978121194d1cbe16e82f51df61cbc15a907f009a1012397c2f505ba16d467c832d0b86097c37782ef027a17bc8fe81090c9e282483b83531766071424f872f10a21e743b04a0985ba444c0ea825f14d216d42f785af0212193c83b81c5093e1cbc42883b116360e444468a089df7093c19645efa3fa0bd416e85090bde16349cc8ae58b860cb202cc059080917be889858919f2466412f86ef0bde04f432782dd1cf247f4791911303aa2b941fd8079013e3f5c0b482dd0c9e41dc1fd8cf90982042458684a5025a214486f89348bdf14242f74dd982e637646148b469df3128ca24849e871b390c1c648b1805e00c445847a18f42486c0cd49e78cae279c8f94c41a0aa43840b4854d276d1c2621e84e3188108d62848235013d09ee30c827b0e121e8a4fbc255031e27dc66e451d8e9643e428e87729de70b74773457f8b3215fa777c24b05f13bb6310856327053b9e12f91df118509962b182df2836099217cc5630b9909962b1862321b2230a0adc2dd03a2092c1c58aaf02b6099417c4e83800a229208cc16f0231363e7d68d8f07720e7c6c54e4b802e411a53cd1cf14f12c9631691e70c1e2c92718c17b02f200ca714c2a90c460ac26fdcdc31f12069c7f24dd9a38225ea6eacab105b53726171881905b536e68ae85c69b4336e46e48df3034a36826e4c1af03463ea26dccfd51b72069c7c14dbd8aca36f429a8c630b9136f637a85c881a7158c0694d6f8c7217326b6c7471abd269e0b9816f134d34761e793f6938305bc4e04b7b80b2014ca0b4b659b92373c2558d7a95cb2cbc2b2850907a52ade5bd818f14850d3e68e834f16c9296652c83d694a349ac2e248c9891a2b921f8cab72549080633088c914a2287c2ac8a3907020b841558ffd0ad619841f8820125fa14bc7e18f8d0a3e068c6e343f1a8be287c51c82e105561984528855907020fc4464c6fb2236100a1f8cf511ffa) (q (ReplayFast.packedGroup 6 0x5740498013004a0fbc63b8163248200e40779395229103be26a806302ba024c009802507de31dc0b1924105b6099c08a82a904ee3c347a98f4f1e863d6c77880d1082a1fda076c06302ba024c009802507de31dc01c80ef01da051c2e480c308f602620a3c4d502c649045cd93e705b503be009815d012600941f78c7707d600e40298d1706164f8458840ed80720574049801300c6135401283ef18ee058c920805301da030c8a487bd05b6153412982a904ee24246cc890481db00e40ae809322f2004c26a802507de31dc0b1924105522312031c4d502ba024c009802507de31dc0b1924107d600e405c8d4910722f9a009c0390026014e26a88b8804305cc0e5401382ba00e426a86511e6e02a416480132532483c0af8a7b061618943e3898b05b5004e01c815d0ca213542038f3701860b2495185c908061734010854d00a60d4c8bc84a700c6048c12493190ce619e40c8865f058e291430180330a02051c709892b00ca05cc14880ef01da004c6c68f388493135412442c989aa00e40ae809302c90926264927504910b160ce81a9174907360d18c748323198c2f682d2812713541f987330ed2107c21185930b220fdc09085fd05de1324049838c82cb101c9f08f3682c7197c2f6909e82bb064416e82c1058a197c0ae83f302ca00946d7816300721ce41f58651039a0b241678c1f107245b426284f2859f19441f983eb1b5e1ce416485c90e7e180c2628d06859313548c9856915822b3491e82b1186e0a6c9c48043159507360c882dd02ba0fcc012803907d60734274883925e507360c882dd0cbe05741f98165004a36bc01c83ef07d64da4045865103b2006c016916d286a03ec05f84d50b92030c205837b21d613cc31282ab111d06460ae83f309aa059432880391776198c0c88c1d151a0aac4d38c808323194426a815d07e6198c01283eb0bda4eba0b2c4c70049058e01c815d07e60f4c0b28163004a36bc0c886510b8a19e433982d50cbe180a0c8c15d07e60fac465415d9c86135401c8f37039a135432886630592322c222844d250200e48bc844b2482022c0618093006605744d38191025e3a320e6ce430bd6322c0918039059e1354302808b1e6e100c05480c3012617340e681d506be00ca0e6c65f065a173430481d900620dec1e589a7192613f464b403989aa194416f8039039a417c33180230aea08441048095199617222bac1cd09aa0b7c32886631cf200e42ba81fd1c8515d601185ed05be47441069117012a26ec2e4435f86be15aa14ac295020d073601c82df09aa194426383eb0aea198c16f85ed00463a14938909f142e02540e6457580720fbc1f584c7011a0b7c016801904ce15d4742909f142e1d0404a821109aa194473c9302807313549ce8039004a135432882df25ea1322256c1c51d91073616f820d0422102c0e6833c89532d7495f4471a45a02ca027c04f154910ce0c78036882f173415b906925f20d2c52c440f92b60e044a043e19d363ac40cf8d66879b17f42968470878b138c56c43c1a3c24b8a1dfd4451ba50e16378930504110d762f89382866f0a9c31191fa85470c0422042418782446a0e5c16f11dd06466bb8f0903463c2a0c2cd4f28aa4bc2022c973182e0112048c9730d420904764407185464052022cca51fc9010670c8270807710b433c92bc806f19a40488f95039600ec01b83372262011c72640379f2a3e440e58f8d000e3a940208d9b006e01c43518747026a3e3c20b84328083011401d804100f5011609a8f8f03963e3420b833900763e2c02287430f1e3e42022c7270ece001c7528045026a3e3c1f0835d094e145405b84ea807706441ca81351f1e072c7c68339082e01940038ea500820f341e58d9b1f2e00dc038801f00761a6c8a083851ffe26ec7c48e7b1efe332c09e818483233e2c0e58f8d1f2206441e88d9b0d4a49da0c8cf8b026a3e3c7c88f8d1f2e0efc788813d1abe1d143a191710ece06449118fff094e49320e5c1351f1e4c3c7c58f9103960e541e38d9b1b0e49da10ccb0709d5072e2149095000e338c24e4135800e3a9409a840f1f220f147c581cb1e22020425685a5095202340208213017e050c7c482271c2e08647cc8f810b1207e495881d8895b0e5c20880650d05072e2548041011a072c2d244a99f221094256440f8fda3e321efc4a725690f160038ea507fa04d21dfc007077d0d6e00c82671a9602620e5c4c7027a02fc6768129005a006401780e5013231dc66881c905be26ec11681cb155d0cde00383de826b04d4726409b8b9a1bd4299403b9b361a7c40a83c51c99001e07b80911f22114402084671f16001c4bc8d9a800f001c01d92770d3a1c9c8bf835b1f1a0cdc04d400780820e5c1d78f8d000e366a079c3af007649dc19b92aa81bb03dc07980dd08d50f1645b881b11a5035e06b914a877f04bc752421ba2da36c20c2c12f1e21026e3f68f8e80830104048cf9309fa3e42020c5a51f220f147c680650822026c72683bf01223e2c2078f8900820f447cb8d5f0e8a1d0c8b88767032206147ff84a70b0d01067c880c51f02086c0208f991bae1d0c2e586a70af101060328f910822103c7c480410b0d103e0628f8100fe086c7c882190d0501060208f91066a086c25381311e22131c7c792230e761ca4724840f06b902461df80c51f02) (ReplayFast.packedGroup 6 0x177e3bb81730bbd1a9e2f891e28d4b1eb487c827101d61a8e1b988bd052e128a34fc50921c11a7616793a28d3730cc8dd46698ac646cc772943d192246c232dceab2389169630888c88b2b4bf4688416da32e05b21b0c36105710b3e2b382ce887f135421f442789aa109a2c3c607258d15e60c48db48aef2ad47504575810e4c721e7c3cf22450a0e14191de8a2f18a42b5943c80e301c466c44fda22e131e0fa85cc83df0c5c80c82df0aee3edc0f744c5a7aa08ea211c18f055a108a23dc52f080235ca223c5652879108e0998237006d107e125935286570a9c19542cf859e1b9a20ac2df0f85042e603810b1759103e2e4926506261d02204cf9f1b110fde2d98c7b281e34fc1fd918322ba027a1f5c30b04be2fa46368a8c871b10cc4b943658a9a457c5e9435f8c0e426a183ce3914910bbe3118cc485b73b1c31c8ede85ab05cc96b42cf8ac60dac20b42c985624972163cdaf14290b0605687d70fd1023e4418309271619f2027c499052e256c160804f058e023c4b284db087a288483a408f8c12023a163c499052e05a486382c382e625b2047c4d31a16484c48f404f8582126414b895b058625b4565808f12ee0da49af804f07ba259482c875f0ef225cc55f89e2811f15b424c829705862b2c4b688f50582464c9af87dd011e0f7408281b919410b0e2b289e285830a5c24c82c1052e126416182c712d90b0e24c82970c12165c4bb84d719d624c2160c8f50b3616644b682c112ed0a5e1618005052e032481242c3858e120c31887ad05860b24167889112310b3e4aa875d21f221ac4af84f527ae23ba164c2c312550b1e2b290c706de105a161c0c90932120c31887ad21f20b0c26b836926be1f7408287d1158a0b1c2ca80eb23fe24742cb91f0858f0f7484492b5058e3eac3128c3e858f18c43d6875d23e212bc2cb8962820b004c08242c385860b1c30484d7232624cc2e8942f2306081417142c78586120c318866526be35341ee89270f5a1d7482c89288587120c31887ad049216bc16182490c9e120c31887ad20ee0b840b987cd0e6e238a161c75d124220ac4ae864b10d62e2c4b3816d11ed0b062849448852f0dbc967429588524a7a13bc483021b42bc78183730a5611cc92a80dc81c7218c185825f18ca038c08640fd888e0e3c81e84eb002603f2133c5b915fe13a458e404fa43a1114837804f0fc1040e15881028493003406442259106010c95182fb0b861a0210dc0a10d420e0486741ef99ca171a0edcc291269072e9fa85328323097c68c41659e4642220b1ca2919ba270a0afca2319ba26f20aeca77164e26e409ac5070afd03be3088e6c81a700fc73c40b380260b8a057d40b1ead024e55d8b250f5a1eac87c906514f22b1c55940719b7202ca029cfff1fbd00e66398e42802700e426a8651002605fc73c879b00a6009444d84c90586034a029c4d50ca2004c01c817f1cf2014c647852f17e21732029c4d50ca2004c01c817f1cf2181c920879b223202341f58c771b5e014c29585630126097c30186251c9213cc58180708127010c97e82ab12e6024c0c7813480a7014c6e48f05112d01c65888d1680a7055c1e9401380261e6c26a80130c0e49040298071024602ba069c5f30cfe0592057c043011229cc2b189730556024c0c79299006d024e0218a1280e3135400986072482014c02191c90ca2226c04982ab12e601c405785fd0be2142c06981db17ae051c01b40af89aa181c92080431136024c4b982ab239214cc29a836506ee2f5c0778147006e1bc40cc8237015e37520a3c19f227903be3ec85c3251e00da038c01300a6135444d80710127135430392411886034c991407189aa226c00986072482014c155809301de004c20484d50c0e490432880530556472403885330a6a0ddc6de934b173616ec339919b1c8637545588daf043503be6bd81311aa101c68e484d528b6181c920804312e619442fe85f101a6076c01b80710a52102a049c01309aa181c9208043012625ca069cb9b25bd024e01c801322f213548e486bf081e371a029c4d50026181c92091c90072014c049837301a6059428b80eda7460ac2069c01301260ddc0b584d52336014c12f82730ca239e43039241239200e41f580250df631dc1fe8daf01da232c06985292696180c07782c100760a2414b8037028e067c8c041479b8e35c46bd8dcb044a10445a640ef9baa341c2e48c1f10724172076c25f0616189433e8b931ba9024e009816b09aa466c3288e790072323c29a928d08160fac0128c770be20c2404980a927c207643b24093962202fc96f92951a2d014e26a80130ca200e48be8053012603b4441816481db1354303931901da02a479b40ed89aa1944083862502c9024e01c84d51a2e0c2c0b24053a2fa181c791802518ee36bc07640138ca20574049801307de009463b8daf02c6014c94c80ed9a2e0c1c14a405380720574049805309aa004c01283ef18ee058c92089a680c705cc0b789e480a713540ae809300260fbc0128c771b5e018c0298d1706162df2029c0ed09aa05740498013004a0fbc63b8163248200e4029840b01de2e6c6ea805703dd03be26a80ed081605740498013004a0fbc63b816324820fac2e485c518c603bc5e2814702be0f2c47d81ee82bf3d5427e8f52828f0aac87586391b1e02da077c5c909aa))) (q (ReplayFast.packedGroup 6 0x4aa44aa817f070200847a84453815e140c1a9857f0c8215341484133904204ca114cd051b3e0ecc1d38f9a82b70e3c1c88031209d04ce8c2846a815f19042b1863f0afe190483e90f1015e07840bf813314a62e2403182550b36320c8474133a0fa19140f0817f0a9a17c42f9845316be291c26f816f00b63d5c2cc90870bd22e12057c57f0c82153483e90f1015e213451a8a53148e26240b9822913fa056c5278dab02661dd2114c8d70df204ce8328aad0ce102be83e89750d6605cc320854d0afe4b5c3e78c470e021d4437f877b1b5608a487685270c7e19c42b782e5026605fc4e186a5015d08a631f85f520fa2da44e68b670d761e8c50d82288d770b941738cd115151ace293857f0c7e190483e8b5f1712137c359900b210e428c9a68b408d672d7c245856912751a9685190868a4f190495485690ac605fc29389df139a26dc0b9848b1ea9149e95486410ac605fc2a6857f06a615a40b7852712763d542458b5e800f001c2c0cf57033e373a2bfc5810afe1a822c0c63f01d616022bfc6a30afd0ca611b930506511a8e8788677831e00dc11b9305065d15fe075863f0be62f2c2bf45818be62f2a2bfd0f1262d13e697e838f049631c425bcd751c0211f46f7436f892e02da0e0c16f1395023e04781c126e234f41b784831e06105e2b28416811f12dc2cb8629019213e4149929b14d618942bf93110f62416c185886d011d15fe2918e2320b5148e31282df151a0c2c53d8883027a4e5c33e44f9890618a40e090ab1f41019e4298066890b356c7e881a910ad08be1178b8e8673170c86e822d04410a0e71c82b881fb095451d91c480730ce4068891b007203f448c8563121e30ec47c8f410cd2386407b818f1d6503f614189210c2a03f448b891509be21fc2cd859711c624740b6890e81fb03f4141892101a2137443f859b121e2fcc47140398b3e0a0c490891b0b4224742e4848507e642ec01c8590890b246c068859f0b8a0a0c49085a1123a172407e92bb0c72121414c90eb06320e3c2758b20890b0a0c49084d909ba44dc48b40fd81a203f431d862311f2245448d8339031e13e448c8f411f66122c24283191a62244a27cc0d101fa18ec31188f9122a246c14189210c8a0ce42818153086e10f44898917214641c41a980eb052103f60688339050624842b189190ad20c6448d84f919c2245448e848b09be0e0407e45058c7638a43204283921e034448d8505123a141c19c8ce112324c8c8df859f050514160688621046616cc664936b0286243c45483030a4613b219cc3391232034428282cf063114162ac891a8673154c48d4259800a18b2068c91f0a0a2454068891902ee247c78181690d4a1cd2068c91f0a0a416c0bb80c9122a1cd43d685050fde1fac068891720e203ac16a4177809e128a068c00504e61cd43d6875d21f2416426d8caf087a38345ff8339106a034435d812f04e209640bb86848a0b24543088913241232aa141cc3b11f2246c18c8eef0ab21c8447140cf8a06059c0b985532395010614186b30b2e15fc4eb870f21f215b414980cf008224648e7920702d24924495838b09ea06dc9b6895e80831acc2cb856d052615fc87c89d70506033c28280410d46243a020c56d05060a4c2bf90f913ae1acc2cb80cf0c52141415891e70f56419407b804102d247242528b0d0122160427d90048a0b00fc149862905c241dc282816900834edc020450585c200fc83b824b23920e2c5e684a5161a309c7a540cf91de238c8e7920702d203ac067428380261acc2cb857f13ae1d2c314856d050623bc28286bd11d219dc55487f08d7b1f741b981050d290a0e00986b30b2e15b414982df0506257c90c84dd23ce25249a187af112215c4021825f0f090a0e314856d0506010c35ac2ad25510a0e2b6829323ce1eac832938f002615fc87c828302d209c435085a11ce638d2141c2df0c5247245e684a5161a1ad4158828304963d2a35ac62901ee15b414993c5012206249ae46b38ada0a4c323933a8d470a4c31487d30d4515fe306856d05264352282c9d711d9037606e847289f3244c1ab845981e20fd60b982710522116438043199246141427c8941063224fc1fa893b0a1216bc002800d128624449db920702d24154050450589f20fd449d8319127e23f41569285086624f227cc319127e0fd449d85090c0e193c2b181bd1842248c61d88fd033224f4777818f273200dc1fd8e2e87eb13e41fa88e70b36248c18685050a9a4b2447e86fd265d14161fa88e70b3605d418687b889f30fd44738515016e250c4a0855d11490fd64918515016e250c18c893f07ea25041248ddd12210fd649182e10a2a02dc4a18319127e193c3fd815b12220f0c0b68935127213e4503431986320fd405b89430b4224f21fac3190b3e4c8c359431992460c6449d81730b2e0fd4909891087eb0c64282824b05c224ec359810911fa0fd449e4505863224ec28286b311ce248c2bf8911021223f4406854d0d790c6649b86b511ce0c644a18599061a44542b746bd8b321acc18692c900b623f235ac6b50d650c66359831911ce1ad6777892286331acc31087fb127a141c99185b90ac615b40f089230afe24442e68b6106323072359c56d12820a4c49e860f0c5a1eb4491856d05260c3490c91f313ae24d42cb88e712761aae170803f20ed) (q (ReplayFast.packedGroup 6 0x1ff41ff8f1688e7326c43244218e1e4c4c87c86cd010201fc420932919fa05a482a885c87c34c4c43940db81ee182406d43bf826e20dc1249313105d04de09b87f486572a3425e888284db07446a58cd109820b948f48590826f04dc4128081101609b43ff88050f2e1d8c38b931311221fba136c007090603c4691413784da04dc19584d527010cae1958a1b09aa0fcc79b80a7214e467a195c7ef19aa286c3f18599103d04de13688dd0c8a020403f832b10760f8432b8d470da61bcc4538137077e476a1f0c83b11ba16642cd88d5118e019c85d88b511260d4c1b988170e4a229a195c32b09ea229a195c08100fe33f436591952626004c43b426d810201fc136832b10ee4c4c389871507261b4467e8137114e03ac83783bf0c12134c84d883a877f01fc0418cb906e6231a195c2dd116a020403f8e77114e03c43ef8cfc84db1884040808504da078419583bf07c203dc210810916c24e0498b84bd09763a02210c083108238641538ae10e363ad21f0c6050ca21114269924110824c241538ae10b7e06fa1dfc26d065601fc04193130e260e4c65c881118761f9a195c32b0fde1c44989432b8c42020404282dd16c24e0473b84bd097603dc3ff80f11d0109b6328826d09a6468c3f1426d810201fc195813704da1b3a195c0f10ffd09b63a690c9000e120c8e2826d0bc2115c421832b10650dfe1bf873c85ef0bdc95042fd85fa1e321c2c4d521350d3e182824b172d0cb68eb803885af49fc18c419d9b1e10840ce819f1e962e04709429596322fec16b41f383e6060a0a3c147077d09de907916b251908de6df8d8f035205bc13b42298b322ca20c2c39f071105760ae897282e3140c2a9817082fb03244c9415b9c5a071474c4159917a0da49fb4145981e304433140afa07e3e940d38dee814305640ab924f2165001e00380a10ad243ac127814502fa10ac00e907f07b102869a98007815e15fc239822921e22f440c28007046e3a6498b86a101420e040c78f6b02b63cf211bc16f15523af40d4819d1aca487c7574007815e11cc5e88185000e08da13bcaa91ac9001e8788007260a208436b8325064e2eec2e184d521ba13ac1a74237904243c431d85f1260a3de418c855f0ab2310c4b4418582fe0f9c18c8563026502be2bf847321e211dc0c280af083e08dc141838f25fa092c6d0821b09e108de2b1818508ee196450d860508e6001c31a8d43083e15fc05782b9139e060c028861d045243c498181110572273c5e88a1b046e13ac27c8318846f04b405b40af85c243c415a83e7056e02bc833856704ee18ea0c2c185056a35ca0c2c2e1235e11dc32c8a1b0afe11cc8788605030a200c2759087213a08dc1258229065a11e414a8b0a846f4cc47c2418585c2001c8788185211618d42b38bd1046e0e141a7cfab22ad08de114800721e212a45f7927916e60c9423c41858452001c8788605046e0d3c31084a916c22fbc9b5832516e616f40c28478869f08dc11490f1090a17a40b9834f07c21f648508196890b492498b8bf50c8a12140a986a0890b10f471a4237a1e2121411b92490b5a154c35042378c420b8487885e9046e05cc982834f07c1121600390f10c7615343448bef26d60c943ec85ad09091a262a690f10b5a17a40b9834f1ace0f840d493051d7d17a67d58e9a8b5b492498b880d23f111de50d82e10afe11cc11490f10c0a426c8d1836d09d600fc31d84770b5a1a243588173249116b615a83cf081511de981811108ee0ad468e840a88ef1b8c36b84770d5d15fe07b847388e616b42bf8e2b00aa3c0a2bfc4730f82314411483190bd20084170848b0afd17a618c85ad09ae114c2f484491e0e46446c7861d8df610122f4c00709ae114c358822921e247b43028adb223630cc0cb847888e7224426b847308da2b9c2a685f923460dcc1a9822921e210d48388039259a00848e786ff0df21dec3ad85e90c3a21ac4af461d82a6481447845e9920a4814470457fa0ee17e436b9237247d14c657f90dc8a3706dc6e0446f9ed63d941cb8f7088d3154c45f427785c217c45bb9301056e022c1968bb9192a5072114c22908d208a413b841f02fd09de878822908de314413b446f8fb243aa234c5670d4e18ea13bd0f101ee24044ab8955128a063c0b980f11d1508de24286f1041108a600390f1126e255c480861d031e08dc07e846904524acc88d8da4845343c4003890112ae18740c7823701fa11a449b8277045248fc28d446985ca24045b986f124de257481a857e84ef43c44808237238a1bfc3c3877b12ae063c49b855906a63c3c4aa827716e64a144ae91f512b109de9fb893708de09dc6ac83a71d5109de07b846904ed11be757837301ed08de4ab90f11202063c49b80eb01e225142378237071e446c9364237a1e2001c480893708422dcc378926f046e257481a85310aff0b9c01c4527912200e2237d3f7008e01e4959846f014e2e1c455451b9d5a3abc1d58ea688a74fdc91f8472838305cc0e041338f3a446c1d840af8422012c656400788a618fc2f9864120fa43c42b48563015e2f44237846b214604cc3e082750cc213ac1c78329000e49fc44640af815e19042b1856908a615fc83e81730a4e40b47648f552146146a293cec9247e458a057c6410ac643c448286a3015d114e320856308a615a449d911b015e) (ReplayFast.packedGroup 6 0xc8c08084170efa1dfc3a88703216e41dc0b18433144903a63eb838707b64c5415780e906610e1e1c380ab014603a457c44179b562de498389d881d3199414681730a2a05fc0038137072a49e40748665081204da1f0c0071ade0cba1edcb2328d214c21c3c2af26710a3628a89290496465c45485c90b7216ec146830508810ace31c8c6a851b1d0405f887d0b9202541468287009648d20efc387238e077a157c0070c72357214bc00722a104de4b38297026e0acc05b909116ea424456f909102e625cc45485af0326276c3c982ae826f259c14b82b3016e0f6c5ba897316fe165c65b87a50ef604da1edc621198a24a419b8ab9152e258c1ed83e1166e2ce434c8a2487c310dc4b0895f02a6240a1edca3116aa1a645ab439382e63bda159c2b315660b3c56f438d8b7609142e342b38566111c03342f592e62d6c54c8b3d15a6186c07894470e924b0a159c607162e18849918b130b3e16cc7778b15136a04d453782fb05ba30742bb8b60852f0c6415982c3016e0bdc14b80c90b5e0a8c4568ce113b10a5e3269219166e41dc1b4919305c245e414b8d7880e316cc03842b385660bd405b838d15b2193483b935f23260bdc4568a5f134a08148c190e5011e4ad48ff80eb19c50e3617b838d15262a54307817305290e3612b82f707260e340b986e116710efe1c689be87272cdc1c6c0f11c9d0ace31482f50566040c02142b38c52174496a80c905560aca17bc54d1e9a0a4a17acab305870f6c8df42b3947a10cc5b842afa652494214ac62d0f5a43e48e78a7d01e209c4157918a83cf162420241e59caa07940f38f44848f011c91f8e5f1d9908a624f84ac8387049c08f81c2839f139c27488a08387179499241b992e62adc26d8177886628e2094cb57086628c2086d0110a7e3fea06ac6230616220c2e8830926710216094812700320a52041c083010a25dc498810d12f6224406a896d12e6141c2d086ab11ea06e411440d5810a25dc2cb80831262224401c82570c8e1e9432b83930e061c5c06a88f505c2484c27a824b02d2259428d8208821b24c404184d70c12426c47a808512ee224401c810d12da2b2c8958dab0a9a25cc4f1815a821b135c0bb810c810702144bb808311ea166471686472721020e716894f010a25dc323893105c2070c0b482710e021c0c3a886570b2e25b4303803f0106198c58684d50fe225920e1ce2d010a25dc32381cf12da165c0e141cf92620b8407b8e2d007e39e48e4838b1ae60c642528b0d179a10048be8da50af235920adc5510631021604282c3010a05a449885090106027c66c90550632448468e84a502de504c47a82e1049641e40ce40859262091c47a815b01a2064c009800d112225ec4b28b831216253c30c82552652016c21c86f90e02166c3c4875112da14040428e2d0fe1056e12388f50c9e0acc8e786ff0df21c0c3bd875b039e13541f98973260e25b485d8e7901061c741b980f7094a056a0e7c64b056623d44b282f51c16073c4a786570b3625b408e8509096641541ee93de85eb24c42d792d512160ab41c641cf839e25ea123c9310c9e209c170854f115241dc4b2897b129e091c01c91cf0df21d6c0e74247926200344b98423121507c6983897282c30ab4219917d02c2065a0e1c1731d8904de2a98fc8810b2cbc5864083a3920dac20b406d809e01b2040d1651ff101fe27085a92685002e00581371cc2205a005c7f50f5a002c042870f010213d40e1878b0e1e1bb403f808319760bd2040c78b0e1e1b341238cbb0102418c0f84081826e020403f824919fa228a123c013048d070e4488246810b1eb43c5875d0e1e070c042824719760bdc1f04247a62621a2042c75d0e1e02040428247262611ca17bc50f0f1632ec38786ed00fe020c17082f599720efa123c70f03e34c4c42e41c3826e0204042865305ba070c65d82491182326c83b88a283870b743298081010a22ec64d9077113d002e0f882f505ba194c83b87ad001643e436682f7217e04dc30392410f661e1c89d8d73102e100466685350b3e14047c3400b8c0e490416e90f90d9a04dc31481c30016142428782f7265205a429a8cd908020fec2c68bdf1b52325416e85c32751002e303924105a2002c39c82dd0ca61b34042807f20ee091c7298817031e0bde040807f19fa210a123c401048e2a9a005c5150016021403f80831cae45e46d984011f763ee41d792d085a33c8c08241c3826e18a416e8653010a020c17d8193183a023c83b91bf09360b4471b81c31f790b4616e86072482064c60e8013010a01fc1688d9311622a9c082847685eb0bd467c911304be17bc16e86530c0e04dc314808500fe4904210873905ee004c8e49077269e22c415281050be22f44252853508ef100473242f7a2262c3c17b8cc088430bd422041f18f5a1d743668081010a01fc210847703e20b84151887b1a4e219473b87da83e343e4366808100fe20bc0f8816f04e203ac76887da83e320bc3ae90f90dda0204042807f010605a40f8826b0b32178443984b527be0fcc43244778f5a1c3c98944218eba1c3c366847708424c4c040808500fe21ec693886509ea1f6a210c70f262620bc4eb88730a12108223bc70f21f211dc989882f19ba210223bc6070f161c3c040808501060d7c21085fd0a0217c428492e907c2160c2cf867b115e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0c2b28b0d04860aac04a804702c202e40cc93c482c30aac57f893101ee08a4048804302c24c5a199c565066509e62b285630946159422086611c361104330847b04f1146e158927e88f7158c2b28f03161a11ea27cc4e90f8d11ee3128c1b2336103c2e18f4b1f8a45f4142820b0f8e02542748b9684f319842b185651e062c341888625007e181c4d48f4b0b8607dc102867b18f609e2220c5630aca3c0c58686250622090c01f860721c60f3c4d4842b85624f121e7c3cf008e4ec2210c973031e284a1c2c5c317390bf612c87ad21f20bce8e78e3c8127024c49b4243849617241c2943d08420bcc1219129012a45bc9058d7284870e148cb824305fa1102121c24b0b920e14a1e8565084230ec1708607015610ac01f82430cc601d423d84a3025a0c621c2c3852879124624b849116790e162b186b485e70b843cc41df8c0e0e14355860711520c0c326824b232e50f42e485630b720bcc58582fb0cea077c89444f584b21eb487c800512ce2a5439b9207286205a40758ed1167113c6507816912ae298c8e786f90e0641943db8e0f0e6a2bbc776897289c303c432d44b3854601421a6c00509650d16324879e861b249457792fb15a10b06154922a82b305d40ac42378b2e191c3cf422da48a4b5a0e9c563015d05de2b1876b015e3bbc154416ba66a0aaa0aac2ab02ed02be16880af00ce4b6a057c06700f5029696c8a3880f70b440b5807b02aa014404089f1126e2c3424d80af014a0ab480640a5861a0a4c4b989b9143e14fc29c853b02de02920b5c05105a202041ca92db161a126c156900d052615644b9415da2be02fc57f85c7045a19f20a0c18f014b186c12a93290dfe1be43c38705014901ee0a090b90be201ea0a0c5cd00ce217a03dc64d0c0e14dc85c85fd109d014602882d10d39014627882d10c9a1894303805102ba01ec295860322323244227831122d6440c27a82c080f70c441688067161a014403d81d302820574040862509ea061c5a4816b01ee08dc18c42c185c6438a0b5c1db01560c4431280810c9a181c2e188a1244219ec276816b1c86175c1a6834483a700a401391b5241e440ca008f4a80f7019c725807b00ce011c0a0808103b602ac883814103b602ac03d8067008e020429a91190bad01ee03393f680a3019c312864d0c0e18042ff8051109e01ec29a80a3133d0146033862502ba138429786070c02074c028911902820b4458684f50c9a0c4408382c103b602ac04085d689c30b440338b0d09ea18042ff864d0c0e1894188810709f20b06044808d236a322c7a582c12801076e18880bf172e27cc9f8414182ba153427a862500ce2d241688b0d062202043268607015a029c18992650f8e13a40a089a9054a17fc03d851b0a5e04b40ed84e08a3717fc27cc99f0a6901ee348807b0a6905763128155053a05740ddc31322221f1a0aec0670376457c188815d1d1217320aec06709ea17142cf815505a22c3404084f9192216ac0ae82931ef113e603384f902aa0b441588b9f2402206446744f9a2be3b6c0ddc155002e009c05191b500ea06ec29944f58c4a0204436888306160c249328aff002642720aac15521b113c61688067093506ee2ff9103037513862cf812d02b9130e37a885f0a6d0b4602a80810c9a0dcc83b869505a20b8a25ec62112e6189415592fd00a600dc33983f78372043202ac37300a90596572867c80ab059485182c300aa0cce2b184a280ab181c0b2906f088a438429b85f100aa074a0b2c08102ca16e49f790bc82cb172432681650d020c8c83b41658102059434a41d38c9a2b0a040c50918f602040e9819307ee14d4916915b0666364a1fbc3730101074e0408373010231ec2848535245a0ccc1fb84d703a61a1c12891828103142404084e10a69020627885b3264631ec26184bd01021bc402b922d0a12169c66c82ab161a36f49e244f1832601c48c18f33003600b407d808089c3237c040c4bd0b6631ec28480810326138429a915b13fe364a270c5b3264612f4a1d8081032601c42b28b0d0a1236f463d84c30de219343038da723060fec61993c4897b16cc991849b0aca3d32040c4c30b664c8c1558c7b0de200dca1d87ed097a25cc0298565161a020225ec5b3264631ec28484bd161a4d5c2b285b0897b31ec26186f128761fb42d98629055600dc7fc900f0a86024225dc9bd138626c469789be860702e405e83030b7647aa1fbcc7b07ee456c6c982e2896b09643d680050ee64a6c324896684b312d412c860f0c22001431891e7011e16bc5b444b5a4ae0962259c9e70b9e176c8c6400b80162fb2256c00b0d6d12a6005912e890b002c341447980161a1223bc00b245111ce005868c888f336458d44399fe646a47fe40b5816a483a211c083000a023c80641bba80206ea1e2c3c515d1105e05589e91bf10f6e16f940f0656148a0bbc17712e50e1e3038bb0823b27444b98387023a2b521c3c607070a2b5208ecb5b05e60b9418082fb14722a3c08e8c4d0e0e512a179c2a310590abe0788eab04dd0a365b786e916a505662cd87b8825348fc0ac40e992520a343328137072a188428a817f02e6157c07480ad014e02ec1828b1d21ba2f841f083950b863dbc7ba882107463652074c665026e157c14681730c9a1f5c5b9838707b602f42dc9053262a0bcc157812901d2) (q (ReplayFast.packedGroup 6 0x43a4275403b8076000c0568b1f09d902b60768607264900ee001806928364364076940f0076090c05680bb09d205849ba80430216048c073852d0809039e001941b21b21934121860721722ecc25e86030e9e0b0c07341238006080c2e6410ba83614dc200941681db000c07685330be219842fe8bdd22be17341268205021613a4143410ba2be40cc0ae40ed80063c52073c177024500ee00185ff0a663c540738155000617d42e2803b283617fc1c6920f0396090c085819115f64dbc1b380ec8323010c0bb80828217000ca0d838d241e457c121810b266a08d20aac00301ce457c30380ad264a13b2073c4eb0bf61d82034c0690122004c27540d383ea0c72034c069000614cc069828301cd048e155849b161a1c2c4b940e785be000c0e58533098e2c62069c24301a6000c03481cb0a66024480c92bd0506039c9c285ca81cf02b455881ee81a7034c00180692172194c303825f0246039c1b38343148a218c144849b0845039e12f88590006072c29986530c0e38c40aa82d901ce218c5f180830526023c77c900c82ab000c26385328247097c001806909fa14ca069cb2f00d3000c2ff80d3222e131c8e485ff01a6445c0e4850b0be217f404886530006090c3038107024601a413293828247090c0218013032101a612182df1f6e000ca0d812312e60e3c16f806916b20a9470582ab02aa4ecc55d412380320c1a069c0250122090c0699019024602ac3038d0b017a17c42ff85fd05be194c001941b020e06ec15882c918a64d3c00c909f20fe131c46941bb8be2000c31d82cf2746119429b817b015641fc2f880030c76142c9d18a5108ca054601a831882470b7c2ff8fb70be217f4001941b048639dc268812318b2301c9d182c881a7024400188ca81230b7c00180d302a217fc2f88fb722be024433f830f1759024616f809082a3034c12183db0086000c0a8830f0376457c27641bb800642e412183db0086034c299815122be2ecc187838d03c217341b28741107a022442984c30376079c0988e6683cf0d1c27d88070d5106ee79784fb1e55054600190b90a66090c0a886810cfe16e45d984bc82a30b7c7498003039614cc84e811d050629d208ec13d0f79034e303883e8007047406980030a5e05440fa81fd03ce17220a8c0d3007e000c29586070b1e2f7c2e1866307fe083208ec0030a5e198406ec2070815034e06e803f000614bc295860701a604740a88625062209dc0dd84d51c0a306c5de85d6837709643d690f902d22bb4312860302c215d4163840482c318940dd415181a6158c12180030a5e15940a8945302c20ac407b822882c347e40208bf482a3034c5c88563000605a406e82590f5a43e408e87ab20ca1d742b2854d02a20bf425a826b04e20a542f091f909ba39cc2b884ae82a305e443c874f02a1047606e80d3007e15942b1824305be004c1ed808f023a0e1c24d411d89d63eac158900a81a7037401f80030a5e05e42b285630486047416f801307b6097c1c38a6901a62c3424d816109d6382c3488e011f62068c7ec8245107a101208ec2430ac6299c2b1897301ba090c001852f0a5605e40bd81690aca15340f08257239e1be43ad8abb15e204742a58ad4823b181c57a811d0f7621ac56f84d51c0a514ca138afb051a189465841c7890638ac58640dd8476037412184f1000503761218565000605ec0bc823b038e158c0b4854d0c1e18b43d6828f0a5e4a7415784d709460372157d0f9239e30a44fa428f8906124c7158924838f090c2b1800325fa071a11dc243098a08ec129801305be000c97e856304860aac01b803f02d215940218973156e0e1c2199099055e28b211dc2df0ac6090c7db823b046b010c4984161849a4f3a069c013020a00941f480919d0a13b2001c09105be46bc11a803f0aca158c121860700060cec29a88670bfe17c406983db0666345483b82ab02c2010c586838522ea25ca069c2430ac6034c048823500860b7c001833b10ce071e1558421006d034e121809105be000c29a85f10676219c2b180130a9a0644172893112664c9c3e5400386e603dc1b985630486159415892450005024e12691d8812315941e785630126034c58684a304f24a3414781c70486170c286802d219a0ac44998229012250948fc41c78422082c33081c70b92473420343cf81260f3c59593b0879f158c04980d30aca2c342518e51048614a414783851b7a10aa147c5650ac60a3c20383f3281239c42e181f725250a3e33083fb27e60842069c5650ac6485a049c5650ac6024c29a85fd09de034c0a8c4a31d0d034e049833b0aca09e4023856301a6198426a8867093604b44468b0d09d6455a069c33b0aca011c01f856302a2128c58680d282a3181c60540d390de3d2a049c56508820f3c023808704f200fc2b1854d0486267c294837308020ff406982050b92128c88d8b0d0b3e199c7e3864301264d9c303828f02a2161a049cb0d0a3624dc049888d08ea06a425b40d38802034a220c03f0c0e027c2008e7d0cc50f3e2b182790486010c60b83170aca011c1e7930505564d121e7d2990ac6090c2b284a31e062b247a5427984f20f3c0438160879f158c1998f030aca09e4586824305560f3c12691830416236470a43cf8aca158c121827905560ccc7818b0d0b2a4f141e7866118c2102a0b0c5630666) (ReplayFast.packedGroup 6 0xf0403592d5036e10cc15580670326447c54181730c9622740a981170fc22b4a059c621161a18942b680b30aca011405740b38c8e18844b9911f02e6154c5da4035856600d2042ce5503ca390472c40678486020202ac08504860214028808500aa04ec05b80ed02963c9c149808f152e019c31591f10f5a43e490c80b3097503b682a84d71da20dcc55040b78276021464880b72362005205bc14b010a02dc3038055029a03b429580ae829b12cc042414b8276021405b860700aa0b7417d8b61183a15dc33e413b81020212091c6490ee5042e309860f22022874077c495185103b6648864d1a86052c8fb40dd8176097205bc0850102015418185f5010a02dc16e8c1d20c202bc0ec802d03863a1411240b78c160a4c047862b0f5a1d7487c808505a218942f88055152e4b9459792190976057c2cc8b3b10d62a0204ec67f085a19f2042c0850b5e02da042c0c9016e021402a8665013a0e5409b82f70b660c0c454810107ba16944aa40b780aa199404e8395026e192405b825905461eb43b992191686013c06e40b780aa0c0c14980850cca02741ca81370c5203248e180ed1a124d7c1568199016e0f7443885a50866255a076c0c90c5205f438f862b0f5a43e49c940dd813a193483b919306d2075a05bc293011e18ac3d690f901dd02165d782fb05ba01540c98c1d016e0214093802d1b26076205bc055175e064c0478c1d05260b74332809d072a04dc324864d027a489483b80ec813b145c06e80c906de470c05b862f0f5a43e43d78561013a01540648a3d068a261c0c9887101dd027606e80c9016e02741f2929d1cea03ac326824f2432270492384d719c630cc5288e5f048e4b7421c40dd87ca18a406e801d016e1f7403b840c81bb02dc1f289f30c52425406e93f70946211206ec0b707ca27cc84a862909461e7204ec3e50b9901b6326925f25690156314805500da13a404e8861039e03742d9867315fe17342b584d3088a18243268ac11a3e1caa06ec06d013a21840e785c8813b01b427484e70026015426a82330526023c04e810b01ba4c24076c0c9238603b466940dd8246197c03684d500aa004c27384e90466042c45c81cf1c0a19cc0c086ad17d60a4c047809d0c52193407b849f019a202475b8ebd1d9e3b7c1188ed9043e104423981e301b9048e03684d500aa004c27384e90466042c149808f013a18a499280f7093e0334611410b85c247441b680e715fe16ec89491470125039e073867c81df473c44289fa81cf4664585406d80da3b0403685f31a7101b6009806d09aa426c9ce85eb0bca109c265867f16162364894406d89aa039c036859f0d0219ec8cc85f3084e2c8a073c013244a032402a87a705260174265808f01ce03b6149898721f62d0a036d2250026032402a8117011e470c149862b0f5a1c3c0768987253a30a473a8255168603ac036893b01de16640f482bf153d03be4f089cb13da277a076c293011e1e9c93940e7888a39aa059c59919ba28aa04ec64726ee47e48bd405580aa18a424f8055016605a430386290c9a135484d90e3038a49049698293184a033404e40dd85260272066c293155209fc8fc40b380aa181c314913b09aa426c0e280f701660dac25280cd19b23ba435091f91552183c2cc8a0a819b181c26a909b00a2015426a864d0c0e438c31481c501ee4904059836b094a03342f98601089a0374073830506420494114812f1e4103761938323053e19fc27281ce819b02cc02a862906d6129407b81c50c9a181c8718427174e0334193822904363fe2066c0b30a52033406e862501cf18a475140dd884e19d48cc8b22819b015431480b306d61294303864d01ee071430180cd059a322c1fe8388819b015431480b306d6129426a942306ee181c9208e0515f6109c5d382ad065e41ec16b40b38c0e135402a8629038a14d42fe85f10a1a109c24f80b30cfe03342598802819b03342599214819b14d42f8850d01ee18a49ed9253029a4c5c11440b38c9a0c04190881d22722c8c46280c108150156269835f00a902b632886070166438a01ec2cf0079028e322923a807b028c334803c814700f401fc49d000d00f617c85630456158c05686230c76120c01e829d05f220e40e986070146324488c810f054a0b948a493d10b8a36dc329859f0a1230841be803f0c060d4c21a830d12662494713845481470be401e93f103a6028a056c563015a0d7485c40ad8ac60dac1b982c08147158c84088ca807b00f405180030be20b3c9d040a3859e000c121850521c2127203ec61b167d00fe32793d506f100f6001803f07860dcc29b84d701b900ae03480032836005c013802b014602c405a82f110a601d403e80ad003e02340438027002e022c0448879038e296c01e407d800614dc0b4807d076202b643c849a80fb007c42d8937112a1234077403d9f6640fc7348fbf1e5a412c774803d043a053c066807c808b000ca0d87a1048601a415580430006181c0738317182e33c4022862711b602b2073c243055600dc07380430076000c4b980ed03724044086853d203e404c1b08d4e81db090c02189730c0e063c16182012649039e12180690556010c01d8003283614cc4b981970bfa17c42858037015a19fc2c591ad027638ec1fb40ad806e25cc18b8c17008a3f946a7853d1fcd00ee01d80ed0c0e))) (q (ReplayFast.packedGroup 6 0x9540c7827b05ce149a09cc41f000e12644a98e35128e4e9c9b1816f1309040e2b291c9165e0dac71c850905fe43ba030c62900c21744081406180220324506401184e603245678887008643f4492848d0e6a4a0c3d687ab01d61d742ea8ad900222984502823315d1017e288802d0036428415e82e28047018402f86070cbe008c025817f18fe055c9804023804604e430286091c59008e30480f70046197c0bb82110272181c30281808273182409a859f028a13640a4813926862fd209cc1390c0a06c20a4c14900be197470d4149829230f461186070c123ed40a48c3d1846051426c8609026a167c9a191c08293017c1e8814882ef0ad402f41458c0a182424f8d371a8234d209cc0230272173402f86050c120f440e28cfe827304e48b08cf4827333ec18c8139072e33ca09cc05f0cba181c304804d06f60d04023840681ff0eac18c405f8046017c3028609038a127c5df8cbd0346339a030c0230b91017e09c80ff072a018426c80230cbe17342e4854d0472167c8be8209028a2e846498c7d191a31e402f8411042a12120a2c6070c0a182456581350289052601185cc828b4d0c0314139804617243038d4f18ba0ae409c40618046052403081450c0a2f946738cff18960ab414581a3197905260a286050c12127c5df40ff828a008c2e486050c1245840be83190c0a18242508bd480c3051401185c90b9a15343038061260608e40a480ff0c0a18245998023229a03c45cc8c0d0346302207fc6070c1203fc6148b2c81ff03fc2cf8609026a05dc3378c29166905de2f285ed05ca0a9406441498046172430380610572353c11c8149178633a40d18cbe829311f40118cdf176e068c65a4061828a008c2e4859f0c0e197c302860900c204e48be8c5d04120524565813500c6421423e8cdf03522eda0a4cc9908fa3232030c0230b9a1814303856b00c205142e4865f027245f462e820902920f2c0bb8c93193231f463c8c8d1912104c7d39171180105de30381c08293008c9da41458c0a18240e2413982720b140e68ba08273008c5d58c7d033e32a2011c177029204e430386050c12008c0bf814517422b2c4d9817d89422efa0bbc13902ee1bec32e817d28b505de09c83190c0a18240bb8d210772126c692417782720c643028609074606420a4c60703c205fc0f0814902ee04e46cb4191874e128469a417d947e100a0bbc139063205f469d8bfd008e34a45e38a3f02ed05f609c83190c0e1814223829315962f64649804726fd05260be81e1029204e430386050c122c345ca8c9703da47c4565417d82723c620a4c1390c0e181458d4139827219748cd41458cba031415a8149081504e630480f70272153411e86070c0a05f40c481450e3e49240b98190828b18140418189047a1974303865f0c120514156819102e6264c614894882fb18243028083026a03dc30385e50cbe127c0e28cff18461c7c9248bf505620c946ee88c3007104e609c81b9032605f4681899d052505f609c81b90c0a0e542f2865f05620ab4192800504b21eb43d990f90dba05f40ca8ee7065905f630282ad0c0e0a2c0878cc300324c0c8568c9d033e2f1a09cc609037218141ca865d0cbe29c40be82ad064a001412c87b30dba03dc10b8195027204bc63741958c0a0ab4139823d0bca17b462782a5032a06240da417d9a0600140be41b98c0a181c304802302fe2b2c07b8e2d1809064e12781928363001415641938c0a181c1588d03010615744954191810606c412c417d8cba181c32f86050c1203dc0be4181959630120bec71f028905de1d78d1a82cb128c85741558df613bc5e041538a1214cc0b48b0d1109053612a814d15b901ee16e82d105f6019c0b2807a829f090c2628044829b1bfc3bd81f0828304d40a08b4482970cdc24e4141807a252209dc141129a04d44bf813b16d505064a6892f000e120c8fc8b050282515c380875108ae10dc4ac4141946e04ee0b99362805701ac3148051000600ec015915f0f8e0c4c5d6413580aa046690c8924819f18a4135929d0e06426497740b38caa0d32052c8ef0b3225aa040c9b3185101c6250940280d7015402140678c4a182c033806b00aa010c06480810c5e1eb487c875d00e2289c59691c5014a175459b4081a43201aa038c06b0c4a01540218081016601c2047c5f10bea023a052c5f10be64b2c3398d38811f334433a8cda80d7023c03580a5016f16cc0408f3b00e1029631089730c4a28b40c7860b008a2d3c4e380af0a0e33742a685650dfe2c04719406b811e18844b980670c4a182c0358071008a02bc2a68565014a02dc54789d116d627dc08c8cd7026a08fc2d19168816f09549608437016e266c5558ba319b902de21b818f016e26e44f583810a0e1f943c18548816f095437540a59472029450040718102000c03840a594aa0114283898d00fa1be49eb406b811e189431080b3014a263451c816f00d502ce31286210c660112052c62100ce004c8a984e116b5023e3108625011e292c5b191531689023e047862112e6029456985d90aa605cc28185f1016610dc4068141169e167c96540b38c4225cc2a985f1101a46ac5b540a582a61954067408f8c42189451c817300d728b4377936280cf1884586862500ce015404780c91326159403884c50101019e3108625014a25cc2f885f30166) (q (ReplayFast.packedGroup 6 0x1020dbc1e517de0a0414286391e9a0e543108b49007a19346b788212682117c0db831e83cb0e5431c93350c422d2431c803d0c9a17341938821027211949a041e3a62a16e486d413180c20b8c09841d9890e0c620ebc0131122019c55c41d38c8e1eb43d5875d0ee6419482c85710add07367f88feb09563c6a0c2ca85030a23320e5c46f03963d8c1cc8f6883970e7c1d58f60839335f42558de0838f04b41ea8318838b11e439641c38036006400e80ad04d2113c09b40d5802603520ddc259009501b631492168047008c03641b980464c920dbc023267d06d601183ea8363008c68a40df8046037a09fc023027d06a60118aea8347008c40441078046041a0cfc0231351065601192e88327008c62441918046396a0c7c0231c49060601186c682fb008c35c41778046211a0bac0230ff105c60118c2a82cf008c5fb4163804630ca0afc0232209055e0118c44829f008c5de414b804629120a2c023211904e60118662826f008c3014131804650ba08dc02320d9042e8c982b506d2135c20187ed009e0f52067c173138102b600d801d0a25027e92c831881371354020404b828a18a4025804502960c642478293026a41ac31591e50f5a43e40b1809b1456275c4c1409b8f661e1c3d690f9052604d40c79133250633745e7924a809705140a581350c52142402582430006053c85c82ab062e04dc8908fe50b0a3ff2025c1450136033c04f814b02d20c64247854d021618ac3d690f90096486408d404b815a051404d80cf013e44647eb8629029642ec0208319091e1534085862b0f5641943d6875d1ce61dbc2cf8397075e4a4c69f922d245e0f740258d530262349a056c1450136033c0a590bb00820c64247854d021618ac3d590650f5a1d743a590f9015a44342cf8d3f07ba41640af411b826a055a067c3190296123c04d81350a9a042c31587b50ee21eac83287ad0eba1d2c87c87af06a604e4020910d068a046c0b780cf02af4ca451740cf828a052c18c848f0a12026c2a6810b0c561ed43b8835302721eb43a58041221a1ebc1a2875d0f56419408d816f1ad61784067411b826a260c41889c902364a0a09cc14501361424890852f250a18a40a5831907e64b2c72193510b86011c0ce40ad826a01048868e7302ae05bc4e4409b8046051461085090c9e052c18c848f2242059c2cf80ad0b9a026c09c869a815b04d48358cd902d230841a980ad0c5e01043d687ab0e9641940ab41678a12072c2388cd882af04d48868e732371052e0a2816702ae052c284905522323f5c297862909ae147c18c82ad0946498a0b3c1450296059c26b8015228a50420b3c043028a052c1688db72331055e011814506ce052c8d991b519221a7c0ab85fd0bee17c462f801482af43840a2414b828a18a402280030d3d05160648145002228320a4c7ab20ca010c33886d905ca15ec64341458632052c064849700aa05243d690f92492459c0a24153824601020a6c0232481052e06489050192052c020938d029a09543098055019205243d587050d161ed43b890650f5a1d743d7834512de046e26e94291ce60bac27f84ad023604bc69384b10ae2110c1f1414d80aa03240a487ad21f246dc8eb9283008203244fd8b5109ba0b742f082530a49052e0648055271a05243d690f90296475c941801313f5052e22284d301d6387423641499a262fe20a2d1c5144d04de18c8559063215844b940fd98d60c62074c357063102060118d0a80830104494407b85a209e48d94041808203a404180552642259a020c07b01d2020c002805512ce4d0c2cf8ccd01d2020c02a8967010201044b1408180f6003404080e9010601544b380fd13aa37744cb40fd80f603a404182590f5a1c3c02a8967000a3a0c54984b504ae481c9db812f03d20afa040c07b001a03a4041805512ce18340028509020603f414a816f010226fa07ec31906e6135c0748083092e01ec12c87ab0eaa1eb487c805512ce310427a8ac50e1a2a1a074c0e9000e052c03d40e980f60424153803d160a2a6c275896112be3eac68081711c3e23b203dc07b01d203f40a28a4316ea2cf412a814d13b6052409b86450a3a1e0c6668aa312e50536078859b02ea09bc3818149273e04da0a4c49106ae26020a2c0fd00f6032490c8b3681fb01ec07e80c9147a420c02a8967253a479c0a481690f5a0e2c3878891036e05120a4c9d500aa259c30689c5253a479c8f987ad03d21c3c448814585762a4a07ec07b01d2290c5ba80fd05c22dd40a2850f16fd05160b390c9046d03f607489db029a290a03dc0e9028a290c12a824313b601ec168889106e6259c54c861905ce45dc5bf809f156e05a43d4812f01f901ee074824313b6290c59e807b12ce2e0c0818619063212440788a4304aa47142ad898102de1bfc380859906a61b743c3875116fe115c6108973156e17742a681b3073a152203dc243016e0b0c5bf807b12e6141c17a414580aa259c30686450486040c18c81450526052412a929d1cde054a0a4c293130a290424b8de4828b0154121810312ce03a4284814511220dcc62092cf1cde27e20a2c319091e344c3d6874b028a15340a48255253a054e0b783be8293479451241458632123c610815306a6116c512413998420fec9cc40e992a604e44b380e9007a257a09cc0070272127426f890312c2) (ReplayFast.packedGroup 6 0x1b60bf80f7077901ae0bf80730042355c0d38e8a80c30ad46a2840480b3431409b40558c9a057c929404580aa172400a862109aa466c0228267014e001c02c803d046601840c784cb0cf20f82030c4450939011602282e30371015626a919b002a188460d822f00aa170c073822080ab005426a86210c9a015431e405989aa00543269353226a01560b182a8808b005402c801509aa19348d18621008a08cc60d803d233601542dd806b00c202fc2c58095080e102c1058daf2606051419e406189aa19348d18d0f00c101ae26a919b0c42306c3a085c31a1e4e82034c14503e50186154849d20f901662b4943d2669015600a8ccd0b920914110404b806a04b2022c233002a18840ca8445030e2bdc00d844b007a13540dc81f703fe4d4c1bd840a808722cc6098ec08077019c33f403385be01a48e8801326060ae405081050066025c02c4005800a24c2015c0051595005600280828023189418587c70612097c32682df24e202440409319065606a4093400f80f6011401d800302f205ec14180150c4a1f1c57d90a5059100362228040800b00ac0028509165e00140078003000a003c12183190ac200ac002869f091e18a40384005805618a400281e702690016064800d000a2d7c51985571cea012c0304005801e001400880c91c22150436c401180960036002800d00561d5c007400d800a00ac12c87ad0e9643e400680c9002229fc92491d6802303243df9431151100160648011000a01540358043168e1224614406b84b21eb43a580c9124a01b43df8a8880ab004400280c9255a003c0f0802b0ada01543e4806b15c62204567810b0632483403f86d90d2e167411384ac80ab0324574804380560044007879505ca0b7c12f82590f56419406492ad01ea2b3c1e2826d023500460648011001e28cc526814901923984523400f801e05fc021805502de032431480f7249209c47478703055a1edc12c406181e22cb202ac1190087003c02180c911dd010e007817f021606ec3d690f90c5215ac58d80c9005605bc9eb8f5904e2010c44882b0808703ac671810b0632410454e8f6f07022a22007c04302de00ac05b816d04b21eb487c826b0bc2015413891cf0f5641943ae81dd0206410418c85090c520184179849b1ad6003c020917d10460fcc26a89ff27be3cdc2e1840701820672030c0eb0f5a1d74015850920aa07b40528a910baa010202ac02b008605bc03082590f5a43e413880eb00aa142431480b306e63be445e40b382de096411687ac80c300ac05b816c80ab00ac02a85ef02d9010e0308055005614240b68259001a1eb487c875d0086415426b837327be42ec56281e907ba12bc020404380c20154015816d001a25f412c87af02060c64021856d01921e7c347802b01de20c44e489950862048c174847680c3010c01585090ada2cbc18c80b70f221eb43d5875d20ca1d540308373217607ba030c62913ba47944d04043805615347a681f0805700ac098804300c2090c05982590f5a43e40158061002a03b4075933c8167012c015c02b0166010c030824302d902ce021806104b21eb487c802b02ca05bc05982710486040c18c848f0199059603080430486046690c88e8808700ac03081d303ea18a4021800302ca0462036c20304b1010e021825902060c64036820104071eb487c94311249080614980ef132a1664540406d808609643d690f9002a03ac138816900d907d6030802b03ea01a402182590f5a1d2c08180130632010424a80f10fe107d603086bd1249074e015804304b21eb425a877300264a220b2c10b02c9012e085804a82630184052c10b088a3874743406180c200ac14980c900d6029494d406180c200ac035c0c912dd0186064896b00c201ac0208651052604c417084d5027104c68f387ad0e1e43e494d892701921b642b9827d14c101ae14991e70f5641940648e730b3e33340e98ace80c30a4c8f387ab20ca1ebc306802b0192203c16f806104be004c0208e730f0a15c48f940618526479c3d590650086004c8138040805700ac09a813100d609643d6875d00aa0324314831100c2221c5308acf10d60104085843f03ea07f65c684f9017d07d61268780826304d4168813500aa135c09841f1800a05b20f6c4d706e600541e6906f1ad601020b6c1030095034683780408193034408c862901a20ac406484d70fba386c1c78319094649fa068c0c901a2145428b40c98216032412c87ad01a207b408c816d04961724020859f05aa04d412c87ab20ca39cc5fa41ed8216032412c87ad0f66001406881ed090247e416a41ed821604d4064800520e6145490841e78b66042c3f9412384b21eac83280050f8a43fc75c859f03cd034645683c90246032412c87ad21f203440b991cf25ae2664448924a81a305cc0918249019209643d690f90c52473c068400f801e0dc4020413f8bf204fa0a9c4c90081017602e80408247032412c87ad21f24a9445689910a2a0184009815303e2010406482590f5a048c085939b0632032412c859711ee23ac3d5875520ca1eb43ae8ac709c607b411390fe82a7004c06482590f5a166c0a941f1819209643d6800500261f3402080c904b21eb43a5922715521fc47b389c883df26bc02081e921fe4d0c1138497134607b621e847f21ee0dfc2be41e9808213744e941e79092)))) (q (q (ReplayFast.packedGroup 6 0x102021c121008100d61f7804080671304020402b89ce0102013c4d30081008e30b87088027006c5bd40118182105a007cacd009100167a88e8f1de23d5c20e80cb08fa12a2001c0050046004c008892d001e00542b486211692005401e80050046009c01585b30cf200940078569000600440198639006a00ee18c817f27ee269c20440358c720c646359179080900ce00a8621000a00448a8402b802a00f40018011134e0054310800f0ad22d2400a86210cf6003c2b48003007a05fc0028b73227e18e418c800f213a00ca013c02717de0052013c02700220014007802b0c4218e48a84033839631846c7402b80220014155402780b21484053800f000600542b4927900fe41f2008c00503ae008a002c003001e01440088005160a15aa002c00f000a193409c80110006014417180d50ad5004600f800e800b003c00f86610006189400292650cf60c4c0dc84ed213a02c40ed40058006189400286610022003c028856b0c7226b40c3817f16920c642e1849d160a119401a9179010a2392008c625169200140018051001e009c18c856b002245e403c8077247e029c00d8019015a06fc0718125030900460bf8010804f00140018051001e153498484d7063224ac09d86f7124900460108d8e800b000c1888625001e16cc8c785d10b5e3324760810105c6050c212811b017e0fec8c180c5002a15a418c8ad70095000e008802b0c9a000c09c80271d82463c2d99183081e07dc2128c188007004401585af0ba2009c7608cc90286463c2d9800f0006193433088af0466460c14c9077213a13b48d683ed01ba16442ff81f9080a318c0198569000900ce326831902fa2db2015c0110c66008a013c625011e008a008c0590022008c021808105be003c001864d002641dc013867d0cf60c3c00a80450ad21724019830f0c9a2d24276905300560b640fc84051a1a059c056819080570b7c165802b041e025c1a84027801e004401182df0026010c04085c3006639c40498401012e0ffc04883511692007e2b4801480230044013801e805719842008bc9041d009e151800f0006153401c82571c4224aa00fc2a3125d003e2e6800f002f00f400a400f9e9a003c020803b0046005c00a92c91256007c0b98a65239e1bfc3bd88f3260e25c200fc1730b2e19247758038802f00ec011862522be005c007801f062219340cf874102c2094c7a682a3125e24b41c9892a802f003c00f803b00461894188864d033e467443a8016803f3d3400f803b00460a8c00a82ef063224bc496892b0ab2388c01c401f802a003c01d80230c4a4b2431d863d05de20e49f8831909da06da007c03b00460c44312864d183600ac22288611e9a007c053800f0b9a3a24450824d018622640838083056218ec177831916924d0423380210e62157c2ac8968801f2184011803d00a2077c007401f8c4a306c18881fc802f005c01380fb003e2004039402b8076008c3128f4d062219342e68067005613a40ae80c300aa041c6d784b9080d015601d80230c4a3d342e6805500a2019c60d802b09d20c4474485c500c2120c0ae80c3039e19e432681a3054a094c03d934106a6269c028826b0e021d440438141216a2552043c26b0dfe1dec634813a80f72ecc2aa402b8076008c3128c1b0b9a019c02a805106221f1c1898e8900560a1403d402b82fe18f4015914e80f700ec011805102fe0c7a02ac5cd0076008c02a8067810e02347214055849a189460d8b8d09f21d0201dc0550102010c2e285cd0b721d04187806709a613a401d406780aa148ca1e807b00ce0aa431e801480f733bc02a406d82660c62030c5b900c1015602a80598c42005202ad37d22be173403d940110723a2403680590c02015403d80af02d6020a03dc5cd1e9a0bec60e8b61049e519408e40598c9a06c49be8f4d00f60f4c83085cd04a2031491080af0c9a4d040a581050a2604dc4258058812302447428afe812319ec33f830f15fd01ee014937d00da0664057807b16c230fc33f830f0b9a3a24154808382fe234a03dcf050cfa01ec018801b05a605c453a407b8b9a4df47a68031020a198416e9221080d01b67a686250616220c9328309036a19842e6806d10da0c44312830b013a3d344418309017e030c0188105080d01b6312830b1e9a0c4412f920f07a60a9462c8d1680c30f642d5831880b3193409c8059213e12fc0224059861e02e4704813d1c6d0116093871901ca0162021d18f01220b7c8e8402380c200543108023008a193401e807b0086070c6638569063249e403a804b0c9a01b2030c0150c42018431e407f863200f431c927b00e231aa03dc015008a008c66380430c42018431e907d24f60054310863d00f62dcc83e8045007a1934462817f00fe118422e92b9029e223a03fc2b92606064c0a2826880f7008c19c80148087008c02280150c42010a030c2a900470054310800700c2331418c802303ca18f2011c0150c42018466292790fd2011403d807f060a22842768ec10046001c31c803d17e64614201807182fe0c6468e807080ff001c31c8a1921b901ee00386390c42331493c8319007a02ac98a927b069e05fc038c021081101b60ba837a80c300540308569007d018600a80070c4218f47a6804503c6008c03092b916e600f432685cd287a093c0b1849d00da100404c801d14b1) (q (ReplayFast.packedGroup 6 0x42600083168207000418a40ef800224aa076c001125d038e0008ae2816b18e400a40a38c7e0052048c00115dd023e00a807b0146188c66280f680ff057c05a407b8006020c0008015016e01fc03d803d000e10dc71490d30906115c3a5876d142101fe00a8d9d00f7005403d8ee305b601fc0478ed7013234746b1408fa23601fe00a807b1dc60b6c769809100e6358c76b80470c3901ee03f80e31d76023c769807b1042358a047c54d00fe0cfc528407f8a9a3b5c077808f00fe3b7c6a28ed281c7038c769807b2566358a071cba92665034e00082a8816f000449340a380020aa401ec0150002028c7a9803d02e624aa051c0150002028c001803d23f615a4468817f0bea02dc16f8af301a61732067c0150002098c0168623241e0a849e193ba816f00040048fae8147028c80280cf016e3fda067c0cf2566372a067c0a3200a024488d8fec816f02640398dcb27ee3fb2051c49d0002028c7fb892700c224b2051c0150df62f8493c901b200d020e000893280d72f6c08f406393de005202dc4d72236333a01fd3f7247e0342009c2970029001e4928001802a001c009848301c618e4000803f04aa00f402d932d04d6028c37f90f90ef634b45968f0f12ad00fe01f805b802a000401e8083020500fe00a80e3054e004c98b8001000e120c99588fe8003005407182a7002602dc01e824b0002033c01f827126524c5a01fc015007e0004051800701c618e42da403f802a02dc125803d0002033c08480a30c8a004c07182a7165a288c4de851900b5000600a80b7049600f4071806b054e26ac15b8325007e001c1e382b5002603dc03180f1038200047488e971d163a5408482230a7e0cd42174063802a02dc125803d0006004c07182a700c6191407693172782016c55440ed802a02dc125803d01c60a9c9b193a710e1028e001801312a101ae03580b7002a038c153930480c7004c5fa806326c501ae00a801301c603dc0038639016e04c4001803d049601ac9e08bf5014603b2098c01501c6004c07b80070c7200f412580f100d502de00a80b701c5042600a80e302fe004c07b80070c72327c74e924902b22aa2081c01501c60a9c003848310e247540674083802a038c0418006819f004c06740e3802a004c003849d066e004c07186a10cee4c5a071c01501c6040c21b8003000e120c22b87490ea641943aa8703065a0b740848329006e515c2e98907121a15bc26f85432211040e00a80130006254407180f7000e127426f8ecb02320cdc009894b11fe066421940e381c603b6009894481c703c400a803f002603dc01e8569287a05fc0e08e8e807f00fc00a40df81d20fd206ece3f1115033606e80cd015a03b2066c0cd1be1035617681270b0103366f584ab1afd00fe009803e810718e4a1e4013802a001c24c80832236004c9fb8639019a035419383c281ab005400980b79ade001a009c015000e020c23284992236004c02380b725ba0ff405393810006392462a8101019102de00a80070106119417080d51775004e00980b681ab0054041800709324fdc2f34013802a001c04184651b5a0b8401e824b18b6053400940b7802a020c003849927ee446c05b80150106001c24c911b007a01c204fc17f0042038a041c015000e12640418103002a027c0688083000e18e424c800305da03f437d8391071e02ec017882901a9027e00a80070932020c13a838f0c7203f2041c015000e12644448015000e12640418637013d020e00a8007093204c433092c905ba037c04180bb0df610a40648c5501e904c600a8007093204c483b40df8262037c041c0830266028481541338266048e03d807f1bd9020e0918095010602b46ef4123824637a40578df2814340e40508dfe8267378c0d381ad035e3e747b186931f9504c620c86c101061b52066c0cd083103d607a8131026604d403d80ed81da360209ad02309563c92099c09501060722098c131012a020c6f341319bfa01ec81440f581ba0d8c04b80f48247025c04e9020816f02dc6e380b702463ff2096c015006e15a47f28189034206946fd8f4f056e3f02093c4dd277d04966e18fe1013202447ee911b1fb5048e04a8ff682433db47bb80a51ee5023681b904d013237f2044c0890119047e37d80c8823b480c67b411b89ae00340228219008a032600680c8823302e487940d581aa073404b8b648207001c31c82b5247e01e495d8077014e0cc400c811f111d040606a8b65013a3fec78e84ab1fe902de05b8093015a372a05bc0b71ba103ee07d8dc5013a3fa207dc0af012e371a07acf2b20a212ac82440ef9ac63b8c0498ed681db37dc2558dfc81cf019c6e3408d811a012a072c05920ad035606a900081c73d446c4809d1ea5037670383b71b05035680384ab1e3d033636180ad0da9032e6aa80931199032601381528183016433540bf801a009c23640b7813a4022012c045004902ce04d804500a102c61ca8382815f0e5c18c40ad87420c62052c39f063102861ce8318813b0e8c18c4099874e0c6204bc3af063102561dd831881270ea418c409187660c62047c3a50631021e2ac8318810b157c18c4083875a0c6203fc39b063101ee1da831880e70e6418c406787720c62030c38106310166245831880ab129c887404189960102028c4cd0081012e267804080931344020404587e6) (ReplayFast.packedGroup 6 0x6e006802700020074011803f00020074013800d00360064233915907fa018a011cb1f0431006e21486fb043100060008059016d000626b84530036002400084d708a6003405f846b01d601ac02a84fb011a1094011804a8003135c22986d7005e135c2298131001a022405f846b14da03ac035805509f601ec44b8119043248f41a08afb00020a92017c4d708a6006e176805b003602da011c0d90255004e0108d2b0052007400940219a5615342cf8037004600e40178017006205fc0198021007600f46c5818900c201cc0d986db0bbe255201dc17f003a019c02b40399a56007c01180371a5600742cf8017006200840bf8d9100723dac019cad704be00ca01cc54d013a00ea019c64f0052055c2e4814f2129008e2cf8d2b004600da018c01f10421722011c01f002e008c01c825f1a9602040e88041022e135c2c8894517a20f74019895501d23b52011c01f002e0074018858f0b2217f4280802312aa0fc41a980e915b62512011c25707ba008c0224031816e022c12b801f002e193c00e864500c2013407781730062001c02c907703f63daa020c25f0f2a352c0e8808105ca045c2c890e7006500f66c285431b1500de2d080ec806303a428181d90eb100be2cf8142805b09cc004400182ee0002014c1330001007605a80008037136c046401987ae001200ac015015a02546b040159ad2027476e4011815a024c6fe400f819a01b48288093206d00260698000800b00040e380b502a1000600180090262058c004801100521274098800f00020054016803104c20e3c62980fd08be041a000c029093a003c0048011007a145409880b9017a04641c880fd08be11940348005034616dc7228000800b00a428a80fd0d92084c0024015805212740078009007a1454098920f0032060c00d82a104be005200dc009241e006409f8029093a003c008803d0a2a04c462c801b005e03840d480cf071e352c04f401b98b2043c91c80bb00ba0e4407e8afd02010066014849d002200741c7837501f90056004813f006e00440b280d5027a052c0204011801204c403c80770152029c00d8019241e043c629808f0535003e00485f90cb2179c008800f002900f600b80090262058c0718029093a11444aa896f00c2137c043805300de01247fd90110df609048018ff101e600f2037c029093a002409882ed02322f840068027007e041c0348dc7250e00da029c6531a0204f408e40499b9e4acc7fd400982da000c0248009223a200c0898111005e01bc01680b9033602ec178801f00a600dc08685c10106138c059406f8092002408980bb022200bc178802d0172066c0538b5d23da007c88e800312ae04b4029815f0b820d6c447406381960372024c00900c600240148b77007a4474401924301f6035c02483fd111d010604d804080db033404e80952062410c2558f2880a303d4028404982020122031c38f072200bc05d8114809b0e4405580bb02a900260148063009e0024023923f00f201dc01f80a7003220a444740098052018c027800904ea119c1c780fc8013005c00180630052013c037804d02d205fc9bd8039001204243d4812f1d850136014806300da00dc00b8003009e01bc46288d301aa170c068802700d604e403882df02120132036c017000602640cc92fd04260464077800582e60012031c01700c603dc0ae816d01de154c00f8ecc80c71274014c0630051013601b9345028e0562014c04d0052054c09b803d014a01b463082411c9213dc7fd406d814a03fc7f4807f0721013606181368053005c0318137014604c403a85c922c21f6401e8ff900da02bc7f78c61009a00a40c18e5c80eb04dc031803d00da031442f80751fde00740578b30818701b401e4099832e066401890c0811f097c08f406d811e01b412080e71ff1023e04780ff00ce3712047cfef012e373203fc0a51fd210a427b8ff080db029404e8dcc80bf02ec4144029803601dc03f806d03aa006c014802d07f2017c0558031212a164c0e383fd018d01b602f8003279d017e0558031212a071c04780ab0062030c036807f0ca6029c01484d70006170c2798139080e017c1ef802480ff02ac018909500fe005c40981c680ff006c018802901322bec09880ab212a029c0168003029a13cc95b808d021e0a9403f81270019028600b817f0006049c01081208133000c05380a90206034c0048124811f005c409408d811a01ee03d8df1014a380203dc067013a40f202bcf7101323da202ac08f00f6015402b923f02de071a02bc353007a059c02a81350a9a005c02b8501052203ba02bc08f007a059c03d923f0daa015c06d4055807a01ec04780b501422f841c786fb247e00bc00e834b067e0d2406980f90722050406480bb00aa03d2050c03d247e02d4050928b02e1028609180a082e3378c8158093203905be02d8fcd071d00ee01e8f75016a3dc2000c0010075017e000805e82db0004496416b800223920b3c0011c5101be000806e802b234400a4165835600520b1d1fb00290586000841482bf000452e415d800249120acc00118050026000800882a741f400a414f80024fc20a6c00127a1052e00093608293331400a414595ce00520a1d0eb002905064318014827b000487a413ba1a6005209bc641002904d631d8014826718d400a41318c46005208fc0010635))) (q (ReplayFast.packedGroup 4 0x1f3c3c180130cda15142a3841d00ca062c0e280b0801300040034005810a037a000c10b00122084004810b07ce011c0058391000a000405b816d010e01847b78e631faa07ac0c6816a801b005c077400b8216002405580788013042c0048005203d0026004800305da005c0858005016e05b407784db00c2056c8214009801600140048429005610b400680b7010605b40308013208a40ec04a8df4801b00140278b4a80130024013800d0096000c000811b006a0412006c0010086000c27940098012003400285f300060bb409a845d009e11240a286010002194c00c86fb0302017c0284009800a17cc09a804f111100160148149000a007402d4005802203ac004800f0a9a0004002835308c6005c07781410a020a42008c01d09ae02fc001800105da0204050400f803a04a2005c001004a0322000c00302160024000801d00360bb40058127001e005c077808502e640bc7bd809707ce381a007c0b701060304010816c80170004232800927ee119c00d8011003a120c139885505da02dc041861709b6003c08b90e722aa039498682270836002c00a401185da007424183dd00464fdc05b808309b610f43978d33002202741a340238df6007400c80470c3d006e000801d0036032437d803f0032020c1a980b7002e03bc69680850bbd) (q (ReplayFast.packedGroup 2 0x26000800701d2021422c4005801a0024078802d000605cc234855302e64b5c28186550b36165c77e800504e20d541ac86f90e021c0c3a8800b12ba007c281843700fa178c22b8253090604ec09885f114ae263c50181bd02c1002e3e787830c2a004c3368545001e002c21b90c2801f096c21d87888017) (ReplayFast.packedGroup 0 0x5c0778173000200140018091000e03c4004827102861be42cf90d1016d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39786 : (runProg 6 (evenMask 217) (s39786,get4 s39786 0) p39786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h20 h26 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h112 h115 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u16 (R u14 Z762 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z771 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 Z773 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z774 14) 16) 48)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s39786 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4012 u12 12) u76 76),(R (R Z7754 u28 28) u104 104),(R u1 Z4 1)⟩,⟨Z1113,Z5429,Z1113,Z1113⟩,⟨(R u102 Z1968 102),Z6104,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4445 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1368,Z5547,Z1368,Z1368⟩,⟨Z2212,(R Z6362 u28 28),Z2212,Z2212⟩,⟨(R Z3261 u128 128),Z7062,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z509,(R (R (R Z4804 u12 12) u76 76) u107 107),Z509,Z509⟩,⟨Z1586,Z5670,Z1586,Z1586⟩,⟨Z2507,(R Z6560 u28 28),Z2507,Z2507⟩,⟨Z3569,Z7275,Z3569,Z3569⟩⟩,⟨⟨(R Z913 u84 84),Z5210,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1773,Z5834,Z1773,Z1773⟩,⟨Z2744,(R Z6774 u104 104),Z2744,Z2744⟩,⟨Z3784,(R Z7578 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4036 u12 12) u76 76),Z7801,(R u65 Z25 65)⟩,⟨(R u7 Z1145 7),Z5453,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z6152 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),Z6897,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u15 15),Z4574,(R (R (R u7 Z317 7) u8 8) u15 15),(R (R (R u7 Z317 7) u8 8) u15 15)⟩,⟨Z1391,Z5575,Z1391,Z1391⟩,⟨(R (R Z2292 u76 76) u107 107),Z6396,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3355,Z7095,Z3355,Z3355⟩⟩,⟨⟨Z641,(R (R Z4825 u12 12) u76 76),Z641,Z641⟩,⟨Z1633,(R Z5698 u115 115),Z1633,Z1633⟩,⟨(R Z2582 u58 58),(R Z6634 u104 104),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3613,(R Z7358 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u20 Z974 20),(R Z5237 u32 32),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1824,Z5974,Z1824,Z1824⟩,⟨Z2836,Z6811,Z2836,Z2836⟩,⟨Z3835,Z7612,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4315,Z7829,(R u1 Z42 1)⟩,⟨(R (R (R Z1206 u8 8) u32 32) u56 56),Z5484,(R (R (R Z1206 u8 8) u32 32) u56 56),(R (R (R Z1206 u8 8) u32 32) u56 56)⟩,⟨(R u57 Z2099 57),Z6200,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3123 u128 128),(R Z6949 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4635,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1475,(R Z5609 u32 32),Z1475,Z1475⟩,⟨Z2330,Z6440,Z2330,Z2330⟩,⟨Z3430,Z7126,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4847 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5774 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,Z6690,Z2625,Z2625⟩,⟨Z3689,Z7499,Z3689,Z3689⟩⟩,⟨⟨Z1046,Z5271,Z1046,Z1046⟩,⟨Z1847,Z6016,Z1847,Z1847⟩,⟨(R Z2877 u115 115),Z6837,(R Z2877 u115 115),(R Z2877 u115 115)⟩,⟨Z3875,(R Z7688 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4388 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5515 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z6260,Z2166,Z2166⟩,⟨(R u126 Z3209 126),(R Z7017 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4769 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),(R Z5631 u32 32),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 Z2409 48),Z6508,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3519,(R Z7164 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4878 u12 12) u76 76) u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1741,(R Z5803 u107 107),Z1741,Z1741⟩,⟨(R u20 Z2686 20),Z6741,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3739,Z7539,Z3739,Z3739⟩⟩,⟨⟨Z1076,Z5299,Z1076,Z1076⟩,⟨(R Z1893 u38 38),Z6056,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2947 57),Z6857,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z3982 u12 12) u76 76),(R Z7737 u28 28),(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4018 u12 12) u76 76),(R (R Z7761 u28 28) u104 104),(R u1 Z13 1)⟩,⟨(R Z1124 u118 118),(R (R Z5434 u32 32) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6118,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6884,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4452 u32 32) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1374,(R Z5553 u107 107),Z1374,Z1374⟩,⟨Z2245,Z6370,Z2245,Z2245⟩,⟨Z3322,Z7067,Z3322,Z3322⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4809 u12 12) u76 76),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1591,(R (R Z5675 u107 107) u115 115),Z1591,Z1591⟩,⟨(R u121 Z2538 121),Z6576,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3575,Z7307,Z3575,Z3575⟩⟩,⟨⟨Z917,(R Z5217 u115 115),Z917,Z917⟩,⟨Z1791,(R Z5856 u115 115),Z1791,Z1791⟩,⟨Z2761,(R Z6796 u28 28),Z2761,Z2761⟩,⟨Z3801,(R Z7588 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4046 u12 12) u76 76),(R Z7809 u104 104),(R u65 Z29 65)⟩,⟨(R u71 Z1158 71),(R Z5468 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6159,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z6901,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),Z4586,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5580 u115 115),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2306,Z6406,Z2306,Z2306⟩,⟨Z3375,Z7100,Z3375,Z3375⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4830 u12 12) u32 32) u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1654 u128 128),Z5704,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2589,Z6646,Z2589,Z2589⟩,⟨Z3635,Z7381,Z3635,Z3635⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z5242 u32 32) u115 115),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1828,Z5984,Z1828,Z1828⟩,⟨Z2842,Z6815,Z2842,Z2842⟩,⟨Z3854,Z7616,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4338,(R Z7835 u104 104),(R u65 Z63 65)⟩,⟨Z1222,Z5495,Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R Z6216 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6959,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z387,Z4688,Z387,Z387⟩,⟨Z1481,(R Z5615 u32 32),Z1481,Z1481⟩,⟨Z2342,(R Z6456 u28 28),Z2342,Z2342⟩,⟨Z3449,(R Z7133 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4862 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5779 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,Z6708,Z2637,Z2637⟩,⟨Z3707,Z7516,Z3707,Z3707⟩⟩,⟨⟨Z1051,Z5276,Z1051,Z1051⟩,⟨Z1854,Z6024,Z1854,Z1854⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6842 u28 28),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨Z3879,Z7705,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4399,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1282 u90 90),(R Z5520 u32 32),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,Z6272,Z2180,Z2180⟩,⟨Z3230,Z7032,Z3230,Z3230⟩⟩,⟨⟨Z436,(R (R Z4774 u12 12) u76 76),Z436,Z436⟩,⟨Z1568,(R Z5642 u32 32),Z1568,Z1568⟩,⟨Z2443,Z6522,Z2443,Z2443⟩,⟨Z3525,Z7168,Z3525,Z3525⟩⟩,⟨⟨Z864,(R (R (R Z4889 u12 12) u76 76) u115 115),Z864,Z864⟩,⟨(R u102 Z1749 102),(R (R Z5810 u107 107) u115 115),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u120 Z2709 120),Z6746,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3756,(R Z7547 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z1083,(R Z5306 u115 115),Z1083,Z1083⟩,⟨(R u102 Z1898 102),Z6066,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2951 121),Z6861,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z3992 u12 12) u76 76),(R Z7741 u28 28),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4027 u12 12) u76 76),(R Z7766 u28 28),(R u1 Z17 1)⟩,⟨(R Z1128 u118 118),(R Z5439 u32 32),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1984 7),(R Z6132 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z6889,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4506,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1381,(R Z5558 u107 107),Z1381,Z1381⟩,⟨(R u48 Z2253 48),Z6380,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3328,Z7086,Z3328,Z3328⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4814 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1597,Z5681,Z1597,Z1597⟩,⟨(R u121 Z2551 121),Z6596,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,(R Z7322 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z943,(R Z5222 u32 32),Z943,Z943⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z5868 u115 115),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R Z2769 u118 118),Z6802,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3809,(R (R Z7592 u28 28) u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4213,Z7821,(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),(R Z5473 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2035 48),Z6168,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6922 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4606 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5589 u32 32) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2318 u46 46),Z6416,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3385,Z7104,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R (R Z4836 u12 12) u32 32) u76 76),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5757 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2607 u118 118),Z6668,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3647,Z7489,Z3647,Z3647⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5248,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1832,(R Z5992 u28 28),Z1832,Z1832⟩,⟨Z2851,Z6822,Z2851,Z2851⟩,⟨Z3861,Z7627,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4356,(R Z7846 u104 104),(R u65 Z67 65)⟩,⟨(R Z1229 u84 84),(R Z5501 u115 115),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,Z6228,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6964,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4707 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R (R (R Z5620 u32 32) u107 107) u115 115),Z1490,Z1490⟩,⟨Z2347,Z6472,Z2347,Z2347⟩,⟨Z3456,Z7145,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4867 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z5785,Z1706,Z1706⟩,⟨Z2669,(R Z6721 u28 28),Z2669,Z2669⟩,⟨Z3713,(R Z7524 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z1058,(R Z5283 u107 107),Z1058,Z1058⟩,⟨Z1864,Z6034,Z1864,Z1864⟩,⟨(R u57 Z2939 57),(R Z6846 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3883,Z7714,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4406,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5526,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,Z6288,Z2187,Z2187⟩,⟨(R Z3234 u64 64),Z7046,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R (R Z4779 u12 12) u76 76) u115 115),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5648 u32 32),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R Z2451 u112 112),(R Z6536 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3531,(R Z7205 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z4894 u12 12) u76 76) u115 115),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1754,(R Z5823 u115 115),Z1754,Z1754⟩,⟨Z2722,(R Z6754 u28 28),Z2722,Z2722⟩,⟨Z3762,(R Z7557 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R Z1101 u30 30),(R Z5418 u32 32),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z1903 102),Z6076,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2955 121),Z6866,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z3996 u12 12) u76 76),(R Z7745 u28 28),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4032 u12 12) u76 76) u115 115),Z7778,(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),Z5446,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6144,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z6893,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4512,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1387,Z5564,Z1387,Z1387⟩,⟨Z2282,Z6390,Z2282,Z2282⟩,⟨Z3341,Z7091,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4820 u12 12) u76 76),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1602,Z5686,Z1602,Z1602⟩,⟨Z2572,Z6620,Z2572,Z2572⟩,⟨Z3609,Z7346,Z3609,Z3609⟩⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z5231,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1820,Z5958,Z1820,Z1820⟩,⟨(R u62 Z2781 62),Z6807,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,(R Z7596 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4246,(R Z7825 u104 104),(R u1 Z38 1)⟩,⟨(R u71 Z1174 71),(R Z5479 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z6188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3117,Z6926,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z330 71),(R Z4618 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1461,(R Z5594 u32 32),Z1461,Z1461⟩,⟨Z2322,Z6428,Z2322,Z2322⟩,⟨Z3422,(R Z7118 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4841 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5763 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2616,(R Z6680 u104 104),Z2616,Z2616⟩,⟨Z3663,Z7495,Z3663,Z3663⟩⟩,⟨⟨Z1032,Z5256,Z1032,Z1032⟩,⟨Z1836,Z6004,Z1836,Z1836⟩,⟨(R u120 Z2859 120),Z6832,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3866,Z7661,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4372 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5509 u32 32),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6248,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z6982 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4718,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1498,(R Z5626 u32 32),Z1498,Z1498⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3505,Z7154,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,(R Z5792 u107 107),Z1732,Z1732⟩,⟨(R u20 Z2676 20),Z6735,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3722,(R Z7529 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z1072,Z5288,Z1072,Z1072⟩,⟨(R Z1869 u104 104),Z6046,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2943 57),(R Z6851 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z3895 u12 12) u76 76),Z7727,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4416,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1359,Z5531,Z1359,Z1359⟩,⟨Z2198,Z6354,Z2198,Z2198⟩,⟨Z3257,Z7056,Z3257,Z3257⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4799 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1582,Z5664,Z1582,Z1582⟩,⟨(R u48 (R u16 Z2461 16) 48),(R Z6548 u28 28),(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3563,Z7241,Z3563,Z3563⟩⟩,⟨⟨Z897,(R (R Z4900 u12 12) u76 76),Z897,Z897⟩,⟨Z1758,(R Z5828 u115 115),Z1758,Z1758⟩,⟨Z2735,Z6766,Z2735,Z2735⟩,⟨Z3778,Z7562,Z3778,Z3778⟩⟩,⟨⟨Z1105,Z5423,Z1105,Z1105⟩,⟨Z1923,Z6090,Z1923,Z1923⟩,⟨(R u121 Z2959 121),Z6872,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7750 u28 28),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7756 u28 28),(R u1 Z5 1)⟩,⟨Z1114,Z5430,Z1114,Z1114⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6108,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2964 121),Z6879,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4446 u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,Z5549,Z1369,Z1369⟩,⟨Z2242,(R Z6363 u28 28),Z2242,Z2242⟩,⟨Z3318,(R Z7063 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z4805 u12 12) u76 76),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1588,Z5671,Z1588,Z1588⟩,⟨(R u57 Z2509 57),(R Z6562 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z7283 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5212,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1787,Z5837,Z1787,Z1787⟩,⟨Z2745,Z6777,Z2745,Z2745⟩,⟨Z3786,Z7581,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4042 u12 12) u76 76),(R Z7803 u104 104),(R u65 Z26 65)⟩,⟨(R u7 Z1146 7),(R Z5464 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6154,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z6898,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4575,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,Z5576,Z1392,Z1392⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6398,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3359,Z7096,Z3359,Z3359⟩⟩,⟨⟨Z644,(R (R (R Z4826 u12 12) u32 32) u76 76),Z644,Z644⟩,⟨Z1634,(R Z5700 u115 115),Z1634,Z1634⟩,⟨(R Z2584 u58 58),(R Z6636 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3620,Z7370,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5238 u32 32) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1825,Z5976,Z1825,Z1825⟩,⟨Z2837,Z6812,Z2837,Z2837⟩,⟨Z3837,(R Z7613 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4331,Z7830,(R u1 Z43 1)⟩,⟨Z1210,Z5486,Z1210,Z1210⟩,⟨(R u57 Z2100 57),Z6204,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3124,Z6952,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z363 71),Z4636,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1476,(R Z5611 u32 32),Z1476,Z1476⟩,⟨Z2332,Z6442,Z2332,Z2332⟩,⟨Z3443,(R Z7128 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4848 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5775,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6695,Z2632,Z2632⟩,⟨Z3690,(R Z7502 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z1047,(R Z5272 u115 115),Z1047,Z1047⟩,⟨Z1848,Z6018,Z1848,Z1848⟩,⟨(R u120 Z2911 120),(R Z6839 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3876,(R Z7690 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5516 u32 32) u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6264,Z2171,Z2171⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7020,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4770 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5638 u32 32) u115 115),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2413,Z6512,Z2413,Z2413⟩,⟨Z3521,(R Z7165 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4879 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1743 102),(R Z5805 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2703 120),(R Z6743 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3741,(R Z7541 u104 104),Z3741,Z3741⟩⟩,⟨⟨Z1077,Z5301,Z1077,Z1077⟩,⟨(R Z1894 u38 38),Z6060,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6858 u104 104),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R (R Z3983 u12 12) u76 76),(R Z7738 u28 28),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4019 u12 12) u76 76),(R Z7763 u28 28),(R u1 Z14 1)⟩,⟨(R Z1125 u118 118),(R Z5435 u32 32),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6124,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4454 u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1375,(R (R Z5554 u107 107) u115 115),Z1375,Z1375⟩,⟨(R u48 Z2247 48),Z6372,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3323,Z7082,Z3323,Z3323⟩⟩,⟨⟨Z531,(R (R Z4811 u12 12) u76 76),Z531,Z531⟩,⟨Z1592,(R Z5676 u107 107),Z1592,Z1592⟩,⟨(R u121 Z2541 121),Z6580,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z7309,Z3579,Z3579⟩⟩,⟨⟨(R u20 Z921 20),Z5218,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1813 u107 107),Z5858,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2764,Z6799,Z2764,Z2764⟩,⟨Z3803,(R Z7589 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4048 u12 12) u76 76),(R Z7810 u104 104),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),Z5469,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6160,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6918,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4590 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5582,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,Z6408,Z2310,Z2310⟩,⟨Z3380,Z7101,Z3380,Z3380⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4832 u12 12) u32 32) u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5707,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2590,Z6652,Z2590,Z2590⟩,⟨Z3642,(R Z7390 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z983 20),(R Z5243 u32 32),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1829,Z5986,Z1829,Z1829⟩,⟨(R Z2848 u56 56),Z6816,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3858,Z7622,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4350 u115 115),Z7838,(R u65 Z64 65)⟩,⟨(R u120 Z1223 120),Z5497,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2126 121),Z6218,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6960,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4690,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,(R Z5616 u32 32),Z1484,Z1484⟩,⟨Z2344,Z6460,Z2344,Z2344⟩,⟨Z3451,(R Z7134 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4863 u12 12) u76 76) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R Z5781 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2639,Z6712,Z2639,Z2639⟩,⟨Z3708,Z7518,Z3708,Z3708⟩⟩,⟨⟨Z1053,(R Z5279 u107 107),Z1053,Z1053⟩,⟨Z1858,Z6028,Z1858,Z1858⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z6843 u28 28) u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z3880,(R Z7707 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4402 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5522,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2183,(R Z6276 u104 104),Z2183,Z2183⟩,⟨Z3231,Z7034,Z3231,Z3231⟩⟩,⟨⟨Z440,(R (R (R Z4775 u12 12) u76 76) u107 107),Z440,Z440⟩,⟨Z1571,(R (R Z5643 u32 32) u115 115),Z1571,Z1571⟩,⟨(R (R Z2448 u107 107) u112 112),Z6524,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3527,Z7175,Z3527,Z3527⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z4890 u12 12) u76 76),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u102 Z1750 102),(R Z5812 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2716 u84 84) u115 115),Z6750,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,⟨Z3758,Z7548,Z3758,Z3758⟩⟩,⟨⟨Z1088,Z5308,Z1088,Z1088⟩,⟨(R u102 Z1899 102),Z6068,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2952 121),Z6863,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z3993 u12 12) u76 76),(R Z7742 u28 28),(R (R Z3993 u12 12) u76 76),(R (R Z3993 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4028 u12 12) u76 76),(R Z7767 u28 28),(R u1 Z18 1)⟩,⟨Z1129,(R Z5441 u32 32),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6134,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z6890,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z286 102),Z4507,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1384,Z5560,Z1384,Z1384⟩,⟨(R u48 Z2254 48),(R Z6382 u104 104),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3333,Z7087,Z3333,Z3333⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4816 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1598,(R Z5682 u115 115),Z1598,Z1598⟩,⟨(R Z2556 u115 115),Z6600,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3594,Z7325,Z3594,Z3594⟩⟩,⟨⟨(R Z964 u84 84),Z5223,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1817 u107 107) u115 115),Z5871,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R Z2770 u118 118),Z6803,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3811,(R Z7593 u28 28),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4215,Z7822,(R u65 Z34 65)⟩,⟨(R u71 Z1169 71),(R Z5475 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),Z6172,(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,⟨Z3105,Z6923,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z327 71),(R Z4614 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,(R Z5590 u32 32),Z1447,Z1447⟩,⟨(R Z2319 u46 46),Z6420,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3386,Z7105,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4837 u12 12) u32 32) u76 76),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1659,(R Z5759 u107 107),Z1659,Z1659⟩,⟨(R Z2608 u118 118),Z6672,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3649,Z7490,Z3649,Z3649⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z5249 u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1833,Z5996,Z1833,Z1833⟩,⟨(R u120 Z2853 120),Z6823,(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3862,Z7628,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4364,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R Z5502 u115 115),Z1235,Z1235⟩,⟨Z2151,Z6232,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6965,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4708 u115 115),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1495,(R (R Z5621 u32 32) u107 107),Z1495,Z1495⟩,⟨(R u126 Z2380 126),(R Z6476 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3458,(R Z7147 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z5788,Z1712,Z1712⟩,⟨(R u20 Z2670 20),Z6724,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3715,(R (R Z7526 u28 28) u104 104),Z3715,Z3715⟩⟩,⟨⟨Z1064,(R Z5284 u107 107),Z1064,Z1064⟩,⟨(R Z1865 u104 104),Z6036,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2940 57),(R Z6847 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3884,Z7715,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4407,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1341,(R Z5527 u115 115),Z1341,Z1341⟩,⟨Z2188,Z6292,Z2188,Z2188⟩,⟨Z3254,Z7050,Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4780 u12 12) u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1579 u15 15),(R Z5649 u32 32),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6538 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3534,Z7216,Z3534,Z3534⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R (R Z4896 u12 12) u76 76) u115 115),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u102 Z1755 102),Z5824,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2723,Z6758,Z2723,Z2723⟩,⟨Z3763,(R Z7558 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z1102 u30 30),Z5419,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z1905 102),Z6080,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2956 121),Z6867,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z3998 u12 12) u32 32) u76 76),(R Z7746 u28 28),(R (R (R Z3998 u12 12) u32 32) u76 76),(R (R (R Z3998 u12 12) u32 32) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4033 u12 12) u76 76),(R Z7787 u104 104),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),Z5448,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6894,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4554 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1388,Z5565,Z1388,Z1388⟩,⟨(R (R Z2289 u107 107) u112 112),Z6392,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3351,Z7092,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z606 14),(R (R (R Z4821 u12 12) u76 76) u115 115),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1603,(R Z5693 u115 115),Z1603,Z1603⟩,⟨Z2573,Z6622,Z2573,Z2573⟩,⟨Z3610,(R Z7354 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z969 u115 115),Z5233,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1821,Z5960,Z1821,Z1821⟩,⟨(R u62 Z2790 62),(R Z6808 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3825,Z7605,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4247,(R Z7826 u104 104),(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),(R Z5480 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),Z6192,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3118 u128 128),(R Z6927 u104 104),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4627,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1469 u30 30),(R Z5596 u32 32),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2323,(R Z6432 u104 104),Z2323,Z2323⟩,⟨Z3424,(R Z7123 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4843 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),Z5764,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2619,(R Z6682 u104 104),Z2619,Z2619⟩,⟨Z3665,(R Z7496 u104 104),Z3665,Z3665⟩⟩,⟨⟨Z1038,Z5257,Z1038,Z1038⟩,⟨Z1837,Z6008,Z1837,Z1837⟩,⟨(R u120 Z2860 120),Z6833,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3868,(R Z7673 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z87,Z4376,Z87,Z87⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5511 u32 32),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6252,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3199 126),Z6985,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4720,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1499,(R (R Z5627 u32 32) u115 115),Z1499,Z1499⟩,⟨(R u48 Z2402 48),(R Z6496 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3509,Z7155,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1734 u38 38),(R Z5794 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2680,Z6737,Z2680,Z2680⟩,⟨Z3733,(R Z7530 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z1073,Z5290,Z1073,Z1073⟩,⟨(R Z1870 u104 104),Z6048,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2944 57),Z6852,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3951,(R Z7733 u28 28),Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4419,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1363 u28 28),(R Z5542 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2204,Z6356,Z2204,Z2204⟩,⟨(R Z3258 u128 128),(R Z7058 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4800 u12 12) u32 32) u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1583,Z5666,Z1583,Z1583⟩,⟨(R u48 (R u16 Z2463 16) 48),(R (R Z6550 u28 28) u104 104),(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3564,Z7245,Z3564,Z3564⟩⟩,⟨⟨Z909,(R (R Z4903 u12 12) u76 76),Z909,Z909⟩,⟨Z1762,(R Z5830 u115 115),Z1762,Z1762⟩,⟨Z2738,(R Z6769 u28 28),Z2738,Z2738⟩,⟨Z3780,Z7564,Z3780,Z3780⟩⟩,⟨⟨Z1107,Z5425,Z1107,Z1107⟩,⟨(R u102 Z1955 102),Z6092,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2960 121),(R Z6874 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4004 u12 12) u76 76),(R Z7751 u28 28),(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R Z7759 u28 28) u104 104),(R u1 Z7 1)⟩,⟨Z1116,(R Z5431 u32 32),Z1116,Z1116⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6114,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6880,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4447 u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1372,Z5550,Z1372,Z1372⟩,⟨(R u48 Z2243 48),(R Z6364 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3319,Z7064,Z3319,Z3319⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4807 u12 12) u76 76),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1589,(R Z5672 u107 107),Z1589,Z1589⟩,⟨(R u57 Z2512 57),(R Z6568 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z7284 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z915 u90 90),Z5214,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1788,(R Z5853 u115 115),Z1788,Z1788⟩,⟨Z2757,Z6793,Z2757,Z2757⟩,⟨Z3787,Z7584,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4043 u12 12) u76 76),Z7806,(R u65 Z27 65)⟩,⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6155,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3057 121),Z6899,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4582,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1393,(R Z5577 u115 115),Z1393,Z1393⟩,⟨(R (R Z2294 u76 76) u112 112),Z6400,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4828 u12 12) u32 32) u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1637,(R Z5701 u115 115),Z1637,Z1637⟩,⟨(R Z2585 u58 58),Z6638,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3632,(R Z7372 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u20 Z977 20),(R Z5239 u32 32),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1826,Z5978,Z1826,Z1826⟩,⟨Z2839,(R Z6813 u104 104),Z2839,Z2839⟩,⟨Z3840,Z7614,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4332,Z7832,(R u1 Z44 1)⟩,⟨(R u120 Z1212 120),Z5487,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2115 121),Z6208,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6957,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4646,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1478,(R (R Z5612 u32 32) u115 115),Z1478,Z1478⟩,⟨Z2334,Z6448,Z2334,Z2334⟩,⟨Z3446,(R Z7130 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4859 u12 12) u76 76) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1695 65),Z5777,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z6700,Z2634,Z2634⟩,⟨Z3691,(R Z7512 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z1049,Z5273,Z1049,Z1049⟩,⟨Z1852,Z6020,Z1852,Z1852⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6840 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z3877,(R Z7693 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4391,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5517 u32 32),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,Z6266,Z2173,Z2173⟩,⟨Z3211,Z7023,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4771 u12 12) u32 32) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R Z5639 u32 32),Z1553,Z1553⟩,⟨(R Z2427 u15 15),(R Z6516 u104 104),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3522,(R Z7166 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4881 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1744 102),(R Z5806 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 Z2704 120),Z6744,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3752,Z7542,Z3752,Z3752⟩⟩,⟨⟨Z1079,Z5302,Z1079,Z1079⟩,⟨(R Z1895 u38 38),(R Z6062 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2949 121),Z6859,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z3990 u12 12) u76 76),(R Z7739 u28 28),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4020 u12 12) u76 76),(R Z7764 u28 28),(R u1 Z15 1)⟩,⟨(R Z1126 u118 118),(R Z5437 u32 32),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z6887,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4464 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1376,(R Z5555 u107 107),Z1376,Z1376⟩,⟨(R u48 Z2248 48),Z6374,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3326,Z7084,Z3326,Z3326⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4812 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1594,(R Z5678 u107 107),Z1594,Z1594⟩,⟨(R u121 Z2542 121),(R Z6584 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R Z7310 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u20 Z924 20),Z5220,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1814 u115 115),Z5859,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R Z2766 u118 118),Z6800,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3805,(R Z7590 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4194,Z7813,(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),Z5471,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6162,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6919,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4598 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5583,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2313,(R Z6410 u28 28),Z2313,Z2313⟩,⟨Z3382,(R Z7102 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z651,(R (R (R (R Z4833 u12 12) u32 32) u76 76) u115 115),Z651,Z651⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5755 u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2596,(R Z6656 u104 104),Z2596,Z2596⟩,⟨Z3644,Z7393,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z986 20),(R Z5245 u32 32),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1830,Z5988,Z1830,Z1830⟩,⟨(R Z2849 u56 56),Z6817,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3859,(R Z7623 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4352 u115 115),(R Z7843 u104 104),(R u65 Z65 65)⟩,⟨(R u120 Z1224 120),Z5498,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),Z6224,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4696 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R (R Z5617 u32 32) u107 107),Z1485,Z1485⟩,⟨Z2345,Z6464,Z2345,Z2345⟩,⟨Z3452,(R Z7135 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4864 u12 12) u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1703 65),(R Z5782 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,Z6713,Z2666,Z2666⟩,⟨Z3710,Z7520,Z3710,Z3710⟩⟩,⟨⟨Z1054,(R (R Z5280 u107 107) u115 115),Z1054,Z1054⟩,⟨Z1859,Z6030,Z1859,Z1859⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6844 u28 28),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨Z3881,Z7708,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4404 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5523 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2185,Z6284,Z2185,Z2185⟩,⟨(R Z3232 u64 64),Z7037,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z4776 u12 12) u76 76),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5645 u32 32) u115 115),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6532,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3528,Z7202,Z3528,Z3528⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4892 u12 12) u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u102 Z1751 102),(R Z5813 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2719,Z6751,Z2719,Z2719⟩,⟨Z3759,Z7549,Z3759,Z3759⟩⟩,⟨⟨Z1095,Z5309,Z1095,Z1095⟩,⟨(R u102 Z1900 102),Z6070,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2953 121),(R Z6864 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z3994 u12 12) u76 76),(R (R Z7743 u28 28) u104 104),(R (R Z3994 u12 12) u76 76),(R (R Z3994 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4030 u12 12) u76 76) u115 115),(R Z7768 u28 28),(R u65 Z19 65)⟩,⟨(R u7 Z1132 7),(R Z5442 u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6136,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),(R Z6891 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u102 Z289 102),Z4508,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1385,(R Z5561 u115 115),Z1385,Z1385⟩,⟨Z2256,(R Z6384 u104 104),Z2256,Z2256⟩,⟨Z3337,Z7088,Z3337,Z3337⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4817 u12 12) u76 76) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1600,Z5683,Z1600,Z1600⟩,⟨Z2560,Z6602,Z2560,Z2560⟩,⟨Z3595,Z7326,Z3595,Z3595⟩⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z5225,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1818,Z5939,Z1818,Z1818⟩,⟨Z2771,Z6804,Z2771,Z2771⟩,⟨Z3817,(R Z7594 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4224,(R Z7823 u104 104),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),(R (R Z5476 u107 107) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6180,Z2083,Z2083⟩,⟨Z3106,Z6924,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z328 71),(R Z4615 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1458,(R Z5592 u32 32),Z1458,Z1458⟩,⟨(R Z2320 u46 46),Z6422,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3388,(R Z7108 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z4839 u12 12) u76 76),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u1 Z1663 1),(R Z5760 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),(R Z6674 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3651,(R Z7491 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z5250,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1834,Z6000,Z1834,Z1834⟩,⟨(R u120 Z2854 120),Z6828,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3863,Z7630,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4369 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5504,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6240,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u62 Z3181 62),(R Z6972 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4715,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1496,(R (R Z5623 u32 32) u107 107),Z1496,Z1496⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6484,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3501,Z7149,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,(R Z5790 u107 107),Z1720,Z1720⟩,⟨Z2674,Z6732,Z2674,Z2674⟩,⟨Z3716,(R Z7527 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z1067,Z5286,Z1067,Z1067⟩,⟨(R Z1866 u104 104),Z6038,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2941 57),Z6849,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3885,Z7716,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4408,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1352,Z5528,Z1352,Z1352⟩,⟨Z2194,Z6350,Z2194,Z2194⟩,⟨Z3255,Z7054,Z3255,Z3255⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4782 u12 12) u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1580,(R Z5652 u32 32),Z1580,Z1580⟩,⟨(R Z2453 u107 107),(R Z6542 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3550,(R Z7217 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z4897 u12 12) u76 76) u115 115),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u102 Z1756 102),Z5826,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2729,Z6760,Z2729,Z2729⟩,⟨Z3775,(R Z7559 u104 104),Z3775,Z3775⟩⟩,⟨⟨Z1103,Z5421,Z1103,Z1103⟩,⟨Z1911,(R Z6082 u104 104),Z1911,Z1911⟩,⟨(R u121 Z2957 121),Z6868,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z3999 u12 12) u32 32) u76 76),(R Z7748 u28 28),(R (R (R Z3999 u12 12) u32 32) u76 76),(R (R (R Z3999 u12 12) u32 32) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4034 u12 12) u76 76),(R Z7798 u104 104),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R Z5449 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z6150 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z6895,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4566,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1389,(R Z5572 u115 115),Z1389,Z1389⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6394,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3352,Z7093,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4822 u12 12) u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1604,Z5696,Z1604,Z1604⟩,⟨Z2579,Z6628,Z2579,Z2579⟩,⟨Z3611,(R Z7355 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u20 Z971 20),Z5234,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1822,Z5964,Z1822,Z1822⟩,⟨(R (R Z2795 u38 38) u56 56),Z6809,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3830,(R Z7607 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4250,Z7827,(R u1 Z40 1)⟩,⟨Z1182,Z5482,Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z6194 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3119 u128 128),Z6928,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4630 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1470 u30 30),(R Z5597 u32 32),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2325,Z6434,Z2325,Z2325⟩,⟨Z3425,Z7124,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4844 u12 12) u76 76) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1678 1),Z5766,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2620,(R Z6684 u104 104),Z2620,Z2620⟩,⟨Z3668,Z7497,Z3668,Z3668⟩⟩,⟨⟨Z1041,(R Z5268 u107 107),Z1041,Z1041⟩,⟨Z1838,(R Z6012 u104 104),Z1838,Z1838⟩,⟨Z2865,(R Z6834 u104 104),Z2865,Z2865⟩,⟨Z3873,Z7674,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z88,Z4383,Z88,Z88⟩,⟨(R u57 Z1248 57),(R (R Z5512 u32 32) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2163,(R Z6254 u28 28),Z2163,Z2163⟩,⟨(R u126 Z3205 126),(R Z6997 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4731,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1530 126),(R Z5628 u32 32),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u48 Z2404 48),Z6500,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3512,Z7156,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4875 u12 12) u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1735 u38 38),(R Z5795 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u20 Z2681 20),(R Z6738 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3735,(R Z7534 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z1074,Z5291,Z1074,Z1074⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z6855,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3955 u115 115),(R Z7734 u28 28),(R Z3955 u115 115),(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨Z194,(R Z4422 u32 32),Z194,Z194⟩,⟨(R Z1364 u28 28),Z5543,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,Z6358,Z2207,Z2207⟩,⟨(R Z3259 u128 128),Z7060,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4801 u12 12) u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1584,(R Z5667 u115 115),Z1584,Z1584⟩,⟨(R u48 (R u16 Z2472 16) 48),(R (R Z6552 u28 28) u104 104),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3566,(R Z7253 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5208,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1765,(R Z5831 u115 115),Z1765,Z1765⟩,⟨Z2740,Z6771,Z2740,Z2740⟩,⟨Z3782,Z7565,Z3782,Z3782⟩⟩,⟨⟨Z1108,(R Z5426 u115 115),Z1108,Z1108⟩,⟨(R u102 Z1957 102),Z6094,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2961 121),(R Z6875 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4010 u12 12) u76 76),(R Z7752 u28 28),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R Z7760 u28 28) u104 104),(R u1 Z12 1)⟩,⟨Z1119,(R Z5433 u32 32),Z1119,Z1119⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6115,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6881,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4448 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1373,(R Z5551 u107 107),Z1373,Z1373⟩,⟨Z2244,Z6368,Z2244,Z2244⟩,⟨Z3321,Z7066,Z3321,Z3321⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R (R Z4808 u12 12) u76 76) u115 115),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1590,(R Z5674 u107 107),Z1590,Z1590⟩,⟨(R u57 Z2518 57),Z6572,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,Z7287,Z3574,Z3574⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5216,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1790,(R Z5855 u115 115),Z1790,Z1790⟩,⟨Z2758,Z6795,Z2758,Z2758⟩,⟨Z3789,Z7586,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4044 u12 12) u76 76),(R Z7808 u104 104),(R u65 Z28 65)⟩,⟨(R u7 Z1149 7),Z5467,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6158,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3069 u107 107) u115 115),Z6900,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u71 Z320 71),Z4583,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1427,(R Z5579 u115 115),Z1427,Z1427⟩,⟨Z2295,Z6404,Z2295,Z2295⟩,⟨Z3373,Z7099,Z3373,Z3373⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z4829 u12 12) u32 32) u76 76) u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1643,Z5703,Z1643,Z1643⟩,⟨(R Z2586 u58 58),Z6644,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3633,Z7375,Z3633,Z3633⟩⟩,⟨⟨(R u20 Z980 20),(R Z5241 u32 32),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨Z2840,Z6814,Z2840,Z2840⟩,⟨Z3841,Z7615,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4334 u107 107),(R Z7834 u104 104),(R u65 Z62 65)⟩,⟨(R u120 Z1217 120),(R Z5494 u115 115),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2117 121),Z6212,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6958,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4687,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1479,(R Z5613 u32 32),Z1479,Z1479⟩,⟨Z2336,Z6452,Z2336,Z2336⟩,⟨Z3447,(R (R Z7132 u28 28) u104 104),Z3447,Z3447⟩⟩,⟨⟨Z811,(R (R Z4860 u12 12) u76 76),Z811,Z811⟩,⟨(R u65 Z1698 65),Z5778,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6704,Z2635,Z2635⟩,⟨Z3696,Z7515,Z3696,Z3696⟩⟩,⟨⟨Z1050,Z5275,Z1050,Z1050⟩,⟨Z1853,Z6022,Z1853,Z1853⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6841 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3878,(R Z7695 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4392,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5519 u32 32),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z6268,Z2177,Z2177⟩,⟨Z3229,(R Z7029 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4772 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1566,(R Z5641 u32 32),Z1566,Z1566⟩,⟨Z2441,Z6518,Z2441,Z2441⟩,⟨Z3524,Z7167,Z3524,Z3524⟩⟩,⟨⟨Z859,(R (R Z4882 u12 12) u76 76),Z859,Z859⟩,⟨Z1746,(R (R Z5807 u107 107) u115 115),Z1746,Z1746⟩,⟨Z2706,Z6745,Z2706,Z2706⟩,⟨Z3754,Z7543,Z3754,Z3754⟩⟩,⟨⟨Z1082,(R Z5305 u115 115),Z1082,Z1082⟩,⟨Z1897,(R Z6064 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2950 121),Z6860,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z3991 u12 12) u76 76),(R Z7740 u28 28),(R (R Z3991 u12 12) u76 76),(R (R Z3991 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4026 u12 12) u76 76),(R Z7765 u28 28),(R u1 Z16 1)⟩,⟨(R Z1127 u118 118),(R (R Z5438 u32 32) u115 115),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z6888,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,(R Z4478 u107 107),Z247,Z247⟩,⟨Z1377,(R Z5557 u107 107),Z1377,Z1377⟩,⟨Z2250,Z6376,Z2250,Z2250⟩,⟨Z3327,(R Z7085 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4813 u12 12) u32 32) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1595,(R Z5679 u107 107),Z1595,Z1595⟩,⟨(R u121 Z2550 121),Z6592,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,Z7320,Z3591,Z3591⟩⟩,⟨⟨(R u20 Z926 20),Z5221,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1815 u107 107) u115 115),Z5862,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R Z2767 u118 118),(R Z6801 u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3806,(R Z7591 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4199,Z7815,(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),Z5472,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2024 u104 104),Z6164,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6920,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4602 u107 107) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5588 u32 32),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2316 u46 46),(R Z6412 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3384,Z7103,Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R (R Z4834 u12 12) u32 32) u76 76),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5756 u107 107) u115 115),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2602,Z6664,Z2602,Z2602⟩,⟨Z3645,Z7395,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z989 20),(R Z5246 u32 32),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1831,(R Z5990 u28 28),Z1831,Z1831⟩,⟨(R Z2850 u56 56),Z6820,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3860,(R Z7625 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4354,(R Z7844 u104 104),(R u65 Z66 65)⟩,⟨(R u120 Z1228 120),(R Z5499 u115 115),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2131 u107 107),Z6226,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6962,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4704 u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1487,(R (R Z5619 u32 32) u107 107),Z1487,Z1487⟩,⟨Z2346,Z6468,Z2346,Z2346⟩,⟨Z3454,Z7141,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4866 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5784,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6715,Z2668,Z2668⟩,⟨Z3712,(R Z7522 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z1056,(R Z5281 u107 107),Z1056,Z1056⟩,⟨Z1860,Z6032,Z1860,Z1860⟩,⟨(R u57 Z2938 57),(R Z6845 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3882,(R Z7713 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z141,Z4405,Z141,Z141⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5524,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2186,Z6286,Z2186,Z2186⟩,⟨(R Z3233 u64 64),Z7045,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R (R Z4778 u12 12) u76 76),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5646 u32 32) u115 115),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z6534 u28 28),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3530,Z7204,Z3530,Z3530⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z4893 u12 12) u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1752,(R Z5816 u107 107),Z1752,Z1752⟩,⟨Z2720,Z6753,Z2720,Z2720⟩,⟨Z3760,Z7550,Z3760,Z3760⟩⟩,⟨⟨(R Z1098 u30 30),Z5312,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u102 Z1902 102),Z6074,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2954 121),Z6865,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z3995 u12 12) u76 76),(R Z7744 u28 28),(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4031 u12 12) u76 76) u115 115),(R Z7777 u104 104),(R u65 Z20 65)⟩,⟨(R u7 Z1135 7),Z5444,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6138,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),Z6892,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u102 Z292 102),Z4510,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1386,Z5562,Z1386,Z1386⟩,⟨(R u48 Z2259 48),Z6386,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,(R Z7090 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z599,(R (R Z4818 u12 12) u76 76),Z599,Z599⟩,⟨Z1601,Z5685,Z1601,Z1601⟩,⟨Z2567,Z6604,Z2567,Z2567⟩,⟨Z3596,Z7337,Z3596,Z3596⟩⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z5227,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1819,Z5956,Z1819,Z1819⟩,⟨(R u62 Z2777 62),Z6806,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3823,(R Z7595 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4239,(R Z7824 u104 104),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),(R Z5477 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z6184,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3107,Z6925,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z329 71),(R Z4616 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1459,(R (R Z5593 u32 32) u115 115),Z1459,Z1459⟩,⟨Z2321,Z6424,Z2321,Z2321⟩,⟨Z3390,Z7114,Z3390,Z3390⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5762,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u118 118),(R Z6678 u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3661,Z7494,Z3661,Z3661⟩⟩,⟨⟨Z1023,(R Z5253 u115 115),Z1023,Z1023⟩,⟨Z1835,Z6002,Z1835,Z1835⟩,⟨(R u120 Z2855 120),(R Z6829 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3864,(R Z7633 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4371 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5505,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6244,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6976,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4716,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1497,(R (R Z5624 u32 32) u107 107),Z1497,Z1497⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6488,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3503,(R Z7153 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4871 u12 12) u76 76) u107 107) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,(R (R Z5791 u107 107) u115 115),Z1726,Z1726⟩,⟨(R u20 Z2675 20),Z6734,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3719,(R Z7528 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z1070,(R Z5287 u115 115),Z1070,Z1070⟩,⟨(R Z1867 u104 104),Z6040,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2942 57),Z6850,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3886,(R Z7723 u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4415,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1358,Z5530,Z1358,Z1358⟩,⟨Z2196,Z6352,Z2196,Z2196⟩,⟨Z3256,Z7055,Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4783 u12 12) u76 76),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1581,(R Z5663 u107 107),Z1581,Z1581⟩,⟨(R u48 Z2459 48),(R Z6544 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3551,Z7224,Z3551,Z3551⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4899 u12 12) u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u102 Z1757 102),Z5827,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2731,Z6765,Z2731,Z2731⟩,⟨Z3776,Z7561,Z3776,Z3776⟩⟩,⟨⟨Z1104,(R Z5422 u107 107),Z1104,Z1104⟩,⟨Z1914,(R Z6084 u104 104),Z1914,Z1914⟩,⟨(R u121 Z2958 121),(R Z6869 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4000 u12 12) u32 32) u76 76),(R (R Z7749 u28 28) u104 104),(R (R (R Z4000 u12 12) u32 32) u76 76),(R (R (R Z4000 u12 12) u32 32) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4035 u12 12) u76 76),Z7799,(R u65 Z24 65)⟩,⟨(R u7 Z1143 7),Z5452,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z6151 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),(R Z6896 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4567,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1390,Z5573,Z1390,Z1390⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6395,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3353,Z7094,Z3353,Z3353⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4824 u12 12) u76 76),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1605,Z5697,Z1605,Z1605⟩,⟨(R Z2581 u58 58),Z6632,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3612,(R (R Z7357 u28 28) u104 104),Z3612,Z3612⟩⟩,⟨⟨(R u20 Z973 20),(R Z5235 u32 32),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1823,Z5968,Z1823,Z1823⟩,⟨Z2825,Z6810,Z2825,Z2825⟩,⟨Z3833,Z7608,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4314,Z7828,(R u1 Z41 1)⟩,⟨(R u20 Z1183 20),(R Z5483 u115 115),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2097 57),(R Z6196 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3120 u128 128),Z6930,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4632 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1472 u30 30),(R (R Z5608 u32 32) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2328,Z6438,Z2328,Z2328⟩,⟨Z3427,Z7125,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4845 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5767,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z6688 u104 104),Z2623,Z2623⟩,⟨Z3670,Z7498,Z3670,Z3670⟩⟩,⟨⟨Z1044,Z5269,Z1044,Z1044⟩,⟨Z1846,Z6014,Z1846,Z1846⟩,⟨Z2866,Z6835,Z2866,Z2866⟩,⟨Z3874,Z7683,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4384,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5513 u32 32),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,(R Z6256 u28 28),Z2164,Z2164⟩,⟨(R u126 Z3206 126),(R Z6999 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4732,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1535 126),(R Z5630 u32 32),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u48 Z2407 48),Z6506,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3517,(R Z7163 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4877 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1739 102),(R (R Z5802 u107 107) u115 115),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u20 Z2682 20),Z6740,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3737,Z7536,Z3737,Z3737⟩⟩,⟨⟨Z1075,(R Z5298 u115 115),Z1075,Z1075⟩,⟨Z1888,Z6052,Z1888,Z1888⟩,⟨(R u57 Z2946 57),Z6856,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3959,(R (R Z7736 u28 28) u104 104),Z3959,Z3959⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4430 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1365 u28 28),Z5545,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2210,Z6360,Z2210,Z2210⟩,⟨(R Z3260 u128 128),Z7061,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z493,(R (R Z4803 u12 12) u76 76),Z493,Z493⟩,⟨Z1585,Z5668,Z1585,Z1585⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6554 u28 28),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3568,(R Z7254 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5209 u32 32),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1767,Z5833,Z1767,Z1767⟩,⟨Z2741,Z6772,Z2741,Z2741⟩,⟨Z3783,(R Z7568 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z1110,Z5427,Z1110,Z1110⟩,⟨(R u102 Z1959 102),Z6100,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2962 121),(R Z6876 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4011 u12 12) u76 76),(R Z7753 u28 28),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39786 ok39786)
