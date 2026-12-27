import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34914 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543863340) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 126459138850916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478159274122) (lf 8634112170965712289876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056518695862450) (lf 1103500668712976446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155085) (lf 123158187737099) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 9150638997438796218412) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48934106603593) (lf 1103512759717183496) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 828750301761896460) (lf 3178761) (lf 3178761))) (node (node (lf 10537312389) (lf 8486322014807327686684) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 8043645207327418089526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 1130496975025029142) (lf 15504023779) (lf 15504023779)) (lf 3309873)) (node (node (lf 18143888187405) (lf 14630469684) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 1053968763756265530) (lf 55531042021443) (lf 55531042021443)) (node (lf 1117020816129425608) (lf 1130514568150859812) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391845))) (node (node (node (lf 1204363) (lf 15301640203) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 7379517379178834346028) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714443) (lf 1035953273654001764) (lf 16040714443) (lf 16040714443)) (node (lf 974903) (lf 1130534361910591562) (lf 974903) (lf 974903))) (node (node (lf 1187979) (lf 125359358771211) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 136347495383092) (lf 106114751783085) (lf 106114751783085)) (node (lf 52233044189267) (lf 134702523580428) (lf 52233044189267) (lf 52233044189267)) (node (lf 3326223) (lf 6051252716781923729434) (lf 3326223) (lf 3326223))) (node (node (lf 10805764245) (lf 8412580074508629049372) (lf 10805764245) (lf 10805764245)) (node (lf 105565801250972) (lf 123157516828726) (lf 105565801250972) (lf 105565801250972)) (node (lf 59930430971941) (lf 1130534358420930582) (lf 59930430971941) (lf 59930430971941)) (lf 3473723)) (node (node (lf 10805829787) (lf 12885426234) (lf 10805829787) (lf 10805829787)) (node (lf 14295801989) (lf 981890277923536960) (lf 14295801989) (lf 14295801989)) (node (lf 1126030764498763978) (lf 1130514568285077542) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3359091))) (node (node (node (lf 4630683653) (lf 123156845395979) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380184383498) (lf 7822284272944942678060) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14698586323) (lf 1103463281693196296) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521802424) (lf 5903624711100845686792) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879587985) (lf 125354795368476) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 981901273039798324) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331803290) (lf 1130491477332590612) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490077) (lf 122058139484240) (lf 3490077) (lf 3490077))) (node (node (lf 14563942537) (lf 123155771998236) (lf 14563942537) (lf 14563942537)) (node (lf 35738356162593) (lf 1026926274868150330) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 137999044706330) (lf 61029942616103) (lf 61029942616103)) (lf 3244363)) (node (node (lf 10805829789) (lf 126456722931776) (lf 10805829789) (lf 10805829789)) (node (lf 44535120437257) (lf 1008922878185996360) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 138000118448170) (lf 16040943791) (lf 16040943791)) (lf 3375485))) (node (node (node (lf 145136138895364) (lf 116553870163975) (lf 145136138895364) (lf 145136138895364)) (node (lf 11068532859376786292772) (lf 9150539918246993887276) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726246480931749908) (lf 134702523547656) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162371) (lf 7453151215494289850380) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 819740897712701468) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 136354475212852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708908190) (lf 1103500665894404116) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309863)) (node (node (lf 10404369013426299748362) (lf 105564659515436) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 869298094524989600) (lf 1117009263874179130) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9076870068535266394278) (lf 1130514567882424352) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359063)) (node (node (lf 8265006124671624773776) (lf 128657088397396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128106595131529) (lf 9150611991234194735176) (lf 128106595131529) (lf 128106595131529)) (node (lf 13651122103079349665842) (lf 134703329247300) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 85765396856843)))) (node (node (node (node (lf 286727) (lf 12885426183) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 136354877866086) (lf 55528894341157) (lf 55528894341157)) (node (lf 1654924) (lf 1053962166686400598) (lf 1654924) (lf 1654924)) (node (lf 958549) (lf 1130534361105285182) (lf 958549) (lf 958549))) (node (node (lf 1206988891270258692) (lf 1053947873035026439) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16040468655) (lf 954863182198259764) (lf 16040468655) (lf 16040468655)) (node (lf 123709622493385) (lf 1103464381473275916) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 101164465651724) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 954848888547131420) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711688377) (lf 8633941017687197483062) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 1103486372377247766) (lf 15772475619) (lf 15772475619)) (lf 3424565)) (node (node (lf 10478164980977407000588) (lf 15704342580) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940559313576148996) (lf 8043681241621995257920) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930565173291) (lf 1103503965503078436) (lf 59930565173291) (lf 59930565173291)) (lf 3539301))) (node (node (node (lf 1597587) (lf 15436177510) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 8412535047308448284716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 184723389923400) (lf 9150639028225121796196) (lf 184723389923400) (lf 184723389923400)) (node (lf 16712130791) (lf 134705744511056) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 1117018059967332363) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 981890277923356724) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 1103489670241091596) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 7453340374375221149722) (lf 3227927) (lf 3227927))) (node (node (lf 12416458903) (lf 900805693153017884) (lf 12416458903) (lf 12416458903)) (node (lf 4362592311) (lf 8412697182392592056374) (lf 4362592311) (lf 4362592311)) (node (lf 107598678076773038304280612) (lf 1130493676758532122) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277119)) (node (node (lf 10671579287) (lf 14630469690) (lf 10671579287) (lf 10671579287)) (node (lf 13893181635) (lf 1008926176184057920) (lf 13893181635) (lf 13893181635)) (node (lf 9224444022773874507946) (lf 1130522264866586662) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3506547))) (node (node (node (lf 11074084997) (lf 3892740107) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 8412580083304722071596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569875) (lf 1103466580228128776) (lf 14698569875) (lf 14698569875)) (node (lf 958557) (lf 972878683709308936) (lf 958557) (lf 958557))) (node (node (lf 1812111379) (lf 774704901304713244) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 1117009263874179124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241820701) (lf 1130494775867523092) (lf 6241820701) (lf 6241820701)) (lf 3244321)) (node (node (lf 972865490509791368) (lf 1116978477548617756) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691421873) (lf 109956934729786) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400238713586335782) (lf 1130534358689366042) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3178833)) (node (node (lf 15100813471) (lf 13422477384) (lf 15100813471) (lf 15100813471)) (node (lf 57730333810761) (lf 123158724788296) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927409) (lf 1130534359763107882) (lf 16040927409) (lf 16040927409)) (lf 3473789))) (node (node (node (lf 13490004101) (lf 119852807700491) (lf 13490004101) (lf 13490004101)) (node (lf 103915728511147) (lf 1008926174841880620) (lf 103915728511147) (lf 103915728511147)) (node (lf 1098997070630109380) (lf 1103489669972656136) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3227907) (lf 8559955859918876213260) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 85767678754844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 900819985864540214) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101313240) (lf 1130531059751780372) (lf 15101313240) (lf 15101313240)) (lf 3244331)) (node (node (lf 120407194820755) (lf 119858310889516) (lf 120407194820755) (lf 120407194820755)) (node (lf 6644392003) (lf 128649974693946) (lf 6644392003) (lf 6644392003)) (node (lf 66527500755017) (lf 1103509462792863776) (lf 66527500755017) (lf 66527500755017)) (lf 3440987)) (node (node (lf 2886000675) (lf 15301640278) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 123159530094676) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 16845832272) (lf 2007251) (lf 2007251)) (lf 954848888546885639)))) (node (node (node (node (lf 286739) (lf 13422362635) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 864785690750517292) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 1035953265466703958) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 1130525565414785092) (lf 2007253) (lf 2007253))) (node (node (lf 11611021453) (lf 1026937269984591883) (lf 11611021453) (lf 11611021453)) (node (lf 12819226791) (lf 1026920777309929524) (lf 12819226791) (lf 12819226791)) (node (lf 14564368585) (lf 1103469879031496716) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 8781559983183671934988) (lf 3244301) (lf 3244301))) (node (node (lf 10256777044238822162438) (lf 1035913683047759900) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 32439015923739) (lf 8486403093894271664182) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772442787) (lf 1130514567211335702) (lf 15772442787) (lf 15772442787)) (lf 3359031)) (node (node (lf 103914386186381) (lf 109963377180726) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369543875) (lf 9150485886046581620800) (lf 15369543875) (lf 15369543875)) (node (lf 58830516477995) (lf 1130534359360454692) (lf 58830516477995) (lf 58830516477995)) (lf 3457383))) (node (node (node (lf 872488965) (lf 16644137080) (lf 872488965) (lf 872488965)) (node (lf 126455515504802) (lf 900814488306401324) (lf 126455515504802) (lf 126455515504802)) (node (lf 22549241928) (lf 138000521404464) (lf 22549241928) (lf 22549241928)) (node (lf 2039929) (lf 1103512765085892696) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 1116998268757737524) (lf 1466419) (lf 1466419)) (node (lf 12765570287955624935450) (lf 1103500665357533196) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195163) (lf 855785095276511268) (lf 3195163) (lf 3195163))) (node (node (lf 14564139159) (lf 8633977032190565351452) (lf 14564139159) (lf 14564139159)) (node (lf 106115691372703) (lf 1117015865104990262) (lf 106115691372703) (lf 106115691372703)) (node (lf 107598678076773038304034852) (lf 1130496975293464602) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440961)) (node (node (lf 14966579351) (lf 15704342586) (lf 14966579351) (lf 14966579351)) (node (lf 13826064578) (lf 1026943873228505152) (lf 13826064578) (lf 13826064578)) (node (lf 1957999) (lf 1103512761730449446) (lf 1957999) (lf 1957999)) (lf 3408249))) (node (node (node (lf 13221601413) (lf 119852807651339) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1008916279237083180) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 1103472077786349576) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007229) (lf 5903624713299868942348) (lf 2007229) (lf 2007229))) (node (node (lf 5570224147) (lf 7379472334386467536924) (lf 5570224147) (lf 5570224147)) (node (lf 34638307680279) (lf 126450683002932) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376087631) (lf 134702523645972) (lf 6376087631) (lf 6376087631)) (lf 3178789)) (node (node (lf 972878685320413320) (lf 8634058096983858167836) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691323553) (lf 1053952271081603130) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 1103475377931894816) (lf 131407277777063) (lf 131407277777063)) (lf 3293521)) (node (node (lf 15100813469) (lf 126457259802696) (lf 15100813469) (lf 15100813469)) (node (lf 14564270277) (lf 1008926176720928840) (lf 14564270277) (lf 14564270277)) (node (lf 15973810352) (lf 134701986218032) (lf 15973810352) (lf 15973810352)) (lf 3383707))) (node (node (node (lf 106507) (lf 15033524282) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 1035951071141085228) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098997070629994644) (lf 134699301863432) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293443) (lf 6125012663782550487052) (lf 3293443) (lf 3293443))) (node (node (lf 46732801122323) (lf 1116978477548339228) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669463) (lf 123157516599350) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101264032) (lf 1130488178931875862) (lf 15101264032) (lf 15101264032)) (lf 3391789)) (node (node (lf 981870491076804746) (lf 128654404042796) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235326147) (lf 1035947767908483130) (lf 15235326147) (lf 15235326147)) (node (lf 128108608659657) (lf 1130496975964553252) (lf 128108608659657) (lf 128108608659657)) (lf 3293533)) (node (node (lf 11476967587) (lf 15034171482) (lf 11476967587) (lf 11476967587)) (node (lf 12175328519692063694858) (lf 1117009263874195540) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2023635) (lf 134705745166440) (lf 2023635) (lf 2023635)) (lf 981870486713761803)))) (node (node (node (node (lf 1138821) (lf 14630469643) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 123156845461548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1035951074228093018) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 1103500669518282826) (lf 8121147479) (lf 8121147479))) (node (node (lf 11611119757) (lf 136347495612427) (lf 11611119757) (lf 11611119757)) (node (lf 167130062790700) (lf 116553870164020) (lf 167130062790700) (lf 167130062790700)) (node (lf 16711950553) (lf 1130494775330652172) (lf 16711950553) (lf 16711950553)) (node (lf 3211535) (lf 6051252713483388846100) (lf 3211535) (lf 3211535))) (node (node (lf 12282159251) (lf 7822284264148849655836) (lf 12282159251) (lf 12282159251)) (node (lf 1414162721943142426) (lf 1008922876978036790) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139264549) (lf 1103503964563554326) (lf 57731139264549) (lf 57731139264549)) (lf 3522871)) (node (node (lf 846764701413228692) (lf 125356540198966) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13490495621) (lf 8412670166292385923136) (lf 13490495621) (lf 13490495621)) (node (lf 13355929156955920744490) (lf 134702523793446) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 94561892663307) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 1026915279751823404) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 138003608412254) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988130267224) (lf 5460866824533992112136) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10805715085) (lf 116558702215196) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 123158724673588) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 1103464382010146836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 104465953325118) (lf 3375389) (lf 3375389))) (node (node (lf 12416360585) (lf 8412670146501176623132) (lf 12416360585) (lf 12416360585)) (node (lf 105565935485086) (lf 954868679756480570) (lf 105565935485086) (lf 105565935485086)) (node (lf 9003056068993060733092) (lf 1103486372645683226) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195205)) (node (node (lf 158333969637404) (lf 12885606464) (lf 158333969637404) (lf 158333969637404)) (node (lf 15436726466) (lf 8634103152771341254720) (lf 15436726466) (lf 15436726466)) (node (lf 7449927759) (lf 138001058709546) (lf 7449927759) (lf 7449927759)) (lf 3506553))) (node (node (node (lf 73735) (lf 100059450884107) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1008922876306948140) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 1103475376321282056) (lf 48933972254741) (lf 48933972254741)) (node (lf 210014640652350) (lf 6493920523659648335884) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10403094675) (lf 1008900885000323100) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161687) (lf 1035947767908483124) (lf 65425170161687) (lf 65425170161687)) (node (lf 123710025195679) (lf 1103492969312894996) (lf 123710025195679) (lf 123710025195679)) (lf 3162407)) (node (node (lf 50031738707987) (lf 8634103132980131954716) (lf 50031738707987) (lf 50031738707987)) (node (lf 869299194305118384) (lf 123159530078266) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007335) (lf 138001058627616) (lf 15504007335) (lf 15504007335)) (lf 3424597)) (node (node (lf 12953329809) (lf 119860995244116) (lf 12953329809) (lf 12953329809)) (node (lf 14564270217) (lf 1026943873765376072) (lf 14564270217) (lf 14564270217)) (node (lf 974899) (lf 1130525564072607792) (lf 974899) (lf 974899)) (lf 3506559))) (node (node (node (lf 1155211) (lf 128652189450298) (lf 1155211) (lf 1155211)) (node (lf 846773498580123812) (lf 8634103141776224976940) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12618104422856315822162) (lf 1103503963624030216) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3449251) (lf 8191048000041778364428) (lf 3449251) (lf 3449251))) (node (node (lf 10182981046450943836164) (lf 819740899860201500) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 1116992771199549494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778806339) (lf 1130493676490096662) (lf 6778806339) (lf 6778806339)) (lf 3178801)) (node (node (lf 18143888236557) (lf 12885426228) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 128657893703738) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 1103486373316771876) (lf 16712016101) (lf 16712016101)) (lf 3318163)) (node (node (lf 12013854883) (lf 15302656100) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 1035951073825439828) (lf 14698504387) (lf 14698504387)) (node (lf 2056371) (lf 1130511271360757822) (lf 2056371) (lf 2056371)) (lf 1053928081825431563))))) (node (node (node (node (node (lf 155653) (lf 425995) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 128658162139236) (lf 1351717) (lf 1351717)) (node (lf 13624713357) (lf 9150639019429028773972) (lf 13624713357) (lf 13624713357)) (node (lf 2007157) (lf 1130522266477199422) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997285959254020) (lf 1026926274868150279) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702699) (lf 100059450884148) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 1130534357481406472) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 7453232280287582666764) (lf 3211529) (lf 3211529))) (node (node (lf 14295474325) (lf 8633895967397272535068) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 1008911881861595190) (lf 12953526455) (lf 12953526455)) (node (lf 15772459235) (lf 1130500273559961622) (lf 15772459235) (lf 15772459235)) (lf 3326257)) (node (node (lf 51129505521685) (lf 1835060) (lf 51129505521685) (lf 51129505521685)) (node (lf 55531042054213) (lf 1117019159478976570) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 134701180911652) (lf 1925227) (lf 1925227)) (lf 3424613))) (node (node (node (lf 1335435) (lf 15301959780) (lf 1335435) (lf 1335435)) (node (lf 1324087979878400006) (lf 7822239236948668891180) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1827023) (lf 1053967672163516516) (lf 1827023) (lf 1827023)) (node (lf 7986798679) (lf 134704670638160) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 128657893703691) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 900825483422728244) (lf 11879702701) (lf 11879702701)) (node (lf 52233044189211) (lf 138001058463756) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195157) (lf 6125039693076896153626) (lf 3195157) (lf 3195157))) (node (node (lf 10134659209) (lf 8486367050803601473564) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 1026920777310191670) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1103469879971020826) (lf 57731139018789) (lf 57731139018789)) (lf 3506491)) (node (node (lf 10805829783) (lf 13422362682) (lf 10805829783) (lf 10805829783)) (node (lf 15369543813) (lf 123158187917376) (lf 15369543813) (lf 15369543813)) (node (lf 1126030764498763946) (lf 134701315129382) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3391859))) (node (node (node (lf 4630814725) (lf 1026915282369413164) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 864785692227010604) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14295916739) (lf 1130484879457419272) (lf 14295916739) (lf 14295916739)) (node (lf 1121530463204868280) (lf 5903651732698609958920) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 792721505079361672) (lf 126454307012636) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 29140480991253) (lf 123159530078260) (lf 29140480991253) (lf 29140480991253)) (node (lf 1126020317460381850) (lf 1103472078591655956) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522845) (lf 130854232637520) (lf 3522845) (lf 3522845))) (node (node (lf 14564139169) (lf 1026906483659030556) (lf 14564139169) (lf 14564139169)) (node (lf 175926223028272) (lf 1035933474257109050) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365607) (lf 1103500666297057306) (lf 61029808365607) (lf 61029808365607)) (lf 3260747)) (node (node (lf 106113677910173) (lf 128655746220096) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333745221) (lf 8412670170690432434248) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911055) (lf 1103500667370799146) (lf 16040911055) (lf 16040911055)) (lf 3391869))) (node (node (node (lf 1188989884648439812) (lf 116553870163979) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11068532859376786292748) (lf 123156845740076) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726248130400518164) (lf 138001058430984) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3187075) (lf 666609716033650700) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 85765799706652) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 1117018059967332404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123160269275294) (lf 1103503964429336596) (lf 123160269275294) (lf 123160269275294)) (lf 3326247)) (node (node (lf 87421711769747) (lf 109962706092076) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 119852807929914) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1103500666699710496) (lf 1908841) (lf 1908841)) (lf 3408215)) (node (node (lf 1335331) (lf 136353669906516) (lf 1335331) (lf 1335331)) (node (lf 128107668906121) (lf 9150620998433449492552) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023669) (lf 134703731900490) (lf 2023669) (lf 2023669)) (lf 819740897712504839)))) (node (node (node (node (lf 548871) (lf 12885426187) (lf 548871) (lf 548871)) (node (lf 55528894275589) (lf 136355146301546) (lf 55528894275589) (lf 55528894275589)) (node (lf 13557596300) (lf 125359358771286) (lf 13557596300) (lf 13557596300)) (node (lf 958517) (lf 1130514570298343492) (lf 958517) (lf 958517))) (node (node (lf 9731940485) (lf 1117002666804314119) (lf 9731940485) (lf 9731940485)) (node (lf 11745452199) (lf 100061329932340) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930389) (lf 1130485979237498892) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 7453340366678639755276) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 981870486714007580) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 7822320307239519846454) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 1130507970141470742) (lf 15504007363) (lf 15504007363)) (lf 3473717)) (node (node (lf 88521223397525) (lf 16643981364) (lf 88521223397525) (lf 88521223397525)) (node (lf 13490495683) (lf 1008916280579260480) (lf 13490495683) (lf 13490495683)) (node (lf 59930564976683) (lf 1130525563267301412) (lf 59930564976683) (lf 59930564976683)) (lf 3359079))) (node (node (node (lf 1597603) (lf 15704342539) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 8633895976193365557292) (lf 127005875298467) (lf 127005875298467)) (node (lf 184723389923400) (lf 137998776573974) (lf 184723389923400) (lf 184723389923400)) (node (lf 16712130743) (lf 138004682096720) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 1117021358502264843) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 123158187737140) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 1130514566540247052) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 8191210137324945391642) (lf 3277079) (lf 3277079))) (node (node (lf 14563942551) (lf 8043681221830785957916) (lf 14563942551) (lf 14563942551)) (node (lf 4228341815) (lf 1026943872557416502) (lf 4228341815) (lf 4228341815)) (node (lf 107598382910851810972958756) (lf 1103473178505953306) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3350935)) (node (node (lf 12819095707) (lf 1835066) (lf 12819095707) (lf 12819095707)) (node (lf 15503794371) (lf 8412697187890150195264) (lf 15503794371) (lf 15503794371)) (node (lf 7315742821) (lf 1103503965637296166) (lf 7315742821) (lf 7315742821)) (lf 3539315))) (node (node (node (lf 13221568645) (lf 105557411659787) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981860438154) (lf 8633941012189639344172) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 981901281160872082) (lf 1130488177992351752) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 893021) (lf 999900281473581064) (lf 893021) (lf 893021))) (node (node (lf 5570207763) (lf 6715389547731715719196) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460461588500) (lf 119852807929908) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1567303803656110108) (lf 1103475377126588436) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3277089)) (node (node (lf 972878685320429716) (lf 1008926173768138780) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691421857) (lf 981894675969933370) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257891) (lf 1103472079396962336) (lf 15638257891) (lf 15638257891)) (lf 3211601)) (node (node (lf 123708011454623) (lf 119860189937736) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933703852041) (lf 1026930672914841672) (lf 48933703852041) (lf 48933703852041)) (node (lf 1949928) (lf 1130507971886301232) (lf 1949928) (lf 1949928)) (lf 3506557))) (node (node (node (lf 13490069641) (lf 119856096297018) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 8412697176895033917484) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098997070630109332) (lf 1130511267736879112) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3252619) (lf 8781316788803793485836) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 981870486713958428) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 954863182198292534) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709958062240) (lf 1103512760522489876) (lf 123709958062240) (lf 123709958062240)) (lf 3260715)) (node (node (lf 711654513434574986) (lf 15033794604) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1614019) (lf 136347495612474) (lf 1614019) (lf 1614019)) (node (lf 66527500738633) (lf 1130534359092019232) (lf 66527500738633) (lf 66527500738633)) (lf 3490139)) (node (node (lf 3422871587) (lf 15435874390) (lf 3422871587) (lf 3422871587)) (node (lf 58829979607107) (lf 1026937269984608340) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 134704671424600) (lf 2007219) (lf 2007219)) (lf 85767678558219)))) (node (node (node (node (lf 548883) (lf 14227767307) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 954857684640104492) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 1053967664244621398) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 1103509465208782916) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 1117009263874179083) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 1035927976698888244) (lf 16040452263) (lf 16040452263)) (node (lf 16711885013) (lf 1130491476795719692) (lf 16711885013) (lf 16711885013)) (node (lf 3260685) (lf 6051225691885624573972) (lf 3260685) (lf 3260685))) (node (node (lf 1252047979033059334) (lf 1053928081825677340) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1414164371814629418) (lf 9150485880549023481910) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 134700241387542) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 88521223348365) (lf 116560447045686) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182403) (lf 954868679890862144) (lf 125908377182403) (lf 125908377182403)) (node (lf 13355938164705535475786) (lf 1103475378334548006) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391851))) (node (node (node (lf 1409359877) (lf 94561490010123) (lf 1409359877) (lf 1409359877)) (node (lf 126456052433063) (lf 954857684640153644) (lf 126456052433063) (lf 126456052433063)) (node (lf 1728595) (lf 138001460928574) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 1130534362850115672) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695919) (lf 10469457948) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 954873077803057204) (lf 3691421747) (lf 3691421747)) (node (lf 12765561280206010400794) (lf 1103503963892465676) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244315) (lf 909828290805055524) (lf 3244315) (lf 3244315))) (node (node (lf 10805747849) (lf 9150485866255372320796) (lf 10805747849) (lf 10805747849)) (node (lf 864796144030826654) (lf 8486529194683838267446) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108474179749) (lf 1130500273828397082) (lf 128108474179749) (lf 128108474179749)) (lf 3522881)) (node (node (lf 14966841503) (lf 16643981370) (lf 14966841503) (lf 14966841503)) (node (lf 126457663258818) (lf 1035951072483262528) (lf 126457663258818) (lf 126457663258818)) (node (lf 7449960551) (lf 1130534359494672422) (lf 7449960551) (lf 7449960551)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 125351036878855) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 8412616112101741101100) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995624981) (lf 1130493675550572552) (lf 51132995624981) (lf 51132995624981)) (node (lf 16779215036) (lf 6051198665889813790732) (lf 16779215036) (lf 16779215036))) (node (node (lf 3422773267) (lf 7822194192156302082076) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 136347495612468) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376054863) (lf 1103486372243030036) (lf 6376054863) (lf 6376054863)) (lf 3195173)) (node (node (lf 1269787) (lf 1026943870812586012) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 1117002666804314170) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577798375) (lf 1130496975696117792) (lf 16577798375) (lf 16577798375)) (lf 3342673)) (node (node (lf 106113677893777) (lf 128656283091016) (lf 106113677893777) (lf 106113677893777)) (node (lf 15638012101) (lf 8412697192288196706376) (lf 15638012101) (lf 15638012101)) (node (lf 1900720) (lf 138000521101360) (lf 1900720) (lf 1900720)) (lf 3408255))) (node (node (node (lf 221195) (lf 125351036928011) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 1053965469650599980) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 137997836746760) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 828747003226963980) (lf 3318163) (lf 3318163))) (node (node (lf 46731190509573) (lf 819740897981153308) (lf 46731190509573) (lf 46731190509573)) (node (lf 100617327796375) (lf 1026920777309962294) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859683) (lf 1103469879702585366) (lf 1859683) (lf 1859683)) (lf 3440941)) (node (node (lf 981871590588432522) (lf 136350985551916) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1663171) (lf 1053962166686400570) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 1130500274499485732) (lf 16712016103) (lf 16712016103)) (lf 3342685)) (node (node (lf 12013838499) (lf 125358956118106) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 1008926177526235220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 138004280049768) (lf 2023603) (lf 2023603)) (lf 123155771523079)))) (node (node (node (node (lf 1204357) (lf 1835015) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 1026915279751774252) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 1053965472737607770) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 1130522267282505802) (lf 8121147447) (lf 8121147447))) (node (node (lf 6346382602072256233604) (lf 123159932780555) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 20401496108) (lf 119852807700532) (lf 20401496108) (lf 20401496108)) (node (lf 16711885001) (lf 1103475376589717516) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 6125039689778361270292) (lf 3244303) (lf 3244303))) (node (node (lf 12282224791) (lf 864776896133988380) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 8412670160794827784246) (lf 12953559213) (lf 12953559213)) (node (lf 59930162520133) (lf 1130525562327777302) (lf 59930162520133) (lf 59930162520133)) (lf 3359035)) (node (node (lf 846764701413228684) (lf 126456051843126) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125908377215173) (lf 8486457142587358347328) (lf 125908377215173) (lf 125908377215173)) (node (lf 13355938164155175485482) (lf 138001058676774) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3309935))) (node (node (node (lf 2483134469) (lf 864785690750451723) (lf 2483134469) (lf 2483134469)) (node (lf 58827831861283) (lf 1053936877918699564) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107619411) (lf 138004682154094) (lf 6107619411) (lf 6107619411)) (node (lf 136904835801273) (lf 5682227753418909384712) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456909) (lf 10469687324) (lf 11879456909) (lf 11879456909)) (node (lf 3959840803) (lf 1026930672914726964) (lf 3959840803) (lf 3959840803)) (node (lf 120410684874907) (lf 1130485979774369812) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391773) (lf 107764488208452) (lf 3391773) (lf 3391773))) (node (node (lf 14563844233) (lf 8486457122796149047324) (lf 14563844233) (lf 14563844233)) (node (lf 864796144030826654) (lf 105558888153146) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1099004218327990436) (lf 1130507970409906202) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227973)) (node (node (lf 19327623196) (lf 119859653066816) (lf 19327623196) (lf 19327623196)) (node (lf 1646665) (lf 8634112159970596012096) (lf 1646665) (lf 1646665)) (node (lf 1648378493627318350) (lf 1130507971483648042) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3539321))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 188423) (lf 188423)) (node (lf 59926403964965) (lf 8412670155297269645356) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995510293) (lf 1130496974085505032) (lf 51132995510293) (lf 51132995510293)) (node (lf 210014640521278) (lf 828743704692031500) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013707411) (lf 8412490002516081475612) (lf 12013707411) (lf 12013707411)) (node (lf 11437260579116744491030) (lf 1117012562409111604) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123160269373646) (lf 1130514567077117972) (lf 123160269373646) (lf 123160269373646)) (lf 3211559)) (node (node (lf 10404224881745549475850) (lf 11543150636) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 869299194305118368) (lf 1026937269984591930) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577847527) (lf 1103486373048336416) (lf 16577847527) (lf 16577847527)) (lf 3473749)) (node (node (lf 15100813457) (lf 15034122324) (lf 15100813457) (lf 15100813457)) (node (lf 15638012041) (lf 1035951073020133448) (lf 15638012041) (lf 15638012041)) (node (lf 811091) (lf 1130534360165761072) (lf 811091) (lf 811091)) (lf 3539327))) (node (node (node (lf 1269899) (lf 136347495383051) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 9150611975841031946284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104419557713788950) (lf 1130525561388253192) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3514795) (lf 8781343810401557757964) (lf 3514795) (lf 3514795))) (node (node (lf 10537312403) (lf 8043600157037493141532) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 7379562420672666271798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 1103473178237517846) (lf 7181492323) (lf 7181492323)) (lf 3211569)) (node (node (lf 51129505521691) (lf 13422362676) (lf 51129505521691) (lf 51129505521691)) (node (lf 1613893) (lf 136354475212858) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 1130507971080994852) (lf 15638241481) (lf 15638241481)) (lf 3342687)) (node (node (lf 15235080355) (lf 15436873830) (lf 15235080355) (lf 15235080355)) (node (lf 15772246211) (lf 1117015867118256212) (lf 15772246211) (lf 15772246211)) (node (lf 1859795) (lf 1103492972131467326) (lf 1859795) (lf 1859795)) (lf 1116978477548142603))))) (node (node (node (node (node (lf 286725) (lf 12214255627) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 136354743648356) (lf 55528894275619) (lf 55528894275619)) (node (lf 1654980) (lf 123159932780630) (lf 1654980) (lf 1654980)) (node (lf 991349) (lf 1130525565012131902) (lf 991349) (lf 991349))) (node (node (lf 1206980094170578948) (lf 1026926277485690944) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879702695) (lf 864791188308672564) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882121) (lf 1103463281961631756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 7453250294686092181516) (lf 3227913) (lf 3227913))) (node (node (lf 14295408773) (lf 864776894657544220) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 8412580088802280210486) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 134702523662358) (lf 15369789635) (lf 15369789635)) (lf 3375413)) (node (node (lf 10477894764999764770828) (lf 15301640244) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 55531042021381) (lf 7822320312737077985344) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030211084331) (lf 137999715794980) (lf 61030211084331) (lf 61030211084331)) (lf 3457381))) (node (node (node (lf 1597579) (lf 15435874311) (lf 1597579) (lf 1597579)) (node (lf 1324114368157466630) (lf 819749695953223724) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1958095) (lf 1117018066946818148) (lf 1958095) (lf 1958095)) (node (lf 7986798647) (lf 134705073340496) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 136354475212811) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 954868679756480564) (lf 12953460911) (lf 12953460911)) (node (lf 51133398212635) (lf 1103486371706159116) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162391) (lf 828750302701420570) (lf 3162391) (lf 3162391))) (node (node (lf 12416376981) (lf 8633941003393546321948) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244535) (lf 1116992771199778870) (lf 35738356244535) (lf 35738356244535)) (node (lf 59930162274341) (lf 1130491477735243802) (lf 59930162274341) (lf 59930162274341)) (lf 3522875)) (node (node (lf 12819112095) (lf 14227767354) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 1026926274868330560) (lf 125908377182341) (lf 125908377182341)) (node (lf 1126030764498567338) (lf 137999850012710) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3424627))) (node (node (node (lf 9463472261) (lf 1053936877918584839) (lf 9463472261) (lf 9463472261)) (node (lf 129204361732267) (lf 8043645201829859950636) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916691) (lf 1103464381204840456) (lf 14295916691) (lf 14295916691)) (node (lf 2056427) (lf 882806691161735176) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 128653330300956) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 1026937269984591924) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869909) (lf 1130493676355878932) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 1044953873154637912) (lf 3178785) (lf 3178785))) (node (node (lf 14564139145) (lf 1035913683047989276) (lf 14564139145) (lf 14564139145)) (node (lf 175926223028256) (lf 1053947873035026490) (lf 175926223028256) (lf 175926223028256)) (node (lf 65428391780391) (lf 1130525562596212762) (lf 65428391780391) (lf 65428391780391)) (lf 3293515)) (node (node (lf 123705863954589) (lf 136352327729216) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166948361) (lf 8634031099575349706824) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 1130525563669954602) (lf 16040911023) (lf 16040911023)) (lf 3416479))) (node (node (node (lf 1188989884648439812) (lf 5771837447) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11068532857727317475340) (lf 1026915279752052780) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307530437) (lf 1103486371437723656) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195139) (lf 7969660049559096819724) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 864776894657495068) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1117021358502264884) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610177917086) (lf 1130525562193559572) (lf 122610177917086) (lf 122610177917086)) (lf 3162411)) (node (node (lf 120407194837147) (lf 116559775957036) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 15033090106) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 1130522264463933472) (lf 66527500755045) (lf 66527500755045)) (lf 3359067)) (node (node (lf 2617548835) (lf 14630469718) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874296242312) (lf 9150639012831959007304) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2056437) (lf 138002266783818) (lf 2056437) (lf 2056437)) (lf 85765799510027)))) (node (node (node (node (lf 155659) (lf 12886040640) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 819749693805723692) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1605772) (lf 128657893703766) (lf 1605772) (lf 1605772)) (node (lf 2040053) (lf 134703328395332) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 1117002666804314123) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 981884780365135924) (lf 12819226795) (lf 12819226795)) (node (lf 15101272277) (lf 1103466580496564236) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 7969903243938975268876) (lf 3178765) (lf 3178765))) (node (node (lf 1252030384766599174) (lf 123155771768860) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 34638576115755) (lf 900819986804178998) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007331) (lf 1103489670912180246) (lf 15504007331) (lf 15504007331)) (lf 3506485)) (node (node (lf 88521223397517) (lf 12214288438) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111478853827) (lf 8412616123096857378880) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076801067) (lf 1103509463061299236) (lf 61030076801067) (lf 61030076801067)) (lf 3408231))) (node (node (node (lf 873787397950750852) (lf 15704612970) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 127005875364007) (lf 9150404810258172526636) (lf 127005875364007) (lf 127005875364007)) (node (lf 22549241934) (lf 137999716098084) (lf 22549241934) (lf 22549241934)) (node (lf 16577781943) (lf 1103503968992739416) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 94568469331996) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 1026926274868150324) (lf 12953460881) (lf 12953460881)) (node (lf 12765570287955625001034) (lf 134699570298892) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293463) (lf 101165807829024) (lf 3293463) (lf 3293463))) (node (node (lf 12416376969) (lf 1008916278163341340) (lf 12416376969) (lf 12416376969)) (node (lf 1432179870104240182) (lf 1035951071812173878) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 107598678058756990325784612) (lf 1130494776270176282) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375425)) (node (node (lf 14966579355) (lf 15301640250) (lf 14966579355) (lf 14966579355)) (node (lf 15503843529) (lf 8486484164185122619456) (lf 15503843529) (lf 15503843529)) (node (lf 7315742765) (lf 1130525563401519142) (lf 7315742765) (lf 7315742765)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 116553870114827) (lf 10000375941) (lf 10000375941)) (node (lf 1053936882281627786) (lf 9150449846254446313516) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1744981) (lf 1103469878763061256) (lf 1744981) (lf 1744981)) (node (lf 208914994790492) (lf 5534689831825006821388) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1812127763) (lf 774704901707366428) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 15033090100) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1130496974890811412) (lf 1826911) (lf 1826911)) (lf 3293473)) (node (node (lf 972878684649324680) (lf 8412697168098940895260) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691389105) (lf 123158724673594) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 1130493677161185312) (lf 128108608643239) (lf 128108608643239)) (lf 3244369)) (node (node (lf 10805813393) (lf 15034024008) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874249) (lf 1053952271081717832) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973810352) (lf 1103492971191943216) (lf 15973810352) (lf 15973810352)) (lf 3539325))) (node (node (node (lf 109960827576452) (lf 15032860679) (lf 109960827576452) (lf 109960827576452)) (node (lf 95119232770189) (lf 8634058105779951190060) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 1103492968507588616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260675) (lf 7453160222693544607756) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465171) (lf 123155771719708) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 100061329965110) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101313184) (lf 1130534358286712852) (lf 15101313184) (lf 15101313184)) (lf 3309867)) (node (node (lf 8043492070650799079562) (lf 125355869110316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 123159932780602) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 1130494776941264932) (lf 15638257893) (lf 15638257893)) (lf 3539291)) (node (node (lf 3422904355) (lf 15704342614) (lf 3422904355) (lf 3422904355)) (node (lf 12175256455500754599946) (lf 1035944469373567060) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056439) (lf 134705074077790) (lf 2056439) (lf 2056439)) (lf 85771235803164)))) (node (node (node (node (lf 548899) (lf 704519) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 94563771777068) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 1117021358502264918) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 134703731048522) (lf 991351) (lf 991351))) (node (node (lf 10537246853) (lf 15033090059) (lf 10537246853) (lf 10537246853)) (node (lf 16040583343) (lf 105557411708980) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930377) (lf 1103472078054785036) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 6125012668180596998164) (lf 3293453) (lf 3293453))) (node (node (lf 10256777044238822162438) (lf 1116978477548388380) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629402) (lf 954863182332723254) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 59930430972003) (lf 137998776270870) (lf 59930430972003) (lf 59930430972003)) (lf 3424567)) (node (node (lf 103914654638221) (lf 119858981978166) (lf 103914654638221) (lf 103914654638221)) (node (lf 14295834821) (lf 8043735284817523802176) (lf 14295834821) (lf 14295834821)) (node (lf 13355938164705535475754) (lf 1130496976098770982) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 819749693805658123) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652258) (lf 981879282807029804) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5839167571) (lf 138001863581764) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583272) (lf 1130531064717836382) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 927837191354318986) (lf 105563585773596) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959857203) (lf 109956934729780) (lf 3959857203) (lf 3959857203)) (node (lf 12765570287405265141786) (lf 1130525561656688652) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 101166076264484) (lf 3277083) (lf 3277083))) (node (node (lf 12416458901) (lf 954848888681562140) (lf 12416458901) (lf 12416458901)) (node (lf 105565935550638) (lf 8634103147273783115830) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099005867797004484) (lf 134702523695130) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 109964048269376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15436677314) (lf 1053965470992777280) (lf 15436677314) (lf 15436677314)) (node (lf 61030076833871) (lf 1130500274902138922) (lf 61030076833871) (lf 61030076833871)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 125351036878859) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 9150485875051465343020) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 1103473177297993736) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449862207) (lf 6124985642184786214924) (lf 7449862207) (lf 7449862207))) (node (node (lf 5570256915) (lf 774704903586414620) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 123159932780596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576312102422495310) (lf 1130507970007253012) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3227941)) (node (node (lf 50029725442067) (lf 1035951070067343388) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115557105825) (lf 116554004594746) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638257831) (lf 1130500274231050272) (lf 15638257831) (lf 15638257831)) (lf 3375445)) (node (node (lf 123705863938193) (lf 136352864600136) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490495625) (lf 8634058121173113978952) (lf 13490495625) (lf 13490495625)) (node (lf 974947) (lf 1103500667773452336) (lf 974947) (lf 974947)) (lf 3441023))) (node (node (node (lf 352267) (lf 128649974464519) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 1117015864433901612) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641470487) (lf 1103500665089097736) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326211) (lf 7010456379322219577356) (lf 3326211) (lf 3326211))) (node (node (lf 46732801187861) (lf 7084369465202851627036) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 1035927976698921014) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 1130491477466808342) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 1286173) (lf 12214255668) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 125359358771258) (lf 1728707) (lf 1728707)) (node (lf 15638257865) (lf 134702523777060) (lf 15638257865) (lf 15638257865)) (lf 3244383)) (node (node (lf 15235063971) (lf 128657491050586) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 8412697198885266473044) (lf 14698537163) (lf 14698537163)) (node (lf 2056419) (lf 134706147819630) (lf 2056419) (lf 2056419)) (lf 123155771523083)))) (node (node (node (node (lf 1335429) (lf 1835019) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 1035922479140732972) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695947) (lf 1117015867520909402) (lf 1695947) (lf 1695947)) (node (lf 974951) (lf 1130525565817438282) (lf 974951) (lf 974951))) (node (node (lf 647179) (lf 123159933182042) (lf 647179) (lf 647179)) (node (lf 167130062790700) (lf 15032860724) (lf 167130062790700) (lf 167130062790700)) (node (lf 1117015867454554312) (lf 1130496974353940492) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260687) (lf 828750302298767380) (lf 3260687) (lf 3260687))) (node (node (lf 100615985488019) (lf 8043645193033766928412) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 8486457137089800208438) (lf 12953559197) (lf 12953559197)) (node (lf 59930162520101) (lf 1103509462121775126) (lf 59930162520101) (lf 59930162520101)) (lf 3391803)) (node (node (lf 846763051944411276) (lf 128655075131446) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111478853765) (lf 8634031095177303195712) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407411765419) (lf 1130507971215212582) (lf 131407411765419) (lf 131407411765419)) (lf 3342703))) (node (node (node (lf 4630618117) (lf 94563771711499) (lf 4630618117) (lf 4630618117)) (node (lf 10994520700901422022666) (lf 1116987273641410604) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5839151171) (lf 1103458883646619656) (lf 5839151171) (lf 5839151171)) (node (lf 1121531563521933528) (lf 5903588682303826657288) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805715081) (lf 119857237147676) (lf 10805715081) (lf 10805715081)) (node (lf 3959840787) (lf 1117002666804314164) (lf 3959840787) (lf 3959840787)) (node (lf 1126021967331868874) (lf 1103466581033435156) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3440925) (lf 972885284000301124) (lf 3440925) (lf 3440925))) (node (node (lf 14564139157) (lf 9150539909450900865052) (lf 14564139157) (lf 14564139157)) (node (lf 105015575691422) (lf 981890277923356730) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099005867796758692) (lf 1103489671180615706) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3457353)) (node (node (lf 158333969637404) (lf 15033958464) (lf 158333969637404) (lf 158333969637404)) (node (lf 48933703852101) (lf 9150620994035402981440) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943847) (lf 1130511270018580522) (lf 16040943847) (lf 16040943847)) (lf 3187075))) (node (node (node (lf 319495) (lf 105557411708939) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 8486457131592242069548) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 1103478674856214536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 210014103650366) (lf 7010429357724455305228) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14161191059) (lf 8633850931400998748188) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 125359358771252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 134700107169812) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227943)) (node (node (lf 10404368996933625331722) (lf 100067101294636) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 869299194305052832) (lf 1035944469373550650) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040911015) (lf 1130507970812559392) (lf 16040911015) (lf 16040911015)) (lf 3490133)) (node (node (lf 15101075617) (lf 125358553464916) (lf 15101075617) (lf 15101075617)) (node (lf 128107668906181) (lf 1053965471529648200) (lf 128107668906181) (lf 128107668906181)) (node (lf 811059) (lf 134702926594110) (lf 811059) (lf 811059)) (lf 10469212167))) (node (node (node (lf 1400971) (lf 954868679756480523) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 8634112148975479734316) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12618104422856248672278) (lf 1103509461182251016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 6051252709085342334988) (lf 3547567) (lf 3547567))) (node (node (lf 14295408787) (lf 1008906382558543900) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 7822284278442500816950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913024067) (lf 1130494776001740822) (lf 6913024067) (lf 6913024067)) (lf 3244337)) (node (node (lf 15944730714125) (lf 14227767348) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734143692867) (lf 1053967664244621370) (lf 46734143692867) (lf 46734143692867)) (node (lf 136904835899593) (lf 1103489671851704356) (lf 136904835899593) (lf 136904835899593)) (lf 3514795)) (node (node (lf 12013887651) (lf 15705309290) (lf 12013887651) (lf 12013887651)) (node (lf 15772377291) (lf 8486529211176512684116) (lf 15772377291) (lf 15772377291)) (node (lf 1859763) (lf 1130514569895690302) (lf 1859763) (lf 1859763)) (lf 11543085063))))) (node (node (node (node (node (lf 548869) (lf 475147) (lf 548869) (lf 548869)) (node (lf 29140078338053) (lf 128658296356966) (lf 29140078338053) (lf 29140078338053)) (node (lf 13557596300) (lf 1026940568519524438) (lf 13557596300) (lf 13557596300)) (node (lf 958565) (lf 1130531062570352702) (lf 958565) (lf 958565))) (node (node (lf 1206988890263601156) (lf 1035933476740448320) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12819243183) (lf 900819985864507444) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 1130484879725854732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 909828289194442764) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670533) (lf 900805692213379100) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 8486367065097252634678) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 138001058545686) (lf 15369789603) (lf 15369789603)) (lf 3391797)) (node (node (lf 10478164982626875817996) (lf 15435874356) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11953868501719538221060) (lf 900825484362317888) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 59930565173323) (lf 1103500666968145956) (lf 59930565173323) (lf 59930565173323)) (lf 3506533))) (node (node (node (lf 1335443) (lf 15435874315) (lf 1335443) (lf 1335443)) (node (lf 1324114369164140550) (lf 1008906383632285740) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16040845519) (lf 1117021365481701482) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 138003608223824) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 136354475368568) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 105558888153140) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909905947) (lf 1130507969470382092) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 909828290133966874) (lf 3211543) (lf 3211543))) (node (node (lf 10805764233) (lf 7822320292945868685340) (lf 10805764233) (lf 10805764233)) (node (lf 4362592315) (lf 1008926175512969270) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280644) (lf 1103472078994309146) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244351)) (node (node (lf 14966595743) (lf 704570) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 1053947873035206720) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1126029114627145898) (lf 1103500667102363686) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3473779))) (node (node (node (lf 10000343173) (lf 1116987273641295879) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498147) (lf 1008911881190506540) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569923) (lf 1130485978969063432) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 101164197216264) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 1035944469373550644) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869853) (lf 1103473178103300116) (lf 6241869853) (lf 6241869853)) (lf 3211553)) (node (node (lf 828750302433935496) (lf 1053928081825906716) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 175926222913568) (lf 954873077803057210) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012188368994) (lf 1130531060154433562) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3342667)) (node (node (lf 12953329823) (lf 116561655005256) (lf 12953329823) (lf 12953329823)) (node (lf 57729259970569) (lf 9150539933640156676168) (lf 57729259970569) (lf 57729259970569)) (node (lf 1076488969238724782) (lf 1130531061228175402) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3441021))) (node (node (node (lf 145140366778374) (lf 5771837451) (lf 145140366778374) (lf 145140366778374)) (node (lf 97318390292645) (lf 1116987273641639980) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 1130507969201946632) (lf 119311307415701) (lf 119311307415701)) (node (lf 3219847) (lf 8191020978444014092300) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 954848888547082268) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 864791188308705334) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025179297) (lf 1103509461987557396) (lf 123710025179297) (lf 123710025179297)) (lf 3195179)) (node (node (lf 120407060603027) (lf 11543429164) (lf 120407060603027) (lf 120407060603027)) (node (lf 5570650179) (lf 125351037157434) (lf 5570650179) (lf 5570650179)) (node (lf 57731273498697) (lf 1130525562998865952) (lf 57731273498697) (lf 57731273498697)) (lf 3391835)) (node (node (lf 2885984291) (lf 1835094) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 981901273039814740) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 16443179088) (lf 2007267) (lf 2007267)) (lf 864776894657298443)))) (node (node (node (node (lf 286731) (lf 13422362631) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 94561892728876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 136354475212886) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 1103500669115629636) (lf 2007269) (lf 2007269))) (node (node (lf 10537279629) (lf 116554004594699) (lf 10537279629) (lf 10537279629)) (node (lf 16040452267) (lf 123157516566580) (lf 16040452267) (lf 16040452267)) (node (lf 136903762026697) (lf 1130488178260787212) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 8191264172823892541452) (lf 3195149) (lf 3195149))) (node (node (lf 1252047976952643590) (lf 1026906483658801180) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 34638576050203) (lf 1008916279908171830) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442819) (lf 1103492969447112726) (lf 15772442819) (lf 15772442819)) (lf 3522869)) (node (node (lf 86322065875085) (lf 105565330604086) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295802051) (lf 8633977051981774651456) (lf 14295802051) (lf 14295802051)) (node (lf 61030076604459) (lf 1103512761596231716) (lf 61030076604459) (lf 61030076604459)) (lf 3424615))) (node (node (node (lf 1089541) (lf 16643981323) (lf 1089541) (lf 1089541)) (node (lf 100067236438178) (lf 864785690750566444) (lf 100067236438178) (lf 100067236438178)) (node (lf 184723389923400) (lf 137999850315814) (lf 184723389923400) (lf 184723389923400)) (node (lf 136356019617974) (lf 1103509466550960216) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1433759) (lf 10469408796) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 1035933474257109044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955625000986) (lf 137998105182220) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326231) (lf 8191210140623480274976) (lf 3326231) (lf 3326231))) (node (node (lf 14563860617) (lf 8412616103305648078876) (lf 14563860617) (lf 14563860617)) (node (lf 106115691372719) (lf 1053965470321688630) (lf 106115691372719) (lf 106115691372719)) (node (lf 107598678076771388835266596) (lf 1103475377529241626) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408193)) (node (node (lf 12819095703) (lf 15435874362) (lf 12819095703) (lf 12819095703)) (node (lf 15503843523) (lf 8634058116775067467840) (lf 15503843523) (lf 15503843523)) (node (lf 7315693613) (lf 1130531060959739942) (lf 7315693613) (lf 7315693613)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 9328836660) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 8043681230626878980140) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972369429) (lf 1130491476527284232) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056381) (lf 5682263784414951669772) (lf 2056381) (lf 2056381))) (node (node (lf 3422740499) (lf 7084324429206577840156) (lf 3422740499) (lf 3422740499)) (node (lf 34638307680295) (lf 125351037157428) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376087639) (lf 1103478675661520916) (lf 6376087639) (lf 6376087639)) (lf 3326241)) (node (node (lf 972878685320429704) (lf 8486484144393913319452) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691389089) (lf 1026930672914726970) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040927463) (lf 1130494776672829472) (lf 16040927463) (lf 16040927463)) (lf 3260753)) (node (node (lf 12953329821) (lf 125357748158536) (lf 12953329821) (lf 12953329821)) (node (lf 12101532535098593321028) (lf 1117002666804428872) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1949872) (lf 1130514568956166192) (lf 1949872) (lf 1949872)) (lf 3359103))) (node (node (node (lf 1138699) (lf 15032860683) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 1026943871886327852) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098995421161226388) (lf 1130514566271811592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3285391) (lf 6051225687487578062860) (lf 3285391) (lf 3285391))) (node (node (lf 46731190509587) (lf 1035913683047710748) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 981884780365168694) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709958062240) (lf 1103466581167652886) (lf 123709958062240) (lf 123709958062240)) (lf 3326251)) (node (node (lf 981871590655615114) (lf 126455380754476) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161584323) (lf 1026940568519524410) (lf 14161584323) (lf 14161584323)) (node (lf 136904835916005) (lf 1103475378200330276) (lf 136904835916005) (lf 136904835916005)) (lf 3178845)) (node (node (lf 11208532131) (lf 16643981398) (lf 11208532131) (lf 11208532131)) (node (lf 12175328513094792527882) (lf 1053958868151484500) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023651) (lf 138003608961118) (lf 2023651) (lf 2023651)) (lf 981870486713761799)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 981879282806980652) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 1026943874973335642) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 138002265931850) (lf 8121147495) (lf 8121147495))) (node (node (lf 11610988677) (lf 128649974693895) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 109955995090996) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 1103473177566429196) (lf 15101272265) (lf 15101272265)) (node (lf 3162383) (lf 828747003763834900) (lf 3162383) (lf 3162383))) (node (node (lf 10671546515) (lf 7379562406379015110684) (lf 10671546515) (lf 10671546515)) (node (lf 1414164371814563866) (lf 8043735279319965663286) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 57731139264581) (lf 1103500666028621846) (lf 57731139264581) (lf 57731139264581)) (lf 3473719)) (node (node (lf 103914386137229) (lf 15033876534) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369576645) (lf 1008922877649125440) (lf 15369576645) (lf 15369576645)) (node (lf 13355938164705535279146) (lf 1130500274633703462) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3539307))) (node (node (node (lf 4630585349) (lf 94561892663303) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 123156845510700) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 138002266234954) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 1130534363252768862) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940489) (lf 109961632350236) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 981894675969933364) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066955) (lf 1130534357749841932) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 101166881570864) (lf 3293467) (lf 3293467))) (node (node (lf 14563942549) (lf 1008922875233206300) (lf 14563942549) (lf 14563942549)) (node (lf 105565935550622) (lf 900825483422728250) (lf 105565935550622) (lf 105565935550622)) (node (lf 1099005867797004452) (lf 138001058578458) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3178821)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (node (lf 15436726472) (lf 1117015865776078912) (lf 15436726472) (lf 15436726472)) (node (lf 7449960527) (lf 134702523826218) (lf 7449960527) (lf 7449960527)) (lf 3473785))) (node (node (node (lf 13221798021) (lf 136347495333899) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416811) (lf 8043735273822407524396) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133264076869) (lf 1130494775062216712) (lf 51133264076869) (lf 51133264076869)) (node (lf 210014640652382) (lf 6272559594774731063308) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10134659219) (lf 8043555121041219354652) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 1026940568519524404) (lf 65425170161703) (lf 65425170161703)) (node (lf 123710025195727) (lf 1103489670777962516) (lf 123710025195727) (lf 123710025195727)) (lf 3309861)) (node (node (lf 50031738724379) (lf 1117015863360159772) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288670369) (lf 981901273039798330) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911075) (lf 134702523744288) (lf 16040911075) (lf 16040911075)) (lf 3391829)) (node (node (lf 123708011454621) (lf 14227783764) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638143177) (lf 9150566955237920948296) (lf 15638143177) (lf 15638143177)) (node (lf 974931) (lf 1130522265537675312) (lf 974931) (lf 974931)) (lf 3473791))) (node (node (node (lf 614411) (lf 128649974464523) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 8486529189186280128556) (lf 103915460010125) (lf 103915460010125)) (node (lf 65427317907479) (lf 1130522262853320712) (lf 65427317907479) (lf 65427317907479)) (node (lf 3416479) (lf 7453178237092054122508) (lf 3416479) (lf 3416479))) (node (node (lf 46732801122309) (lf 7822239228152575868956) (lf 46732801122309) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 1053942375476838454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 1103472078725873686) (lf 7181475939) (lf 7181475939)) (lf 3522861)) (node (node (lf 18143888236565) (lf 475188) (lf 18143888236565) (lf 18143888236565)) (node (lf 1859779) (lf 126458870415418) (lf 1859779) (lf 1859779)) (node (lf 136904835915977) (lf 138001058660388) (lf 136904835915977) (lf 136904835915977)) (lf 3277151)) (node (node (lf 11476983971) (lf 136354072559706) (lf 11476983971) (lf 11476983971)) (node (lf 15772278987) (lf 1026943874570682452) (lf 15772278987) (lf 15772278987)) (node (lf 2056403) (lf 138004682702958) (lf 2056403) (lf 2056403)) (lf 1026906483658555403)))) (node (node (node (node (lf 1597573) (lf 15301640199) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1116987273641361452) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 8634103167064992415834) (lf 14966972619) (lf 14966972619)) (node (lf 974935) (lf 1130531063375659082) (lf 974935) (lf 974935))) (node (node (lf 148439304323078) (lf 1117012562409111563) (lf 148439304323078) (lf 148439304323078)) (node (lf 20401618993) (lf 125351036928052) (lf 20401618993) (lf 20401618993)) (node (lf 1794139) (lf 1130500272888872972) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 101165002522644) (lf 3293455) (lf 3293455))) (node (node (lf 100066162565266) (lf 1008911880116764700) (lf 100066162565266) (lf 100066162565266)) (node (lf 12684992669) (lf 8634031089679745056822) (lf 12684992669) (lf 12684992669)) (node (lf 59930430971973) (lf 1103512760656707606) (lf 59930430971973) (lf 59930430971973)) (lf 3440955)) (node (node (lf 846764701413179532) (lf 136351656640566) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15369674949) (lf 9150539929242110165056) (lf 15369674949) (lf 15369674949)) (node (lf 129207851638955) (lf 1103492970520854566) (lf 129207851638955) (lf 129207851638955)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 981879282806915079) (lf 2483200005) (lf 2483200005)) (node (lf 10994736873683535806474) (lf 7379562415175108132908) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6107586627) (lf 1130480481410842632) (lf 6107586627) (lf 6107586627)) (node (lf 1121531563521933496) (lf 5682263782215928414216) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879456905) (lf 15033663516) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 116554004594740) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 1130488178797658132) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3473693) (lf 118759604551760) (lf 3473693) (lf 3473693))) (node (node (lf 12416458889) (lf 981870486714236956) (lf 12416458889) (lf 12416458889)) (node (lf 1581121) (lf 123158187737146) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1130514567479771162) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 19327877153) (lf 125357211287616) (lf 19327877153) (lf 19327877153)) (node (lf 57729796874309) (lf 8043735289215570313288) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943823) (lf 1130514568553513002) (lf 16040943823) (lf 16040943823)) (lf 3219847))) (node (node (node (lf 1122313) (lf 109955995090955) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 8634031084182186917932) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632852) (lf 1130500272620437512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1720439936224313406) (lf 7231790286609372577804) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10403111059) (lf 9150359765465805717532) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 126458870415412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269373598) (lf 137998642053140) (lf 123160269373598) (lf 123160269373598)) (lf 3260711)) (node (node (lf 10404369013426366930954) (lf 11543199788) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 869299194036617376) (lf 1053958868151468090) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16577781927) (lf 1103489671583268896) (lf 16577781927) (lf 16577781927)) (lf 3539285)) (node (node (lf 123708011454609) (lf 126458065109076) (lf 123708011454609) (lf 123708011454609)) (node (lf 119310502109321) (lf 1117015866312949832) (lf 119310502109321) (lf 119310502109321)) (node (lf 679987) (lf 138001461477438) (lf 679987) (lf 679987)) (lf 10469212171))) (node (node (node (lf 1663115) (lf 105558888153099) (lf 1663115) (lf 1663115)) (node (lf 846771849111306380) (lf 9150620983040286703660) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1777753) (lf 1130531058946473992) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 6125039685380314759180) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670547) (lf 8412535038512355262492) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 864791189785149494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913024035) (lf 1103475377260806166) (lf 6913024035) (lf 6913024035)) (lf 3260721)) (node (node (lf 51129237069845) (lf 704564) (lf 51129237069845) (lf 51129237069845)) (node (lf 55530236715075) (lf 1117018059967332410) (lf 55530236715075) (lf 55530236715075)) (node (lf 16712016073) (lf 1103492970386636836) (lf 16712016073) (lf 16712016073)) (lf 3375461)) (node (node (lf 15235113123) (lf 16644833400) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 8634103163766457532500) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 138001460625470) (lf 1728691) (lf 1728691)) (lf 11543085067))))))
set_option maxRecDepth 524288 in
private def p34914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f463de86d89f6306dc65b823b04e6193c19e833906060d8265bccb704763f347df8d6b00e23f440d981af035638dc6908d4902f2016c7d84fd3821a3eae7d586a49fa308ec7e682871ec20ce27e7c7bf0d613f3632786451f9709f4140807d051a3f1a7e2c23b0c9e191405080a3014a0ce41538fc504fa3f261408fc783e2093a7e2c09104753f0e32386451e113f0620f84e48e87027c7a286968ccf1efc34c400b82ba1ac435a86670cde1a643a1809f00160fb27dfc1a5050e3ef61a88338847708ec6fb4f6d8c9e3db27ddc339016a0cfc2078fb98372027c7dbcf810d893ed63238fb380f605ba7becf7d02f201e465b4fa1867a0a1c1b0423b9f423e9411d8ddb069a0ce47d4c0a3055d3e960d2834f067108ee77d8dc90476094c6c88255196e013c03c8fa10c8e35ac7d48c831f4a05d404d80a314fe05bc16682eb05d235246908db31f3f03340f48f9e9f4b016403a8fa5036638dc7d8cf791f5f027c7d6c6971f57198c36281ba9f4b0ce419f8fa49f53013c03c864f016e085404d8027027206647d3c1ab1eb53e8611d8efb1b92029405582871bb6094c12a8d91196e013c04d81751f420cd419f834f1ad63e960dc86cb0cde1bfc14f4fa19df6372411d82871bb6094c6c88255196e0a446d981e9015e0b341758fa11a413e8e02e82230db2198c3408f9f000601827d0c04f042a009c7ad8d49019a3e7e02e810d04463e7635587990dbd3e6e08680611f331a947cbc7bd0d011a8e36387bf0d453e4e1a78df69f1f1f443d04f61869a37da77dc645043b01f410e4ed9818a03347b0458980fe3bea19bc6730dc108ee3238969047606cc76c8e36847719144b8895f10023e3c6e4823b066e16242d584f70ffa1ffc323896906463e4c19a8339059a0a446d982230dba19ac34d809f1ef20fa432e85931f2b1f4c3c9c7c50f253e4e6fb833f0ffa1ffc1a68ddb1eff3dfc7154f918dc2027c339869e9f0f191c7c34f8f8c8a0876146824a842f085c00e821c9f1b01ec7c34f8b83d2088a7c4c4e51c6d28e651c8d209f0f037c0b94f8585323e0e04f86f91f031ef434b4f7f8c8e191414c86f90cc61a5c04f84110cf13df60ba817702f233b465b8f7b809a026a7bcc6470c8a105c33ccf091c410cde19b8c3b064619e4143897314ee158c2e646798cf20cf40d98f751c6d3dde3c78d909eeb191c7b8c9691db3133c4b34a7f8146029419e478f83de08ba19bc3370cf319e42f685e50f1e0c1c31f478f8cf23b6431d8df68cf3172c7b8864515020c8c2b68a7f09f618747ba878f0cf21f5432c4f758ac6151a7b9c4cd09d93dbe3278f6e9ee3158c76c847f06463d9a7b7c06d028a05040518f6d814a02fc7b5c36106713da6025806c9ecf185432c8ed50c653d961b583b49ec7007c01582149ec33d6c6a44f5f8cb219fe3e7867f1ebb1f043264ed994723b627adc6471e8301ec0b94ed99c663484323896708e638dc0d98a798846139253bc6151db1210e21184e88b130c8c2c48a7b0c2a19643e7867f0f5e210a532c2e91bed28e61758df69087185461d86350cef158c2e5458994de12642c485ed0bca3d022c4c58914f60cde19a83091bed0cd619b80af06691626421864514f2191c5358a3914520c8c31086590f9e19fc3e087d30cee1e8c2c482910f5e30ec2fa85ed14ca29dc2b085630c69162615c864504960cf46e481b3035638dc6a484a3094e1622532c3231452188432c87d30cee1e8c51c82b90c8e29ac3228a79187613ec2f0843b14c93d6632282950b8e02c419c47198c220e54234467d8cfa1c62795cf2b0e3507e60fc81fb0c013d5e30683090c813d56306848f0aee18f233dc67b0f713d4e18e8f518c22194a7a7c08f08193d3630a865a9e4f3c9c38d4f4b8f621c1e3e287069e931ecc33c873106853d1e14b83429e8b198c3a4842a9e8718347a0c3070c813cd60d98f3506713cfe315860d060a1902792c60d1e4907ce0f9802c9e7b19fc3964f3b8c42196a79cc34505be3cde39687118fa21c4279ac0b309c53cce24d8f209e6315fc2e54f2f82060662384c709068a19e43984f2d8f9e3cae3e887049e530b1c0fac64d03ea1c2231bc6050c6d1e963d285e08eb31ed43ac47658fa21d92793c7d10f5d3c962b9863c9e4703041574f218c1a15fc31e4f1f83ae13c278ec6790e2a0b7a78dc4790eaa1d863e887609e331ed43844f17855a0a9405a4f158bea179c7734f13851a0922788c39f08091cde1c380170e6e1ef43304f0f87fa101229ac60f0a693c36310832905b93c2e3048481086a1172784c07f083a0dcc2004f078db21ef437c4f058636194a781c7990d55154e2a585530c013c06056802c9dff19343c181f58f6a1f1a0f9c1f303ea180277ec41d07613bee20f84009df318f431483b89def172c2e982891deb109c05a4ef3882210b2321c60d0c853bc605f806c9ddf0f8403644df98de12a463d44db89be02c426d4eed8c9a0d0c3e187c50e5d1626302861b0c9a16242f04eeb863e194a774c5f70bd23b9e18e86529dcb1f443e04ee3851e092a770c1f704913b7e30286350a523b763d887818f8a1e0276dc5f70bd2194a76cc6351daf196476ac7af1da71f443e74ed18c0a186c31b4ecf888611140164ecd85720c941894ecb887612b2764cba3090a2e2a763cb21090a2c3a319c6050c65) (ReplayFast.packedGroup 6 0xa1c83e5081869a0cd283fc6150c6941f614a85cea0f711cc26684eb181941e63e987678f8a1d9a83bcfdf0dd141c614b856320d316c42e64ff7899e38120b7c6451fee26c40b789c3064e06dc1a290690e5d05be7fb907102de34ec1a78d3682df3fdc3238645105a06840e7816ea0e341c40858645136217e42f683230656267418182fa8f671ed43d950758d3e027a839cd3b1f0e342a838cff720de04a43228ff7105a191c67881a102de19140e889fc9fef19144d8864f1fee0c8c193832b13862674181835aa0df341c836cf871a6d3fde32289b10c8e27d44f6861f099e196c3e987c50e3a3fda3abc7c50ead41a63e2871d20d141ae30582b5058d41a63228ff71361418e1278dba9e7b0cfc3228f3d20c5419e3228f3d1689419602e86451f16088c7f78d309e7b0cac322832716111c6e1a18f3d0e35418e1948af6a0c33e2c194829ea0bf0ad4162505d9bfa1064704505980f6191482c505b83560cf282cc24d0496009c0578f5aa0af159476f4f8783523e1a829c07b0c8e414a82ac07b0c8e00c40198ca719aa414e06c818f02e1414615c832b0629064e05c81929fef0c5415a89889eeb1f443e78f4c9ee3181415a83150e361f443d786349edb34c42c78d3e8ffb1ff48214801814602f47b644df89be312a3fecefb1ee217b42fc8295067a3dd482882fd1f0e3f64327829706720d8419f864712be25a440087fd20a602d40e981df1fee22b427084d102ae3512829c40f1f09414614a8f711eea3bec32290510b8e08c420780271f4e3f6419e82f506720cfc683805b1f0941462a8904f852e174a7b8cf750c8e06cc7b88deea09b105c814504b835e0bac19e5049816e3ffa822c0d91f4d3dd614b85cf052a3e943279045035606cc7ba8199027a13ac4b54f75915a02c405180a920923dec825904d02f23dd46b3504d9eea3512825cf7519693dee05180a91ef541263238645197e411e04d801f00a210042024cbfa08e32fc6438177191d32fe0c08179197d411e6608d2502fa324a812c60b2049411619e83030671410e14b85cea04b0ad48125041821a03340638cbea07f017434e86df013e16e4114503d847e40b604f86670dcd1b963de86e48cd7191c3228f091b7d198e02e809f0d3619ac36e86970cc61be48164a6580fa0a34322824b049e09440f18a64a05b40b47c5503b8f5a1b7281cc10d1a0140de12e82551ae140d636490338f5a1a12818c6470c8a3c24637502f80ba4072816c2cd066a0cfc14f502b8c8e191420c90299e123682813c05b013e3f7408a5025858a3cac18a50238fa21c6a810c0b10679407e30582c51e9618d237dc6e70df60a6a80ec03300c1406e2fc85ed034a3e9417e833ca0331efc3474f839f060a6a80bc2cd1f153b962f0864d1dca1e8233fc67f0cb540568038e26a02714a47c7c5e11f1e1dfa808c04f0135403e03a805d03d23fb411f86db201b1efc37347018e021b72805c1d706c1402602e8feca00f108c7f5500582f2400e04f808520031a5c3de868c9fff01e4022809a9ffb048c0cc4ffb8c9e0114023819c9ff31a6c04f4ff7835e0ce419f8ff59f060a7a7f9c6630d2e027a7f8c67305353fbe0f1824e9fdb07a41124feb8c8e13927f4c027049d3e1e03d8f86801301d412a80089fcf1aa40864fe59e1234fa7f1c0610006043237dc7bf0df53f867ee809e8cdf19bc04f4fdf8f5a1aa27eec6a90e031eb434d466f8cde1a72339c6730e010026323864505323e1437c800900b6198c68086e51e1208fc7edc58f1a213f6603980751a61064e03c81931ef53f5e3de86a49fa7016c7d74fc580b63e8e01a8f9780c23e0604f8f6b9f021a0276cc29105d208ba65bc7990d6908ee32780a301723daa090c64f0c8a08ec65b807902423b641488f9704f207dc1274f979db23d846fb4f93867e06e27b0c34d05d20cd276cc1211b2236cc0f2805d196e01e47e2823b1db2376c143826b1b9201d47b0833d059a088c36e87ad0d3602d4207809e9ec308ec65b826b1b9201d402e81b31c6e3de404f869b0cd61b747c582cd1ec20cd27c4c6df0cdf19bc355810c9db304846c88db303ca32dc03c823b04a2193c322829704f20a3412780271f4e35240398a65051a32dc03c8fc5081e3de405a81b31c6d299602e809f1f0a1a6c19f866b066a1b741668222824332dc11d825104da09cc6e48ddb00ea04840d981af1c6e34847bc805b013e1a6c33586dd14ca36cc7c28f8b14730cfc1668334824332dc11d82731bb609b46e4807504a20484148833d06720bd419f8d2100b63dfa090ccb7047609cc6ed8121190609b46e48db300ba01d41288a39066a0cfc7bf4ced9f2e1b62090c12102ea3ed46a48df7027e04e46b5817719d9299614881ef14ca08ba090ccb71f260b347d18c8300b208ec1368dc90242198c35286d91f1636cc17a8d211db20432090cf93196e08ec1398ddb1f46320c02c8f891ad609442fc85ed0d021be40308121053200cc19f8ced067204d414882fc9f6306347da4f939f1235ac7c98334824301640908061006633b27d1cf891ad604fc6fb4f899f620a446d9805d1f120b346fb82eb1a423b647e94f899f620a446d9805d016632dc11d826d1b9201d43238335067e06e436286630d2e027c7bc8f88947332dc11d826d1b9207a41668fa314713f5614c8f070445)) (q (ReplayFast.packedGroup 6 0x2a43238645035606b40d08085212208d412c8d9d1b5a353c89091231b2a41641278251004e00ac0b8840102ea368403b8f770682365c88290e30f32326434980829eef44840dc90a90d96435c3cc8cc90d26414c0418c9884b302c4057864521a63ddc7c9911f04b13e4e03a80770cd5096611a909100b2096404f869b1f261eb40018fe69f2742440d090d31aa606ac6dd8235014602bc05480590c8e1a5c34d87bd0f5a1a3436286a9021a4154062833f068205c46da8175055e3e4c128808284b308d4848805904b2000c3374259846a424405480590c8e09640b880c50cdd44b634e809e84b309640ba81a100b2027c34b8f930f7a44b436282550376355212cc17500b2096404f8f93846a42440d080590d2e1a6c3de87ad0d8a1aa408680c70376324c8298cc084b305d486981a100b20204896825104b2027c34b87bd0d8a3e4c0f790b3042944b602c90e101053dde8698235212206840d681ab014602bc05480590c8e38146b38dc500ea3ddc04f86970d361ef43d6868d0d8a1aa482a810d067e0d040628003018e37640b88ce5055e05d48298251010632d27bbc1ad0c8e19148954235a12202140d686470c8a0b3411a8dad21a6371403a8f771b163f14895cfef22533c2470e4fef816202bc32284191fde38da893c58f1c3908d604281a1035602c405780a900b2191c32282351b3a353c82691212246365482c824f04a2009c0158171080205d46d0807721b61efc34780831932438c6cb912586823e12891c085224241340a9816f016202bc02c864500ea027c34b87bd0d023f0c6d0858f1b66171c2a78daf00c60f346d25121806200cc64c9053199141363238645209908d605880af0c8a08d488fc41b1fde3de288ec03500c1446e340911980b2018288bc341053d445632386451e12360211ac23521a60b340d081ab016202bc05480590c8e19141178027005605c420081751ac237f46df8075013e1a5c3de86c5065206e211ad0d3059a42440a9816f00ee08d42c78f7722173f146b84f77815e1e3a11ac2cd221608d42ae82cd015e3dda11ac0b1015e191411a85c703de3642885c0771f8a42467c381ad1a3606ac685808519fa4244880c0b1015e43f63228fef8aba171a10fc0b1015e19142a885c6810b06b47c380af00b202148858d1b21f2087c87e809f0d361eb436e80af015219147c582231fde340210fcf870356442c68581a119ea02142fc85ed043e0c0402c864f06ba340c1a0885b2201444e05780a90c8a3e2c11191119fde354a7cdc0591fc61de43708223002200147cd510b810a06b405780a900b219148858fe30ef21b847c58223221f3fbc6e24fe380b21a243568fe2a21b106c7bc510ba21a442a380c701044d44360428f87035617e42f6821f060206840d684cf09da2c82885c0851f0e06ac2fc85ed043e0c043238994a213191c1938aeea20f3c246b051058d961aac05480590c8e0434062817102ea06ea881c6551b9143ee3cc87289a9b354c8668d4ca0ab02a402c8647021a06e406290fa810b41540424fb7813e3edc0df4085834206ac7c380590c9e33d4685808506ba43cc1a0910106562172880cf87034233d40d58d0b068206b468d90f91fe9407634b87bd0df20a7a042cf87203a322c01881ad1a3643e40d08cf500b202bc87e809f0d2e1ef4362868d014602a4323808502e205d40dc8083067e43fe12882ae810b3e1c0d08cf501b232ec0c08084a03b3e1c0d68d1b21f2016405790fd013e1a5c3de868120a6407465d50fd80ea01c468090e3191543e63238645082e3c2468850558356016416a905500c21a043de869721f143ee0ba8170a1f306ac0d68e0500b2191c3228f091bfa01dc87bc417013d43d620b8fc31bf943ce6e582d51a053e4e05180af0c9e09fc6a68f93055d43c60f480750c8a1a7436f809f045214fc2da85c71ef238da877c28720b52d167ef86b28ccf3cf45a24665802e027c33386649f8f1de43764d738c8a35cc6da807d1f8d43b61759080a1d70a242e350e9a1d23522866c1f1219943a61878dc88e771eb439d50e7842e086c872c1f104f9438e03c864504d6092a870d001013d437e0f88214a1bb1efc86dc699013d436614485caa1af03240638d2d1f0e33f2820c6472082043403d80c502e143566da830f1b95434e03e9092a1a342541a350cf81760aba651c17502f2426465150cd8c8a01f4133824ca19705d40dc5035a06a06e2864c2a904f93b660f78ed8a18f2484193890ea18b016404180630d2340cc34850c3819a0432860c30f047942f606090bca17f06ac1438338a17b06847ad80271f0e01ec2fc85ed1f7e0c041428231216e02d285dc09904fd42e603a823ca0ff181483f50b78b86172a85acf5b01b2067a859c07b0c9e191c00d8053009e05c40b981a1033d42c61938342a127191484950af8dce1efc36381bea15b1f4c855c7c50e3942a602c81b9021a429e7ef86c88dd71e6437550a58c8e426a83dc64520f5428e1b583b0a1431de434a509f882a10ba84ec0bb04e60aba84dc4f109b50a76128829ca13301e405d82732021425e0ee84f0a12b1ecc398509383ee0a2c12750918caa3482847c285045d423631a908b8c9a1ec43e287c29ed7027c7b58062a113006c022819f02e119ee33d875ca10f0a143c7508583a213c2841c33d20fb) (ReplayFast.packedGroup 6 0x33c403981b31a16069c2fc85ed060202c405780590c8e191414c82250a7e16d42e38d031a423c246888419013e1a5c34c87bd0f7e1a3437380671a020c3c2c782428b6b1a240428cf100e6342c02c864f052e0d7483391111a4216d48084689815e02a432281e303d2093c6804299836200240428cf100e6016437087790d3e027c32386451a2a3c242088d1080cf02140d88cf100e6069c67a80af0152191412590e304a23ddc64540098bf217b4085806705324474004832305aa0c0434486d920560b54191810b010a06d46a380cd05aa02c405780a900b21914814830f2142089c111853f03c6171c1279102a143191c37087790d5a04542678cc903962c9a832c2d51f353dfe32386450832441a6a3c323010a06d46f78dd906ae33248508ae68db3019c14c911d00120b5408585f90bda0c8c180868900b21b646a3902b1efe38da815c2d522121a227bfc0731efe3714187898c9eff02c405780a90c8e1914127824b005609442008f85083238726a3c05905aa1b643448073010a02bc05490290caa19147bf90e904a2092a36cc0b1015e19142e3853f1e0e089a344c085015e02a481590650dc21b643bc87bd0d3e1a2437c86551a92351c14f8d329a8f021402c85c91a82351c20983cd013e000403250298c8e40a45774009810a42bc69d80671aba0a6408580af228244c488e91351bbe002404290f31a75450e7c88224a1e7191c3228f091bfa12a44dd501180b23fd2004c0851a7601cc83180a3015e02a402c864503860d5c87991111c12106c7c28251049636ec0048253194e40446bd5111816202bc32285c70a7e0894783cf07053d42be057810b00ce4504898911d0532021480d8d25222242ba89fc2a91df544460428d2500e602c405780a900b219146ac834d1aaa44fc6b585c70a7e0a7c37e87ad0dba08947f69110a27f355420d8a650cc6354a88ec06702160214057911d228244fc69d901b1a4945060d381b31ab944fe057810b00ce4474898833f053242bc83180730162016432386451bfe104c04f86970d321a6c3de87bf0f5a1a0439f86dd044a14fc7848dfd09520fb41b18007227b0ecc89dc3bb00c944e63e291378f46178289ad06300b244d411150af8532019c08580af20360cd41668059215d44d637087790d5a430a898ce052036359a88ec299021617e42f6832305aa0c0488950a180e602bc05480590c8a0c3c0ab8dc5049e092c87181e304a232d41118031010642843705113864e2632884c2d500b2069c857d0c30d561e6436f9112a123094411e502b9a8a069c6925029899e2bb214cc0670216021405786470bf217b43228d2d1a9e406c0d383011b3a36b414c8d6d095240a27c0c32915d935b619491088533019c6a781a71b5a4134057810b203636742fc85ed060202146968073016202a402c86470c8a0a646ca824f049600ac12884011b4212a466482a91f0a365a664c64716020cac59e429980ce353c0d38dad015e042c80d8d9d010a34b4323830f05322cf464cc4cf16750a660338d4f034e36b482681c30532365c1ab8d9a853302146968073014602a402c8f8504a209541298c99202235b2033cf810532019c664902b059a42046cd502b9f020a6403380851a5a01648618d738d4a1ef436281be999302c405786450b9e328e2e3854f0ba5019e6518cc9037e1b2436587ad0f321a1436e86ff016202bc02c806707760a7c6b98fed1aef14fc1db4ca39f360b340d990811bde328c6bb8cc9985e1a143d686c9037d328e0428d3700e601646518fad013e105c7e18de4985f016488e4299985e3e6c14c472785520d7214ccc2f010a3e0405780591a5a367406690c3212242a43548c9902ea05dc3d68cc90e4e3dec14c8d951fcf0c3c1964c2f836e042c04281b5099a3e040578fe71a5a367403982d905a2424464c913102ea05dc6648f7b04a20a646ca830f185e42646b681e7215e08f2617c0851a5a36746ca830f04a201cc61780590c9e365c1ae8a95058e1c3c39a87db1f0a40ac32b429984a20164871826d1b2e35b401a829900c244ce81986fca263424464c80851a5a3e0405780a90c8a06e482a86cb061e1e646ca86ff0496438c12882991b2d42460428d2d00e63e0405780a90c8a05e40dc90550d960c3c3cc8d950d26092c12880310105415606680732122056a7f3c1b7010a02c402c864f05aa34ec8318073019a3f9c0ba819b03721b2436587ad0f3219a4342874f20aa44be031801722470eec1b183b0a0ab00dc6fc84031bfe3bcc6fe4fe7810a0b5469d807320c6042c05180a900b244146ff9123005e00c401a8037194e35ec6fc809b2132094420190f31bfa10447c24f81810a016419f8fe7059a0cd482a82d51a7601cc88290631bfe448c0188037194e37e42018dfd08223e040335123810a34ec0668073036e042c0da80b101520164323864500c61a043de8661002e0d8c20084db1bfa13c41b28df9223f0f441d85063815e02a432281e303d2418a882cdff077602c41e090a31bf1435e02c8066a1231ac43df86c70375415619f8fe7059a0cd41948d9c9fcf042c04280591f3634b403990c30d561e6434e8f939f26027a7bbc0311eed3e4e32385f90bda19148268dad03660c046ce91091e7a0fa48144f7782f2020a12ccdc9219a364211ac7990d9606ea042c0b1015e))) (q (q (ReplayFast.packedGroup 6 0x248698fd9016202bc02c86470c8a027c34c87bf0d621b9c78490fd05a21a140ad8011019a090c7ed8d208d0b09040aa82d10d2e1ef436281b3061e06ec6ae42d18d361eb435486970f7a1b140d9800921a636ec89a8d5282ab0b44880815505b30b646b541558012434c645815502ae05d403380851fb202c402c817702f233e420c8fc319b632ac84c8f7b1b02094401a81e7047a1ba43d686690d0a44ba6a6c3bb076133e633c8cbb882238aa645c66b08323722168c241036606c48808175010a00248698fd900b2191c322809f0d2e1a6434d87bd0f7e1eb434086c50d621b9c39f86a914723c241688d6b2282358461dc3eb1a990b460aa84c702ae05d40d881b300ce021400490d31fb201640bb817919164534861843b059a06fc61d8cbb0b0a16342c78dfd186e0b4265dc0850012434c7ec805904863cf4002910500c530ee1668c3b1c1219e479e85910b160b42645ccbb1916426467c4a39810a00248698fd900b2027c34d87ad0d521a5c3de86c500ce36ec6808dc9227a42648854241810a00248698fd900b244ac83181b5013e1a5c34d87bd0f5a1b1435482411b22346c51c8d669b23090400490d3010a418c8958fd90c8e19142548f091ac23f4c6884241810a00248698fd92256016488a9063036a4404090809f0d321efc37386470c8a05d40ab824102ae05d4042800921a63f64033912b00b24454880809f0d321efc37386470c8a12a47848d6102ee05e466d8cab21323dec1288d90a0c7002489590d3222a02147ec80590c8e19140d79151061e027c8aa86990f7e1ac4373910102b60044121915320c638da895c0b1015e191c32290fd221a44aa8aac1750012434c88a81af22a20c3c0428fd900b2191c322809f0d321efc373910122aa38dc120cd671e1205dc0bc8e1d19ca32d42c78f7b04a209028aad15122a712a432a86798c8e191433c5101a20200228a8c6470c8a381478484a91bf9445633584a91b8928e60dc8a392185411e05880a30152191c32290469b23021400490d31fb208f412081e71b22163c88a514f80b23daa857d0af1b9142466a98177199933e66808c8b19f23dec0f39090a29b0164087514b84660abc166833f0659452600490d3010a451e0b78f6d1a9145162c783f2a26b021400490d31a62016489a513d8012434c6a980851a62016464e81790caa371489ac1b11a02430c82a8325037144c6166822e8d431a8404f511da28238140d28d66a21f3d846f74f7fa0661d326a6c58f07dd0fae1878013002a05841f5824285b3106432386451efe106c6a642d185b20b4477250af8caa37126a6c1a72251019e2e780670011087e1a0830f145d019e10f85d28013021405780a900b2193c3228067001206bc0d190af1a5a353c6ce8dad209a01cc6a6835d1b2e0d047c2825104963654276830f167d353685780851a5a01cc02c80671b5a413404f86970f7a1d246a685c91b5e3694883c3cd085d42be05880af0c8a35342e3853f00ce021402c90af1a8a01cc88386450c8e389c884cf0908223872883c09f0d361eb436e80af015219148a18fed221d42be05880af0c8a35342e3853f010a02a402c8647215e43cc883824f0056078c200914300ee34fa883cfd91a6243e60f49142a1e7191c32284171fc942be03980b1015e19146a685c70a7e02a402c86471e1242bc0f1800503d2093c33584171f2d42be8a1841320cf105c70b501d813e0d0480e501189523de61878b6c9a9b00240d181af00ce021405780a900b219146a68db31a9235ac7048e371ef201cc04f86970f7a1a048088dc9049e07c46178d90a02302146a4807300b23de404f86990f7e1b9c35880a30c8e191418781e9047a09447be815f095219e26a6c009035e019c04286470c8a35346d68e051a8a40446e2830f20ce10648945067a02237140f480851a8a01cc02c86470c8a027c34c87bf0dce090c831c58f225140460428d4500e602c405780a900b2191c322824f0056078c0f884011b16387401a8419215d353600481af1a9a404483390f3035e195483150f38836016403981af2286195429f80b1015e02a43228dbb049e40a601583b8a02300240d780850caa34ea6a6c009035e068c6a6841b010a01d48148d3b1a4a34cc1a090109a9b106c04286470c8a35340b78d2d21e63c247b650f3810a02c405780a900b2191412790e30056078c6478071006242be04f8f77a2861a5c29f87bd0d0244f26a6c41b0012068c02c8073013e1a5c3de868120523ddc6178d4c9eef106c02c8073013e40a434b87bd0d1a00240d7865500e602bc05486451b76092c87182511eee329a833c6551b3940ae32a8dbaa05300243228647035e106c02c8073013e1a643df873f1e1201cc20d86551bfa12a46a3c58f07e10b5e16b82cf1dc90a662c78b728013019c0048085015e02a402c864519e233f468d80730d1243e414c8d01049e00ac8a180b11a2b14fc1dc42998012019c68d90f919fa1a240428cf100e602c405780590c8a0a6469086d98b8e1a7e29f9142853300240338d1b21f20214678807300b23f0c68884a90b1e027c34c87bf0e7e0fc2033c009036233f40d98d0b0bf217b418080671e7a0a646b645b58822027a14cc689010a33c4039805905321b843bc869f013e0fa47e18d1085330ca41114067801206c467e8689010a) (ReplayFast.packedGroup 6 0xcac11451498d321efc37386b100e619e412c83eb2291454e6d686551b65453634b87bd0e92103c21551498d321efc39f840f047601cc1f68678a2830944043513d89da08ec3238f7904b144ee1678408a26b027c7ee810ea257191414a8ca2a24f0bd419e510f8c8e1914200c07f0801441616a858f15ed40562669014a2030a1405a4c3b8d621b9c39f8c3aa0970a4c82550f9878210a2871c07f0c8e1914704c40106da0a1470480b4a0c7191414985c71fb6417614290fc8d3f016434f46d980b2191436c505580b2449a61dc0731875412e2e38fdb8aa2174a7bec24f03c6450a11dc23b1873002480342598d2e1ef43408c2f04b11516322828f194512ae323800905ad129632382d7884e139211dcfc304750b3e14190e2847708ec16b8e371c3a10641678e05094a36b488785ce894b0b5c2528dc500e612ac3318dd8895700241438f7d06711296039800900b2191403e9093051a36b4127833d03c60b347c88222859f08ec16b8e37083201cc02c809f0d321efc35886e70e7e0b3c8698c3b1b890b3e11d82d71c6e10640398059013e1a643df86e71b5a0b3c6e2858f061e07a412142cf85ae36b411d8e37083201cc02c809f094a12ac7ed8dd900fa027c34d87ad0dba30e43228f8304a209340f181f12286088c6c585450a860b3c12f8ee49fb701f434b87bd0d1a0b5c03986450506438c1258cb504a228e2704c0bb081933e60908e0885af3f0c16b4a398062021a16bc4a90476443403982d719f236fc51c8dfd05220a1c7ed4a39895208ec51c4fa5860204a417c4cf984760b5c2548e21051a33e216bc23b221a01cc02c82d7013d33e632a8dfc85af08ec25482d71b7e002402c869b0f5a1aa436e8a391bfa0cf41668fa519f236827bbc1291bc90b5e11d84a9221a01cc16b8f769fb736843318dce9eef0164322807d2126093c6d0802b03c607c46c0809f006a3dda7d2c0591f1528e632a8e2085af02b411d84a9221a01cc02c8645049e07c47d18d808477191c3228f091472387425284ab187208ec03980591c4e10447d2828905260a541478dd91b5a38146e281e9013e1a6434d87bf0f5a1b9c36e8f8304863e2c12b859105ad3e9651c8e1d1c4e10442128fa51b8a19142e3853f14723874208807300b243f487c8dac9f4b191451c80730012016403e824b04a202d41558f831bb13c1e7838f8a9efb0d346f74d6b88221d0a67cc2f521860b6261bc0590e8528e651c829522a228e414982890946129c254823b00e6191c3228cf91e12016461b8e171b9e368420981e9013e450c34b86990d361ef43df87ad0df21b9c36e829b0486088c2d684fb05ad33e651c828f095219aa10fc255043d28e6323864514723c24254807300b2191470b8413013e1a6c3d686dd084a171c29f90fd1fda3682645c00300c528e625480731472322c3354a398c8a36fc03e9093049e078c51c423b82ae056411d8cf91efa0a546b58e049efb346c0048d6b1c0a0cf419c82cd067e42a46b38fa51bdd33e63228cf90c8e3c22715c2530ff933e667c84a9047605640ab800905b237f414a833d06720b3419f90a91ac23e946f2423b847635ac7028295209637ba6b5c0730c8a0c3c6e2807d21260a3c645824f1b5a38740f18e2700b2191420891431a1714fc21285c6847733e48a8829500120ce482584a90c8e1914685807f0842100405a836d055a08ec2064d0b9bfa0a548258de499f312a40398645061e445403e9093051e093c0f18a39191701f4322828f049e00ac3238421080128e602c86451c2e368421284130db1055671580858caa389a033c6851c41002600480b1015e191c32280671e1243f48a44067810a00248698fd9016202bc02c815500ce068c0d281a72256027c34c87bf0d621b9c39f90fd0c8a191c7848d9105a23f6c0668161061e418a168cd211c120334187816080cf0554042800921a63f6402c86470c8a019c0d981b1220228e478482d119161ac43df8699013e3cf482e830f16e641542db8d6a991705740af80cd061e342a168c009010a434c7ec805919160b4404f4a39a202019c0d981550c8e19140ba8a391efa3c2482e830f16e616dc67c4f7d82ea28e4880800900ce06cc0d88155010a434c7ec80a300b2191c322809f0d2e1a643de87bf0d021ac4373873f1efa3c247ed80cd02c20c3c6fe9105228a449e00380629fb7342c68883eb228928e6880800900ce06cc0d890d3191628e2033d1010012019c8958155010a434c7ec8059013e3f6c7b08121224e19143238f09010a00248698fd900b2027c34c87bf0e7e1a5c3de868102aa44d48a28de4a26b02c4897c05906c6001c89d83b0a24f00248698db89fb71a643df873f0dce1ac47ec86470c8a3f6c0af815d0026449c1878e091e1245146fe51278d321efc39f910b87da19aa7edc0a30c8e19146c88f7d1fb642be78490639a8e37f27edc6470c8a0c3c5b98f090caa449a7becd6b1c123df4187825102c2004411e4d91a15e36ea0aac0850012434c7ec80590c8e19140aa81a5034e454488a912b013e1a643df86b10dce1cfc8808f09048230ec342c6551c390b6668d84a91a21090671b84a90cf1055600480b1015e191c3228241036606c40aa86851b223c2487e905d061e3cf482a82d89e7b348420c8d109b23434c87e8c8a8d0b055412081b1010a)) (q (ReplayFast.packedGroup 6 0x38dc6458075221a3f82664c0091b5e32ba5b8c64f0c8e2dc2657c007228d30d668090a91aa530b605980ad0cd600243238c2d186a05cc0138701046130b633580b3015a00243238645186a3e1c0b98027018a093c7848c2c98730b543374c2d881e001c0b78059187201d404f869b0f5a1aa4645858f1b4230b46884c8b80b234846168db29873103c05980ad00b21cfc6ca8d0100ee0b5404f8fdd207130d620780b3015a001c0b780590c8e19146a48f091eda34fc86682cf049601dc6948c8f04a2027c01a9001010d30c62c78d00985b0b54086466b8512001c004864f0c8e10943358d4116e301ec7da817301b22dc405a468580f21022335c6450c8e3c242e4866b00ea002402c900705a2027c34b87bd0e923bcc3428e1e96e302ec060819e8cf3001c00486470c8a34ec6dd807b0cf119ae14480090c8a10942e3854f228a19ac6e08dc700ee1044342473f800e002432386451a7e36fc33ccfe902e505561a08b3c80cb13947024007800e01940048154895735b4664423b8c8e191489440d5881e1512003c0070b9e0194003823b01aa369211dc4ab0cf2002411d8295067a0b3419c833f00b23c1a33cc23b052a12ac0328009067a0b3419c833f00b219146e0807d21263bec1278da504a2078c7ea423b847619e212cc64709ca364211dc06500e601642558259013e1a643df86e70d6230e46ff8065000e08ec0398647061e21ac0b0815f002203240ba823d04a209541298cdf195e36146ac8053014e026a12cc2590cf3001c2e743f180b2027c34d87ad0dba1a5c3de86f920c109661f880650476191c12c8dfe87e312ac03286451b4a37046ff807d051e093c12581e304a20fc2255c065000e374a032c065082a104416884ab0cf114ae18782d515dd019600380650b9d0fc60398059013e1a6c3d686dd04763e1411182cd1ad901960328007084a44aa032c00700ca03562128d5880cb30c42128007047601cc02c86470c8a01946ce8f090a8a37f46dd809f03d21a6434f87bf0b8e1ac439f80ab014a3e0c128825504a6329c6bd804f013605d41f8823902bd019661885b1000e08ec03980590c8e191404f86970d321ef43df86810d621b9c2e9856300ca0c3c5b98c8b02c20f0400880d501a608f412b82530a9e2dc427d861d0a8e1e2c3c687d10f8a1dfc3d1852b0bc22dbc61685331869019600385d3186210942a280650a9e0eec1e083b306d636f2618c5b1000e08ec03980590c8e19146188f09084a15146e790631b6a43546cb81e916e61a7c04f859116e21a642e9861d0f7e158c2a386b10f1a05843e280d501a644da6acc6452095322e11d807300b2322a032c07300b2027c34d87ad0dba1a643df86b10d2e1ef437c8681047636546dd8065000600140b08223064a0a7a12cc30f1351001e004800721a60a1412c840f1ab243f480a8cf90832415280ad10d0476002480a8298a0ab438c70b4d59881e105420890630cf130e68698dc084b3096461c8007001235648319055200e381282ad0d30476002432384e50533191c3228dc51c6e3c2418782991c3935660398059000e027c34c87bf0e7e434c11d86470c8a417482a8d58a0bb30e482e8006a0ab30e4003828521a608ec0a980090c8e415406080b510d619548745055899a195489e4f6180f201fc2044c39800e0a140048c39067a3d8416682f500e6016404f869b0f5a1aa48618d069ed7191c5b64c39800e434c212823b00e601643238645013e1a643df873f187235666dd90af19f130e600390d3084a01cc02c809f0476191c32291490caa1b641878b730b662dc4380c5550b951b662118dc4800f002400386d902ab401c0aa46d9881e3fac16843eb8c0a29da003c00704b30fac004828706720cfc12c43eb80120a1c19c834d1f7e356212cc07300b23eda042c701013d001e0038dff000e00243238085081e13940aac6470c8a3c248338e26810b30e4039800702aa1b64042807300b2027c34c87bf0e7e1b9c358823b04b20fac33c46d980120a248a28da51b8207a436c4155800e10940aa43eb87d60fb261bc7bf0e7d001e00380090c8e30dc2724e3380fa0a0c05a4d47861e21aa61bc423000f08ec03980590c8e19146a382d1000e3c246fe809f0d2e1a643de87bf0d021cfc89783ec8d0b0f3461b42d18c8e19142099108800f351c00386450c8e3c240398059013e1a643df873f04763dac1e5912320aa1a14039823b0d321efc358913d05a204ac71950558d321efc39f823b00e6454a7b5c6990f7e1ac434b87bd0d0208ec03980591ed641541878c8b9916058282ac6990f7e1cfc11d8073001236bc8854f6b8d2e1ef434090549b5f0a0c8a240078c8e191414485c71e12172429f8007047601cc02c809f0d321efc39f8c37079a0fb470f401580b2027c34b87bd0d0201940029142800f01cc02c8007002a36bc1e68f6aa28b191403e824b22830aac05a4015802a01cc02c91429a8f08ec03980590c8e191405680b3081e451478484251bfa33e404f86970d321ef43df868d0e7e0fb400391411a8e36ea8a0c645059e092c8a08ca6a28b103c11d807300b2191c3228425013e1a643df873f1e1245248a691530d0b4514342515387da44ec335514d80b208ec212840f00e6027c34c87bf0d62454c8a683bb0d361eb436e8363002600540b083b50a7e) (q (ReplayFast.packedGroup 6 0x19c05880af015217e42f686450b92171c29f82f51b42387c02e82d10602344406682d50dc207a47c482288dc319146df824b05521796889898e822b0b54066805d0c8e0c3c0f48aef0452133c08a86e085a3385c05881b105a2027c34b87bd0e9210bc1dd83bf2146382a17ad13b0bf217b417a830100ce01cc05180070bca1024664830f1a0e315c690c0450cf1341e0d380070c8e348416a8c471a0e051484d4d2183d2017405780b10c8a171c29f864715ee2bbc11483e91f2133260d380a3000e191c62d804509b601b436cc49709e117962fc85ed05ea0c0403380b1000e06d420485e50956137c20283d5214517960e182a9208d0bd60338645015e172405180a90c9e17942fc85f50bda068c0d882f5219a0b3c125824f0a6e066c154801d0db204b403682f902460f542558cbf0952431c71a8d8b0a46384236cc073000e315c61f8c7b189e314c02e841719910bd603381b1034613b46908d45061e0bd40d886d89a8b13b43239115164e0cac5b6400989da001c0044d218236019a342c00718b60c3c3424ccd87c21012664c03b200932be2e58c8b817e007461dc3db00d90a660038c830832315c02e8298986b001c64188718caa31ea033d13b00cd0a66003825998a630fc11dc03b0243438404340679fb2001c32381210476451c12c829918ce37f467c858f1bbe04fc03384e522a20902033c42300cd0a6632382991c42195453c8e1c822b1de4356811485330c3c2fc85ed0602191c3228871053230d45b9866b0b1e0b546d94c3590e2191c2728c34853317e42f683010846019c61a8299095619541ab8df6986b12a416c82d51b5921c618786470c8a2bbc57b84a90b1e29e471b473f91e60ca44824685800e191462b8c47220a320a12cc23b04b119e620283d500d908ee00382890e7e048433c8425200e0a2429580bf047514ae2fc85ed0602001c3238c57188e319c26f852a8cf30a240038c5b017e109411dc685016904860908679228e21c409381210cf2451c803823b1bfa4544618ccf90b1e0906323864509da306a11dd007228e3f64120823b061e19145b8c4190b1e227643a8b708483401c12084ed113929960968de480cf019c276840f14ca38146d68e3700ba2dc686e8c3a94cb191c32284a9113a33e42c78c1a913b191c7bc406780ce37f2438c0070c8e19146338c6f19060c3c2c78b73200e137a33cc121000e0a2433c80c110e202d480381271896001c32384df1a8e319a438c679000e21c40938c4a90e3109c33c80071eee21c40938c7a90e319e409081270952109c003864718ce0c3c5b6812b09d119e614480070cf21cfe62580bf084a3d8405a46798242109433c46d9800e31ec0968dee8cf3401c2768289000e19e426f9151017e0c3c43880b48cf3401c2768289000e191c7b5830f18ce02fc44e80b48cc70c3c27682f589523daa090c12104b309646e4902b0db104860038c5b024e0a240038c5b017e34c46df8647084a129405a84ed1b8a12a444e4065895237ba004c4df1ed5001e7e1806502420024148833d05d20ce402c864f0c8e198c03d8fb502e6031417a836103a602d42078007013e01d403b873e800f01940048291067a0b3402c869b0f5a1aa4086806500120a4419e82e9000e41ba17ac64700f600240b980c5004e3ed40ba806505220cf417a82cd06720cfc86980591f7e2dc461a80a7081e01d47dd809f186233d2331c06502420024148833d05d2001c69b43f1a17e43bc1a682fc8243198c032800702de0fc42db812087e3198c207806507e244aa331ca6500ca322c146866300ea01dc6df4663800e05bc1f8806514ca322c14682950a8a048402c809f0d2e1ef434086790b1e198c6d04c8b8c8e01ec0048173018a009c7da81751f0e019402c864506720cf480d824f067e0b3461a8075013e1a5c34d87bd0f5a1b1435481b9021a33d2532c3f1000e34cc69f8d2d14ca30e62088d4094cb001c69f807700ca002402c809f14ca1a6c6578d310f5a0a5436e901706790fc60328007001217e42f6828706720cf41a6906d05f90196323864507e230e400383f120e634ec323807b001205cc062802702de01dc0328d9d21a636ec2c78cf90526322c6514cbb884e3562651c0591862027a645c40f20c530c602c869b0f5a1aa4898810c80cb0fc40038d3b0c8e01ec004817301b2335481786810f7a1a5c03b8059013e103c20b806487e319143238f0907e130b620c8cba8d3f0d040dc466b986234822a2cdcf1b6a163c6ed43f187e219ac2e743f18cd610946ac84250012191c272866b084a0fc4645828f00b215146ca91211b5a01d48268f968a8b19ac21283f100f63e1c004864702e6322c14780290a8a0ee461681e900ea016429f869f1fda105c3708d1b0ef20b547f14c8b8c8a328a2a2d0651a010fc600380090c8e34fc69684e5000e151469880771a66351487983f0985b419468846798c8e01ec004817301b233348178d948cd7001c0b786470c8a19ac6168cf90cf2163c61ccf091bf919e66168679050636ea616c66b0012191c3228c2d1872434c1428b71195e01fc7044c398c8e1914784866b185a00243238cc916e213941418c8b187208ee32a823a9873191c03d800902e603147c3800702de016403b84190b1e365461c8d009917191c03d800902e603147c380591b92) (ReplayFast.packedGroup 6 0x8cc0368079038e0eb4880466781820a142fc85ed055e1c741ab801d0cce423a06ac007190603540d390068dcf04fc373471d86ae030414285f90bda049c17d81c7211e08cc011823d216e44020d1c1a301691b9e2fc85ed210e199e09382fa8cc70024033800721a6316c09f8db880cf002403382f50b9d162e0f7821a894b028c05384e480cf019c295800718ce02fc4c7406780ce162c252800718de02fc004852b1c42434c6df82851fb2385c2e58415013e198c33344a580b612946884667817e0a1434c869d0f7e1e6437387292182199c87f4663a1a636fc0038c6f03c6079c1188d81009208f22c5c00921a63f6429586630b15199e18780bf050a0cfc1548fe722960b3411e801d211d198e14285cb191616462aa82308b17434c00386451906316c20c858f061e2272033c00921a6019c6fe8dbb1c0a12a417a8c3080cf002486980671b7e0c3c70e864709da2db42678b6480cf002414290d31fb214ac61a80bf21a6019c2e5804903de08f411840678b161044033458b9c4e198c6e0406789da1914033858b1c6e3714187858f03ce21d481682428b17198c881452b80120bd6212906280cf191c6b890111b15002603380091a6e001c09f8c4a80cf002469f80671a660bd469244a58362401a17acd3b1a5a30e403b805d2039022603e8ee28013002417a80888483001c09f8c66811300240338dfd0b9e3674044824085a30a3c2e34155809201b2044c4271b9635746ce805d000e319c03986451bfe16d434b87bd0d1a3fac05780a30b8e174c0aa823d194e00bc0248179011202f481b42419aba01cc02e8e05082e027c34e87990eee1a5c3de876f095216c4619864709da09045b684d50c3e19643e787d30fa21f143e0871d0f460b4418982b515a90b462c58591062219342f0817b086a132a08ac645061e199a06ac00710e102f603e864f0c8a3f24125400980ce173c06a864f00ce1914004807d051e092c12781f1050202f405c81e30bf217b405881a30b8e0c0429f84a5034e068c0038c5709be31ec623805d1ada089406682d52141035632780670c8a002403e828f0496093c0f88281017a02e435840bd80120a3c322807d049609440338073017a36846e78d6100ba0d0406a8f84817b019c322800900fa0a3c12781e3003a02f405180b10b8e0454168800718ae313c02e852a822b007400382d118bd02f6327864500fa0a3c125824f03e20a041288073000e035405e8427016a02dc08a8c5e817b193c1ae8073017a045405b86b1884a02d208ac00718ae313c02e9124817b191c6ec84a909da2ea41938b6c8013019c2fc85ed0c8a002405780b10b8e14fc05e8da11b7e1ac40d181a70602344408a8e1c8d6336fc0f4805d1b9e3584295c341222102f63228009016202bc2e380a300ce17e42f680bd0346069c18084090d62129429546b1834e068c29f8d951b8a340402e84a9019a0b546b690a1044d02f63228009016202bc2e380a300ce193c2fc85ed06ba02f40d883010812332418784a5000e315c62f8c4f188e0d0416a8ae682ab011411e40bd8c9e019c1ae80bd02aa129602282d18ba608f62ba806c8013019c003800918de08f409f8de4847b36fc1878dcf0c9e191c1ae8d6106820b5c3238b3d1932387211dc64f027e0d6210fc12d06010556327827d03360554187823b047a12a46b3821f196908f63238b3d146a0d0412a8c928477191c6aa8c9f1bb205e4254890a82ab191c6da8c9d1aa637140bc83410952247205ec0070c8e316c62f8c4f09be0c3c0aa400980ce002405e823b027e366a11dc0bd1b2a0c3c0338d970c9e191c1ae8d4f06822cf425482d71b5902f603380090476129402e840914ca0c3c0f482d11c4e104405e8073013e1a643df86b10dce08f41288fff032605d467280c902b529966e282d1895204fc32785f90bda0be41ac84aa8477019c004864f0c8e0d7420482d7016e0174039823b061e07a453286990f7e1ac4373823d04a23ffc168817502be056c06682d894cb16d487b8e2685a302dc32782999ffa3ffa11dc4ed0c8e36d46a98dc5068212a45d4400980e6001c62b8c7318b6317c02e8411061e07a404f86990f7e1ac4373823d04a209541298c3f18a601e40278009032602e4621809b019205d40ad4009861e191c16b800880cf191403380a9015e0a6469d8d3f1a5a01dc02e82d1228e352486682cf049610646948c8f04a208ea168cd2d00ba34fc03b80b1015e02a432285c71a8214fc2088f7d1a7e350420880af016219142e3853f00ee34b469881e900ba001c625809f0d3634dc3d686dd025a08a416a8cf08533019c14c82d10bda001c63380b1014617d42048045187610142b0836b07aa0eca370c045014619e217ac00718ce04fc6ef42d1853237f46ff841100ce172470380731b3a01740038c6701461d0c1dd83bf1ed237e214cc067015e02a42fc85ed05a20a646d082f50602344416a86e11b42017471080730c8a0c3c0f48af70b6e16cc342cf9104510bd614c800714ca31ba14cc067015e191405482f5049e092c12882cf219a0b44039829885eb019c2fc85ed05ea0c0416886848ccf163c33346858d0a028c4c7c409008a30ec2e54299995e0a6217ac0670362068c16880af0152191461a811b05ea32bc12742f580e619146a2830f0cc62dc471b42d180e6))))) (q (q (q (ReplayFast.packedGroup 6 0x10b204fc4cf09a2409a033c1a709c9019637586b4801700242fc85ed00163e1c1f8400b8012002c19a913f0016019400490810cc6011453f867880cb027c0b78009050e002c19e81b321023efc32786470c8a066c033806512a232fc09d84eb18350196004833d03660192033c00709be019a04fc0090016420469b800b00123efc04f9081050e0cf40d983351b7213b415486471ed608e4534409f80120a1c19e81b321020192005c009050e17e42f6800b05fa06bc19c913f013e002c20480bf001217b42fc82fd1f7e193c14c8009035e0a1c05f8079016a01142fc85f504e601b41008119075200b206ac72b0e8d027e331800ba2760024143834d0672028c05490ed0bf217d42fb800b0812011484e806d02720804074802d07161012005c2cd00160024143834d067206cc05190ed022a01dc0038c5718f6316c20b81e9055e094481e4067800e313c0b7864f0c8e19140cd8c3f02f22542005d13b00120a1c1a683391f7e43b40548067013e06cc03b832301aa06e40b98d25223a04e40668417095232fc00541b980120a1c1a686e1067105ce05881150c9e066c09c9041197e1a9435587bd0f321b1434e90f11f2606e206ac64f0c8e34c46e284a9028a04e427581992122252a033c00718ae316c2c780671905027e0048287069a0ce40d980b1014643b408a829700ee0c8c323864519fa33c461586891a360b6420b82af04a244ec680809f175e08fc5b986e90dda0c441a187ad0ef21cbc36e87450f8a08a41f987a30c3a0d9c1b485e0813f01dc322866b0b8e14fc34240098012199c04f866300120f7c04f8f8701aa028c036840920a609040a540d580120f7c04f8f8700f6193c3238fb502e603640cf814b016e096204fc0d50012001c04f813f18de01dc0d08fb5031605d47d88f87000e317c6238c3f1886016c01c823b01061a3c3df86990b6a31ca11dc00704a2095482c8c5a813f00240a980070476027c8398c671bfa016c09c807719aa031c0a28e0305ea06b4702869b09550bd6004815320e635746fe805b07d23ed204fc64f01aa0d740048f87000e027c6378dcf1ac2344409c8341028a386c17a81ad1c3a13ac2398ba285eb386c7c38d1119b6031c02d8d611f6a05d40dc86c90f5a1aa40878473214a387204fc0d50476193c1ae8009013e04e40a2842900b60bd405781ad0d3615146608d651ace031c239876e8a8b13ac34b83410a891a6e20b8fee8a8b016c03b807b0c8e15140b881751f711a5e6eb8dd908e62e8c1938b648a8b016c01380c5045e0b3434d810c85eb002406a864f013e10a402d807b0c8e3ed40b9819f018a02dc2a282f50d2e1dbe087869b8d561e6434e88708d2f359423990a51acd151620780b5052630b217ac0091f6a05d4214805b00ee0bd41a08fb885eb03548698dd705ea151483d90a51bb110a603b80d50c9e0d740048f8719ea340c1a084290f820bd479e4429a1a6191444482f50cd5027e03b8f87000e317c6238c4f00b60d0404f81ad18f6105c7db409f800e3e1c623805b00ee191c7da817503721b2c3cc869d013e103c20b84e518f508ee0048f8702a6001c08a823b20e6319c6fe813900ee335406381451c0610a47da81ad1c0a43d4255c473226910a66ae811507d305d46ff80771f5a16d211dc0091f0e045406a800707d231bc6d08dcf1ac2344409c82d5068208ec66d43e980123e1c2fc85ed0602193c06a835d0956054c0b7811500ee0fa43e08429014621d404f4429801203547c385f90bda0c04327835d0956054c0b783e90ede04e40a283df00da0eec7c3811500ee1f0443886970d361ef43d687490d5221d40d6889d02ea1f3c063842919bd22767c3811500f6191c0b89041018a0b540878da908e636b243acf87022a01ec3238fb502e605d406287ce90e301dc04f47cf8d2e1a6c3de87ad0d8a1aa408682d51b2e1a7c6a747c19f0e33d480e8d028edf12ac0a9816f07d201dc7c3811500f6001c3238c5718be311c62782d50682027c34b869b0f7a1eb436286a9059e310c06c90cb02e10b3e063810c81ab0354142800900f6191c16781a102e6009c84782310aaa42f2167c0d500120b3c6fe815321a636ec0b7858f05ea33e2394cf450d491b9e03683d902950b3e37380bf00120f7c03682cf05ea035238ec47313cd1b9e06a8009000e0bd464180070caa31ec0d6900681ab002406a866783423ec42044663800e318a06ac00901aa37f40038c6707be02fc03683bb00ee3e1c08a8d6b1bfd14ae208842887bf011c03d864f0c8e4222167cccd0b95035606a800884b301b4120c3df080908ee0638d730219035606a80bf1a42102208ac05b00ba33f206ac15302de3e1c03d800718ae31bc623805d00ee0b540338c830832163c62d9059219a0b3c128825880cf01dc02e80070c8a0a246398411013e1a6c3d686dd00ce08a40f181e9049e316a033c2890c8a342a004c00921a6019c17a914680cf03546ef80d50482019a06ac66301aa019c00485f90bda14ac11d813f024e0bec33381151bed199e14985f90bda0bec7ed82328477019c29580d5047514ae331830f01aa002432385cf1352001c65d84de81ab019c2fc85ed0a56198c06a8127027e0bec6fb8667022b04546f246678012019c29590d301aa17e42f6864f0dce199c13f8045024e030409f82fb050a) (ReplayFast.packedGroup 6 0x44a6dec1ab051a0cca6ddcf190e6136e61958ed11daa196a6dac099033d36ce143833c9b5f3b4c32b4dad89ea14a23bfc72b0efd36a627a90129b4b12642754da18c5615e431f4d9d8bf614d238cc4410e31366e22084689b2f122c6b94d9586e60eca6c8c60d1dd5362e31e85ef0a6d3616159870f058936063ae86e09af706dc2754d73888211aa664c5ab199135c630286dc896b133c25a4d6d888211ba6b5c327062d359e32286529acb15ec29a4d61813210326aec4411ab30e7c2374d55818213a40d38ef69aa70acc19482de9a9f1ec46964d49873e14ea6a3c0d902d5351638f8f1920d51ee624187b908bd350628185a09a7f075c1ad4d3b87fa12f269bc507005934ce2d885ca8f731d743dc86368ed31da4698c75908bd34b630a86369a530a3419c4d258f6218da690c37b0a4d346e083846e9a23141c282802c9a17110425e4d078546450265ac4c51969340e84a83449a0307540e280b499fb06dc2764cf5820611aa0c4c0f5031133c62418cc099cb04f40cc4cdf8a0614da66dd08b0c65335615485ce999b0ad418c4cc980ee01d465d4cc1a11618da65fc7b30c6d32ee27b8598996b10dc2594caf851a416a653c079017202d264fc01b042932661b5911e8d531dbc3544c9388020db4206468d8072016c64782cf1fae1a32647c18101050cb61a0832c9907183c10d4c7f8a12168263dc1a901be05aa63bc49709dd31ce05f804b1ddd062e16a810c810f03640d0818b02d500f601e808698df05ac7d980e7097931ae34080628ab700d403142f58a220bd22abc5570ab618021bbc37706ea1802633c06319da08920dcc2d503723e741114c639f3a043262fc3550ca50d4614380c106a20aba62dc1e5185e33b41114c5787a60eca629c1f50591313e0d780b498970d34157435386a6194a623c06318871a2c39c842e987f140c29a47c183d201d402e8ff920761f0261cc289055d30d620a8742986713d42974c3184ea194a615c1b315cd0bfe0f3823f05fe083a60dc5bf01692dc606b811e96cb108c1dc4ae7852a3bd2532c423076d28e628185a6931f108c1d8489d80624462444c2b5062521d639c843090e30b14383872f06851f462a783b88cdb043c781866c8f9f029405183388f9b3dfc21847cb8796435a3e4c60d0ca51f1e23981bb214e043a3e2c10f168a05723e1c36b07711f0611187bf859a0cca3dec673053d1ed681980628f5b10941b583b28f570f2c84f47a98d4a1c123d3c36b07a60e9a3d2c04f017209dc0cac19501351e8e14a833a8f430e5c78a85348f3f0f2c218479d86d60e9a349c039010608d4349479b8c9a0dc6399834486df0dc41b786008f3344643cacf990d351e4616e86fb8e221c1236ac25303ce1bec11f42ff8daa1ba20cbc1970ca50bde17b85f305fd048603881208f1701748a1408580ba02123c2c61b1ee11e0e03a90c08efb104c217477b80e243123bcc60d1df11dde0388a3889bf001c26f406380b2018a296c6070a5914be303852e82b701cc0ad422380ba088a043c071010d08fe03a823e82bb01cc0ae416180e60582041c07101050fbe03b83ee82bf01cc0af422980ba08a2112c05d0449089e02e8226821f016c087411180b60442089c05b02250fb603b83ec8593182c16442c78c160b1a165c60b0595118e304846288c31824230445f8c12117a162c60b0589090e03a82428c6b181431a46398c0a18e222ec60908b914c630385308a4f181c29345298c0e14a23b9c7b50f491c563da87148e6b1ed43c146dd8f8a1b72378c7c50de11aee3e286ba8cd31eb433446d58f5a1b52330c7bd0cc11cce39a87328e4b1cd4392470f8e6a1c3a37bc7350ded1b0e39a86c28ed71df43b5475d8efa1d72360c77d0d811dc63cf87948edf1e7c3c8473d8f3e1cf23a9c79f0f091a963e886a48e571f443c546758e5619d23a3c72b0f391d16395877a8e731cac3a946f58ef21e6a36bc7790dad1bb63cc87768d971e6436546eb8f7e1ce2369c7bf0da519363e6864c8dc31f2c32646dd8f861932362c7c90c991ad63e3864c8bc31eac2f046ab8f521782354c7a70bc11a963d085e089971dc426546758ee6132a00bc675002d19c633880168cdb19b400b46698cd2005a330c661002d018602c80608d3b01747c5469b819a043602d810c8d33182c82f46978c523d52347c07d1e2514de30785368b4719142d1424f80fa093a124c07d0491092e03e824a8d1301f4770424d80fa093231ec60d0c7911ae308846a897f191c25f45a78c8a169a260c6470981130e32384c2897b191c25e409b80f2026a29ec60f0a7914e630785388a77183c29d44718c2211c2236c61108d911a6308846888df184423745a58c8a16922d4c6450b51168632285a08c7f183431f46418c1a19020b6c07b02d905ae03d816a82e301ec0b8400b87ce002a342c007206119e63148f248cd70dcc77e466780923bc22fcc007190516d60038c7a8a8b001c63b44d1800e31ca255c00718dd10b60038c6a8853001c62f43f3800e316a1f8c00718ad0fa60038c5287bf001c62743a9800e311a1c5c007187d0da60038c4a86cf001c6334311800e31fa030d03500c10bd6287802c85b31e7c37a42998dfa445a12cc31b04f1090613b8652847707a403a830f04861ba43d686a90373017416a90c282e71b240dd41158e92)) (q (ReplayFast.packedGroup 6 0x120c2438bcc8f530acc3d48fb8a31f3cb432c4571872e15c28c6c37b0a69462e31b91418f621c1c3ab9140a3133ddc22f51879c8218e28c2c7091f71424636e86b50f623c648488634a30736042305181a0de1ec23dcc4350f7145fe2d58bb0a2fb007c10d517b8bc6194a8bcc4210b9d2dc65b8814ea2ef33347958698a2eb37fc31b51738af214da2cdc4fb0b66166a8b8c3831e1545be2bf85d2a2db125427447b981ea1ee28b5c3970a751ee630c87b8a2d3015c2065167873210328b2c70f058d458e24190a6a117422c76850a7856603d48538ed0a2c3185430f8ad2a2bf1dc43eb8658a2bb340c768515b87464566109853aa2af07742764ac98c0a18245645155834202d28a9c3a30819454636e87b120fd36fe02d8dbea29b0c9c812514b88c63ddc165514983ee0a2c12751478616052a8a2c1a103c1450e8568658a283117c89fc5df058d44f61858dea9b7318846dc50078aca401a890c0c122412b9e30c8ae6816f01e405b4f7d8b563df26d2c1d11b4938461438e1082b703340ad4c8f8072323a25ac43b09691dee018877aa223015c8885105835a44126fcc5ab1bf140b60d7902ca1ef0ca479d47a383661e8a167c05b059d30ee05f8c3a9fcb01cc322864700ee3f927d9c64702e200a43228fb3016210040d580088a9b153487b501b808a406a344c28b0d1144ee0398075199944de2139135851e02d2897c423193144ae1048264a2531224274512783ae13b2892c2850465448e013801b0435065605c8194a2430d5c0f0511f9f32018a5b8cb7102a144760f48228a22b014c0844ae7890610d423d40b7816e2b9a889cf9d02254446133853303e20862886c441097d351e0d68d4682431054090510b8a1a00b2884c54f205d12ee07384bb1e813eae7d5869a8713010c1df85230711441620f84b909c1440e28783fb0b4143fe45688c1041222ba87ecb9709062eda87bc5ef0bce17d42fd81f921eb0a1411850f380a2026a803c61709ea401c31a50f185663b92877c4f50aca4206840863481070604041445d898a10dc22e50ed8cae3b5431b50e983ca1e2a871cf490c71437619b8224a1ab09a415750d3869a0cea866c73121971ecc83f46d78dae083a041c25d0105432625c8408a18f14d4862c5fb08dd430e1cf85010a6943060f28222a17f08e476650bd8e1e0b2a857c6190c6d42a631a90a79e960b1a852c1e90f1542866ff907ea13740ec11250939dde3ee2725c13d1c9504567f981149c5738ac1f9400b801612aa7c3c4c51f0d3f567ea906aa1231764163508b8f6242263838fb8a10f18cc840c6a50f5d41ee27b85ab0a5141e62808536a0e713d4293506f8e0e0b2a836d0070c71419e30a8656a0c70ff42d04fdb84ea0aba721c3271e9939063d88e3f8e0e0b1271ecfdb0c7138ee71d8e411c7205e471f4e3b9c7638f40be8e429c7706040bb8e3aa0c308242d78530a0bf0abc2e9505d86360aa41b0505b8c560c1431f5055886a1172438c2b310e1414e7dd82c4a09b44cc14d504b86460c02823c31d207141061148f9d022140e63238652a06f0ca479d9035868640c639987da9ed70c7c04c82809b6b0c7c6da47b59eee41aa3a0c6511ed51cee0f2822487db1ed43a6438787da0e1c39d8740a05f10941d9502d8522449a815c0a7014a171a80ec05b20e91f1606681770f89406e05b806ca02f163c0f482250dc61d1c2dd50159a0213b2809c6c50ee2164a808c3e70b25401e3d887810a4d40162ee82c89efb0e0c2edc4f70a4d14be2eb85d91ef911562ed84550a5d40061fe840a8ae314042b84fff863e026413e4ffd86520d127f7c48d1ae53ec63058fb09fc701fc03e8fe28ae315c429a4fed80fe01ec2604feb8c5218fa7f4c4990c811aae3558fe78eba11727f1c5ef0b4d3f862d886589a9f1b746a74fdd8b7a173274ec6dd0f6218e274bce9d1d2e05e472d4fdb8f621c1c8354fd9858e3f5638787bb0c6d3f2624484689f8714a47ddc7530e153c9618d8f249f730acc1634f8b863a01e403d8f8a9f6f3c6434c4fb59d3205e47294a778c0a0cac53b4fb183ea1a627d6c60f0ca53e4e3d887070d313e4627b85289f17075c0cd4f89847216527c3c43708bd3dd603f807b1ee93df622f8f79858e3dde387875e9eeb11042614f718032008c10a4f6d899a3cea7b5cc8304fd3d563b887209e8b1dc42ca4f3d84fe3ce600c802304353c9603c807d21913c4e30d8f129e3b3c743ea4eef8e1e3bba789c2df0c6e19f43dd4f07856a3ca277ec03100c61a4634887769df3073c1ad4ef58c360ae41928f389de71dcc3ea4d319a621ad2778cd8108b93bbe3dd86349dc70a2c0fb82309dc33e640864e37850a389a0fec1fd03fe180271ac07520e9389e0f782309c4301740f2866098af0dac62b4e1f81820d5c1574e1d80ee105c7f94e1b835605aa70bc61d0cb138460608e0b834a02d2704c0c11c0f069c05a4e05884a0eda701c28304ce07c41244dff9eea1eba6fecedd0c6937e627b852e9bef18148458ed09bdf41e425742e38172398a16dc2db0bb20b8a6edc58f0da937662c783ee86670a1c1994dd780fa0a3405a4dd38b463c226e7c291045d372e06380cd1c9d37260728f40968b016c89a415b82b62d140874dc780ae00b26e2c0b3014e08c400e806c9b8306a406f811e9b2b10746ca4dbf9fc2) (q (ReplayFast.packedGroup 6 0x450e1939143062d3e061938f80a5db121c5a452eb864e0c4a5f9cbe9099e2fca59ccb3906562bf2974c1650985037638a87d481b7036c06e8600a347126c31e4b258c2a2c920e6c1cd2345467634c832723394b9e15a82b315e14b9630792e2a52b4a548d252e3863e359a8cbd1970d314b86046819aa5bf112425f52dd864e25da962caa9099e2a9a865d0cb20cd115e30a8607245a115c8a84bcda58a10225e2cbcd178a12145f752db970a12145c952d987063bfa96bc2c308c14b56104925aa5a708dc1f385988b2713dc2c952d18c5a1582967c32906854b3621b843517414b2e1048964a5931f548d24f218c563c82963c49707c92c9630f862116494b1620f8c92a58740c432c437186520dc48d252c18aee18f295fc49509e14af62668cfca577074436c522b886e48aa95ccc0b090a4a345ec52b7984a46a68d48bf6a56b10548965259a4b214a2885c50b22154ace1ca8404a55316ac30382090d6a3c6439a92a8a563276c24189e6a4cf0dec93352038bbe12ba8bac7390d9d414e30a91749a9f16ac3038d4e9bf3414c6fc4f918b563e426c2d2031b094abe1f38404a55b0acc3108772950316bc2d58a80a55715944fd4d258c363492954cdf908b20b2a52fc5af0b56297a7c8c6331dba3e42953c6290ae618fa952cf7708c14a8e89686ed09a94a8610489829bdf187c21d84cf1bde196a94fc095033d49ae2bf926aa53b133433f529b82a6066277cc3091df14a6627a9138a3f318a48fc5297a1ee4a5679691e8a2bf457c949c4f70b291bde104906104ca1bdc3c4529184124a3e8298f909e8b1b1427b8f449b7736ec163528d872a49a2945c37707713b5e76b8636a5130f9c1bd8404a4d7126c9354ce582863392943c0a709c54a160f386690dd242e2678c61919e14a0e4ef8569138d4a0630d8617163949fe2838214a2a702548a9527d8566186c16e527b898a307293ccae11572121c5615277898a2ea293ad01b028d49ce1fa8404a4e349cc9029270a4e72fa45fd8485178149c65ef8481181d49be0d281989d3b181474e526d80f601e40ce4f298c36186457f46a38c163ca207cc0f90d4606ea935c3090c8549a6081849108e1489e0819226a35f10cc2ef91aea3a7186424291d288cb17c4232863ca06b40d432c5267886611a2932c4cf20cd498e2b09261884a0ec292fd1a5065240d28d7d1af08dd497630d91d2a4b741fc76f87b10bba38fa92cc5d920a5495e026809aa4ab3eec6d652498b5e4922929c9590b5e2372928c48b09d1493e2b190eba1d6172a926c20912d5492e31584931e8549261048d84a48f18b42868600a48b013405d809aa487133c6075241812a46e291fc8ed098e2b52660c605198148f62b589b4a47708244b44cdb8c0a336a911d223182d48e676e8632a46f18146a7523583261032919c5010ada14d2918c4851815236e2d585ad11b529262d58a489b0b182c6c24f958b66478c7ca8e169e933d2431a522f8b62410a438c32910e148b62d58dfd0bb547f614b91fca45710ec5f84fe78b5e1b723c3c3831efa3f9c3c352298412258277fceff0bb5489e0e7819e8a2f145c7725225886e3bc2692c2b322723492911c4cf181548860e78198a43f131456a521d8afe190a524c5ad1491474686c91d0a437100421085caa43315fc24d86429ef33de423151dd81ea13248ee8df8a42f15a42429216a313120421a9188a42f18dc90ac7b70ede151a909c20920af13d430b9056a4230acc31286a4943716ac2d68a1aa41f185c549520d89f616cc2a34d378a7a14dc1d18d36a417158c2e952098b6246ac2e752078b6247c286cd0d90ba543ae87585d29e8f3d1c2e64da1860e3682902c483090e2f22778c6091de1480e27b8609056618848f4870b0e0a1d4c35284511bf147de31591f6a027404c7684e418c2a08241598e410c6d480610485af23ff03d416584c903eb18240fa51fd836e0d1a8fdc56b1ef947e62b991f7860e18fa790c4951e4147d62418b22a3ab185c8ea51f38b62173a8f8c2970ba147be2ba85caa3db077427551eb841247a615982c4a17b42f432651e78af2172a8f2c20323ad478e27d85b30b2536166c2864ca3c303d48c551dd8f0e1e24387875d23ba0b2287ed0fd1745462e297918aa3bf120c5665185865246128eec5df08c1476e76e8638a3b31c4416e51d78a0215b429b51d58aca18d289fd13f08c1474e3058cc09b03360423151d18842171a1b8c3710fb5473e2d586dca39b120c4a050138566390273dc14305f939e627b85ab202539d673a8e7b0caa39e28e5c0a70801472683582c705662bca8e3c569140147160ab892ea38703fc0164f4b9e9618e28e0c61f099e19fa19dc0b1067509b6136840ca37f00a42004d1b8742346a65fc71f0c2a32fa8dec31b0f912b8e302860715c530362428c0ca3770ca48ae51b9874210328dbc0270052093c0598400a32302bc0589190a36b06ac19c51b382a633328d8c0271e8146be07582c6a35b0e5c6b051ab852e0d1a868d0d10c6d46a62418c0a997716ac65d51a786f635828d2c621065219628d1c1c10169468607581530339467e0e884eca10313ec30b9080a33b3cac4444f078c163c1a8cdc32720fe3c9e7938888a33341ac8cbcf4b20fd4656210828f2321464e0ff81f10a6d4646127802b0801432e86587d4979b) (ReplayFast.packedGroup 6 0x250a40bd3690b9507162b1847f27ce25fc40b80f51176279c9f281c49aab174c6aa84f0a7d303d445f53e78c22275a9f2c1db09e12fa63088941159a03d45f453e38c5a0c0218cc2b504720c629f0c4c90d4512de3088eea86f30de425b8400a7bf03ac835847f1e95351e2618d4709794f761cf8468a6d3109c9b453db884e107c63f53d98c9e09e410e52d58c2a16bc96a53d78c2240e29eac0c701f14f4e921836d00114cde02a84689e37415421a8f1a9d4b0cac15c83129ce7142499b4e719ce23a9473953d18dfa0a6a9e7c5bd18fd4f3632881989ce306047394b43830205dc7384b0796860cac58353cb851e093a38dcecd064a1c6a9e4d0311ff94f1e30484c90db94f16245863c9d373a6c691818119193a6e0be817719213a067408e549d2b007c0364e819d2a05e474d4e739d0205dc7394ea582fa3a929e1ca05131608244b946ff8d961bfa9e0c0cd021d4efe18e819a86d33ecc1b453bd8c36186458653bb87ce12f29dcc2b906294ede0d6816aa76b19cc88b53b3891a13c2363cfcf0d8d08ee72e8e4d1c9e395411d8e56a763012429a821aa75f14042b78536a75b07dc145822ea75710741b983b885c3016c02e82e08cd33f7c334843d1ab14ea61fe84c2a74f0a4c119525b89ae13a292cd25b0baa49629d2c0f5274713248c550afa09a018a33dc67b215d34963058d24a74310d43058d250a32404a9cfc4cd206d195e30b85b30cad3bce779865aa73b191c3e446a98d52151a9cdc5090ac10d7e8bc85bf0b41071e0e3833106bd4e662d88cd4a72f131c36e537989ee1d4c3b893790a511c9e18d8726a72b015c7154f458c0e3d1237dc6210df53c763108f1d1e753ef60d28fbca727155462b535d806603240bb815d26ba018a9c8c3731e12374c28483b883ff092c12481ff0b410d2e1a58652a71f140c2d15389a7121cba9c6c2cf0066447a9c5d05121561cbc9894f2d9e5a41aa9c4d0ab27094e1e07a8fb8a70b0ad418a5383873635929c0c4c908c503768d280dd1e194dfe15a86a4a6fb1c1c15a91af0d494dee15c832505b94de69498203046e09e29bbc2a90ba54dd615485cca18b431429d537383660cf2041c55d1eb100e601c8082a6e3026420545938b56164a949c5ab252546562ce91948bb716ac2ed40b7836602da571c60b15c53fa631583071fd143c630590f0a1df181c877466f80b619ba7e9c0731fa54dbe1e0803700c53f9e3038fe69b0318246c042a7854e0a8405a536d81ea41aa9b5c48d08d5340e6818634a6d30a2470451ed891a47b26ddcdbb262537fe6ff8638838b13a427881c51ded4d9e03c807f08154d9603d807f09854d8e1928342a6c314141c98534a44b1314912535f9f7e00229aecfcf0d054d6e18e81d7033d4d6621b8460a6af13342754445888211147a053558a0e084429b5353a2924d442b05193a326093a9a8c5bd0b8a093a9a7c31f1f594d360d08f40a69709fc14082a3049d3e2627d8f88a31f0c9c8c78698a69308e46b553238b824c8c2e753478b82168a130c23904c14d162668d7b06894b6e96d8483090e2e1a12ac42904aa0e2a9a1c2b526594d0627284eca67f1174522533d84a60d0a99dc3932673110c23753378b7a168a99ac25311114cce2d884cd0cb94cc61cf840ca65f08dc44451b1a3620922715c07f1c554cb61938314843b10a4004821d07d14cae05080ab055d0a7614e93298cd6102296fc16725bd4c9e141824aa16b194c85a819aa64b138c26047fd81661ff2991c2830512168a98ec50323ae16f470185a2a44308e41894fdd8ada3f72902d20525053ea60578fa8a0bf40ac61c47fd814e0aba12acefb0ffa09541f9504583563d0264fc027193d3cbe0cd819f00f63e9c06c904500aa0024715c36d00593566063810e869f0aa4140429da0be183c18e829d0ca6406c3318e2b069e3cbc2fb818f1ab138ae307831d0ca60024572c3e70d090a7682f922105391b36146824e87bf2b9450f429d863a0cfc80d81750c1e194c2fa866307d214ec2018009069a0d3c21483df037a1b34339829d043b191410e8e2aa443417c18e901b0c1e4c740eb86530cc64884990c13d09e14c7e2c7823ea63b417c18e901b0c1e4c743298663027a49c42a2531da0be4886027831d0c1e194c91080990429488618e92211f4f00ac01386471e823e9c0589243a21e002260ed24318391c2638482c4894f42ac89c84a706294c6e2c484049593182c564531985f204c41805317831a063c0a8505fa0be48cc6ca8404a62b0a542e34d538c42354a761c0bb1d854c4e19383449a83140c6a085a703e24c1237dd1e90df6354a985c165097d467611c919ca0bf0264985856d23ae014410a808f20be00ac988c0b307614c3e31693010c014c361938ae8a5ff00cc031499fa5fe267a2f2d2ff0bc92e7e5cf832716c14c2e1c883b4a6134c0417c5307a05e3502761d02b0b9d2b96550823915c93b067618ec0a60b169c2e08248832306443295301857e4c02981c119029142063029080a6030b0401652ff86520cac4d04f59852608c276bcf5900112ef630a8ed69707195c32e861d17060c9c5de50ed8c2a43b297ec3270cb642b418b4ec39d86195475c52fb82ca07040cc52f99d9e00b407f846aa5ef15a44bd52f5833e06740e08f40a5e7133486552f1838206d2977c0990811)))) (q (q (ReplayFast.packedGroup 6 0x103c70ec3bb188d385601e80211a0e50843408059083a108c70a8e1d1c495086617803ca803500401e860f224603141548d87006a44f416681191a2e0434781868700c6507601e80290036183c30883bb074e383c1e08e22a27b183489e5401854611fc0108e7b09e213a42118e08a0333344647ce3f01dd00f600d803d1876323a73dc9e71c7f1834a00848313fd323e155801b007a01b4154860f2246008430686110546172c64785c3016a045c73d90191c7e0f541ec830b1aea37846f5852313ba281424189e8a03315742e54e7ba846157471fc5e30bd617a49f182fd035604e40744c8f8b962f2e0148729884a0ee201ec03d18e11b9e2418bca807b006c3078611007a1e9c64786e705521d3c08c8c45059a031401085cb26d231e42098729021900f637382a90e9e046462282cd0c1e448c62880c50546094463480431c7e31f4291810d0d4e4064369803d187a09ac62c81e7041d38fe3a78119188a008401385e30bd638fc2ba823106020bf47088143026a31d4620842301de11cc63c4e3f8e9e183c3068581023200842f185eb0c1a18442aa830105fa38440a1842318ea13a49384c8f8dce0aa400d874f023200a430785e30bd6183430883bb283a0e9c2c08c69077a31d42aa8e7a8dcf0aa43a78119188a0b34307912318a2031430686e7077650742c0810d0a7e1ab419b855518aa079411446e785521d3c16680c50dce035c622810d18db21d4357474f8c1a0c2c63046e7989a183c8918c5105520aac15186e7284a172464084150e9e1d2c215474f9902310401480210bce17ac2f48251201a40646478c3d04d6168c62c81e7047e163c636841f0b1202d425c811701d11b9e6208c4d09da31e43be874d0e9e3f7c365801b037605dc71f8d3518c2037c3734e3f8c1a0c2c1668119059e3114a00814501ea38fc68b848315c11f3630791230f9a00d4a1047cd8f9a018aa12c0210bd617a477b81b1035a03a2a10c03319854d4e7718e3704fd2ad6a149421284a50741dd86510b9631c47068ab527de09fc9a98408a85350747145425a83a50941e38e28a84f106c7e25425a83a508463854238c1a0c2c6f847418056007c3a05421a83a0eec155806d00963834a0e8e290786388c0a28de6a83b50741df83bd078238bc63e81451be150761dd941d20364fbc70983cd18d14fbe02893eea83b172c1dd860f0ca21844151941d2836102413f859d06da0e9c00e824ea6a716742f385e306d64fbc817801d26a5507670983cd079231a470781451bc1506e307861100ae10249cdc36d074d4cfe2de939aa61b44949d68e728ed3072427744ad886e1da425652298b5e0e0c99f5105864e0ca457844e189c23a8405a50d586524c327f1c979245226fa00cc5cb0b7e43642e980190c7a3f8c70485f109e2136c27181ad2751006624c80191e1e136a26ecab920d62d3200cc5cb0b7e43642e9801909ba06b405a80bb21aa441420450d589ba06b400c85cb0b7e506c27244dd8b9650741fe84990b7e43642e9864521aa1f2200cc019004a4f9c26e83a6a83f02fc7b4541d8932136aa0dc5d309b23bdc05d941987fa102286ac4c309c617c42fd80a30c7e169c18490d4a82f08248ce53e1886a120c22f53c981ea4f826cec39b1b3a3f22992c39f26cd3ed69e490f69d4302b4054807f00f64c9274cc0790042006403d8109026a066a73cc6071cf136ee15a8dba9d273ed47494e7d9cfa3a840be8e9889bb02b40548f7509161372257c43b095d39fe0be8e7ea82b1c1c8f454139ca6148c72f5411861218faa06c07f00fa169a233c467074d502605680ab0cf2171a9fed0990ba546068c0907ea18b0e7c86251658bb648b43c485d922c9243648684c916b14fe60148447276f130c9db84bca47348e42ed53f587ea135c25e53eb8c8e2dca9f3c07d00fe28e28acc3a522b14e2628382111a914b0e19392c32625447e15b80ed058d1536771854d0b4543be9c493129dbb183ca064e3f81de356468b4be9852a168a55ac3c7079a4ff4706452d9dba14b24a2c4cd1a75213e1fb85a08fdb1e04227ce3f0bba14b2077c0ef13cd07ae899829e838b44042b0414d83ca07ac16240ef81de11fc5f481d1038a4fd49f38459089e121c07a93eb21de24a43f693ff128903ce30d8eef23d103be5f481dd038a11fc075860d0c224fe4077830b157e2b4c22c8487029a2ad2077c2cd27f211fc5f481d1038a03ac3068611157e2b4c42788e908b2121c07980ef156a053409f8d5507a631a4686911f022105360a68de107c237c29fccbe9038a1834094940915a6116424393f915692fa65f4847f09e22b32a07d24d13f12fa69f380f5281e4fd424389290db22fa2a07c0eb08fe0714a07860f1b6a13c49268c0aa81f11fc278860f0c1a302c60792590b5e36d4531540d84e6085aa05c5dd058950263088abea80f0d7418554058c1e012410d81f1042e194480d866704f9500e32883db1876406c13e54018c22276a9ffc5751aa943be27a86170c6a43bc3d882c30f0214b27c7cf8f0a4d4ff602b93eea7f70f141e58e0ca7f337c41e98de0a7eb18349fa53eb8c1e4fac56753478bce4d1a9fbc0f512653bfe2d58efea7eb2b4c306861117e203d44a44d038c36340a9f9c95701ea2fea9f8c48717ed1e76025879ca7df183c308879ca7db02c477b53eb81ea) (ReplayFast.packedGroup 6 0x100c66c41a3806617ac2f182a90c1a05e4185815b02620c0416680350c1e068a11ac5eb0bc60aa430681790616056c0988301027a0b340b6826b006600d43078cff1996068e1678f030d0e018c1dd8ab50aaa16020adc15b055218340bc830b059a05b4135803300be00f4308874b0eee05240268175031e068c6978cff1f5635420d1c16d00be1834154817902b600cc185874b0eee0524308803d009a063c166825103ce068c6ad8cf3046a348a0d1c16d00be1834154817902b600cc185874b0eee0524308803d009a063c0ba82cd034634247d58d38834700cc0f3816d00be1834154817902b60524308803d009a063c18582cd04a2068c68b8d43046b1cec34d41a38066079c0b6805f02b60524308803d009a063c01a8251034633bc3c186e90dde40cc39c8063046a2ad20d1c16d00be1834154817902b60524308803d009a05d418582cd03761b247ef81a28ef713c471f4777859a04941768c5b198d1d2e0ad82a90c1a05e418582cd0066017c075814905da1d2c2788c8e8e97316c6d3415b855218340bc830b02da01e42f185eb05560a8c0a1812902b607247de8301108644020dcc0750cdd06360f382cd0d361a9c356900d066e1e0c3bb415b82f218341548129028604d418582cd02da09ac01982ab04a206e46708ccb197238fc0f3874b02ea063465e869b02b61ab418783370eef334c174869d198d1d2e8909145034a32f40898cd30e771a9c8068782837305e430682a90252050c18582cd02da09ac01982ab04a2323c6e18d1703ce031c08686a7201a02648909145034a350c3c18e0082f300cc0b6826b1b6e079c01a825122321a0c34586d30e72083c0bc8de10806378c6f3841108560eec9f741798a4637c42e48de71bea0f0484f416d806600d4101803d0ca20aac154827f02f2018c3408fd703723284306830b0e760b34642816d02620b3c644416d8e76321465880ef1c7e13c40e8860d06160b34094816d19121a6c646473b8c1a0c2c166813d024a04d46588c89034713c40d141b982f21dda0d1ce3f022505b603e8e1b034245140b685e30bd61834185814302520c0492d910082f3183430783bb156a16040198179185e094434841798a7e155464b8c2f19da1cea019c1790e9606e43bd81790e96183c79c803305461ddc0d18ca926de1a2c39c842b081e104c7048cb283471d2c3bb860f0c22015c0d187a70b95068e0bc874b0c1e015c10d81ef192e102479c803305560a8c21081a31c2232248328ca48ef71dec3a5817903711dee0bc8cad0eef094477e474b82f2094464a8efd02f23254038805904a22ad42e48d831b1e1054870877682f309cc0bc874b07760f043bd474b812e05e4139826b1ade01d402c874b1b1a172461a8d8e8e9705e41398079006600f42b1874b0b96104c9b48d88809b0134084474b8c22026421581090e9a330c81992fe8e8314ac2c783ef8e9630dc1f7417984e6360a019c17900660eec3a082730ef74fbc6be474187764ca20dcc3bb28361032019c2a3055209440198d83213a3bf4656403382f200f4308825103721e540198d5f19521dec0ba8181222a335a019c251081200cc77e8c908067183c02b821b03c618441338741007a094462191151dfa326c642803300c61a0434586e50e7208fc3be87ab0b0632cc6468589093e4d72621c65104a205d40cd877b0f561d343e6d03321ad1eae3be842b19661e7e20781ad01d11e563088d4b1afa32543bd81750302330c330c055021106e60bc82731afa100c0bc82731afa014401e86111afe06e403180331986026408441b98822310a0bcc03702f209cc6c183c100c61a2c13988751b0505e61bd840c81d3183c32882ab1a0e38cc03c8f3c807b183c30682a9224600f407480d701b205e4185813d059a06e46c38cf71a4e1a6c35787390f3e360a0dcc6110c1e198400d8029074e03a430682a902f204f409a84f107760c2c16680d7007a03140dc855b1c7e1a043458fd70e7204442188d128cc300f4154860d02f20c2c16680e901b2035c0dc86611a7a343434d8f030d0e4fec2ad4661855218340bc830b059a03a409e813501ae00f4062860f03720f142ad86810d163f5c39c84f11c7e044411a8d1d0a4627e211ac5c91a261eac68f41b9855218340bc830b059a03a409e80d901ae00f46a1941d1a2e1e542ad4179807a183c8918d7502f20084683840f0052006c3088de71c4a0e9c6f087cd0782310a0bcc0b101d2035c68280d91a6a183c8918d75007a017c01080270bd20a8c0dc81b31c2212fc0a782351bc21f340bc868103ca3f5c6cc869b059a423a11ac0290036183c30883d1074d05e601e80210546009c07480d70c1e448c6ba80d91a6a06e47088d5700e600d402c80c500521f3434086870cc208d41b281791bc632841dc8f0904d639ca3e6d36f1bcd06e668285e30bd60bec6ee822f1b3207940dc40e9807a183c89187cd198600cc07447cd807a00d4074ce150bd617a408b80e90552183401e805f0342051c18582cd035a5004062861109da12741dd87cd00c63b84689470181061c023e6c03d07761f3270ac60f224600f40108d07081e00a400d8e151b06330c0198e1d081e183c30883a71afa0f04a10cc4326dd385630780211a0e00a400d86111c2a38941d39420a84b1a046175421883a1012712c03d006a)) (q (ReplayFast.packedGroup 6 0x37141d94875817e02d23cfc0751ff11e563ca87c70f3e04a60948e5a8f8f04c472d47959cc604b420884151cc239ac03f8373275619ac3ca862d0aba01a4984479f82a20bb43cf8e5485c70b8c3d5c411082610547308e671cd60bec9d5479f9c720b342078e65190e32140a882f105ce398c1e590d725161a0429f8fd1044d1e56207807f082610547338e6b06e60ec40358c2a8f070dbc6e3477b869a396a3bbc11f1c991d2e21285ca8e3b07dc0f7827b19161d2a106c1ef003a394c38e820d00d91d2e0b685ca8e77395c7298e5904f6094c4b6471d83f607dc72b8203014e02fc72c827b04a61c741ed83d51cd214e4a09896c8e3b00ac1d846e587b20ec4053806c8da70bb472d46cf877619aa353c6551cb91a6e03a90a48d27395c346cdbd1c9d156e09f8e5a88ef051472d43ed89723c221a0c4151cc50c3602e878b1f06078c0f482510d1e395a17ec001001e319a17dc1a708463d842e280b5034e108c0ed84e2859f19ac7304235a1ae38e20dcd0651c99068e0968e5a82f335149c2415b87a64422046c31f011a067a099ce711d2d04be5cc832716b5049e0938b0506562d02093c329064e2bca091cb0706520c9c57a40c796060cac59f404d98ba0d04632403d87da14aa019c033007a01346268123026a050c0948c4118ea31140778473018e31e2091c033009a3182074c5810b95013601e860d055203a41858d57009a050489e404d85521834074830b007a355c0938d05009a334407784731bda031e0d380c681d300f4074813f028a0bf46b140e9807a355c07481411bd503a60268cd1007a355c0778127007a355c2f185eb1a0a0bec23981a51bda031e21180e8809b00f409c81331aad00f6019803d0c1a184415582a9009a0b34185874f018e011c0368109077605d46f381bb10ea1b3a063c2a90c1a0134166830b19a209440638ca103021a4a063c2a90c1a0134166830b19a200cc3a781b720361b6464783d9227901360db8033055209440ad812f02f21d3c6388c45009a051c62082e90d1a031c1678c65187a1a9c1358273201a316462881e703721e0c2078413189203a40d68c78809b178c2f5812f055200cc0bc874f024604f417d8c4502b600f4328804d26a608ac0d180531905068e0ad82a9006605e43a7865126a608ac09181b704fe4d442e58575034606cc07493db22910136308804d031e05d47d58c4882f3048c1558179008a012c20641a38c1a1844276849c82f30f64036412f824600cc097818c824706dc27881a302f208d409190191bd508d60db81a302f2056c01e86110296011c0848099046a1944155935304fe08f40fb93510b9505e60db8179029d068e0db803303460bf463a41a38272068c67081b705f9068e09c860d0552056c18582e905da06dc12882fd1a2e068c70080c7059e09ac139901b0d4e1abc6e18d870776403439c81e70f06350c711877d03721e7c71642fd89e239ea106c20d02db10940b642358c1e162a0b6c0830aba40a20adc0330bc617ac30682a904a2056c62a816d1b4e36641858139025a0c046638cfb01de1a342398c971b56406c05b820d87b6172a0b6c1451b31056e019815b02da05e40c6c13118c105e601981b718ea13c46308125191e31020b6c15b024604b466881b702b604bc278812d191e37aa0adc15b00ba06dc01985e30bd61944306861105560aa4128816d06160c040bc8c45187a01c43468c411d3204f42788c71031a172464084150229063663a85cb18561c7463c41798bd6178c154860d02b605b418583010272051412881a3036e19440cf860d0c2213c40c68179191232e40c080ef126e120c4ab4179836e13c402e8251191e32140bc85c9187633ac017812082f306dc27882ab04a2172c2128f6101d230ac0d58178834732c468b868d19c106366568cdd0d1a344a0bcc1b702f2031c3468e9b0f8e32ca0bcc71d19c505b601985e30bd60aac154825105fa1d3c6508d050d1a3344023806d07aa10320adc1b70066178c2f582a902b605b417e874f20361b644cb416d8bd6179c139826b0402178c30682a906160c042e5803304d600f421280e9035605b46228c591f3e31220b6c079008a406c1ea802d06e610120adc15b04d600cc2f185eb05520bf40bc874e82b706dc0ad826b006605e40db8c4518b231c40b68075082a04f46df877b18e905e6022940282db311462c8c71188201d420a80c70cdd056e2e480331902406c1f186d91cf638c2019c03d0c1a0aa4019816d04d605e418582cd02b60ba417581a30b92316c02c8d93031a368c6d880751e064ad20d1c17905521834185815b05d60ba4166816d006600f455a855b0d023f5c62d818d8c2233ec167869b198e34ac0c7804c82b708d403a817902b604c40b68033006a01640c681a30b92344c68f84151ff240cc031936f07764fbc68641a3846a05e40ad8131031a342401981e700ea05b401a8251156a34742ad86810d06453c37286d3081e1e0c10780e919de148c0d68d0d1a32100c20b8d0e831b00cc11a81e700ea0aa430681790616056c09e82cd02da00d430182510346334c0c68cbd0e762ad4673855b0d021a0c7e286e51fae1b4c20790b9021a044c106820f01d20c34068906b0a3206b43828ce308ee1a9239dc07500b2172466e8ceb082a436c7fc900d206608fc9b7858f19ae) (q (ReplayFast.packedGroup 6 0x160c1f6869d1cce1b7c2698f030221037e81d8d152239027e00a8323046e03140a980df02c2127c0df80e3013e398478485830475027e06280151c9a037c0b08075093e06fc0718e5505aa027c7338029077214fc621911d1cd61b7c17d90fb065a39420dfc423083a399c2548e6081c70054726805b046e038c71a86f5005206fc735873b0a7e15646e98e610b1e16ea071c029081e038c0dfc55d0771038e2078e6b08324e4473040df802a393403a805b196e44b406f8e55081e00a41dc855d01c30d0473540df8d6640ec0f482d50445005601480151cd61ca400a8e6b01c603846438c850aad00560df80151cb20a0c1428e571caa1bac36d80df0a7e402206fc6eb037e005472c82851caa017406f8e4f00e6093c86d473b80520ee2375c0df1c9e06fc00a8e59050e39741418e57061e0a1472a81e901660314014900d1f9e090c0b085830b1e127c2008e60802b06fc05980e301c200a46438c85002a154e72a855f077114e66a690d6802b0d0402e81bf01be393c03980e301c200a483a86730a72397400a8e390ab6445c728401581be393c03981bf016600a41dc83b10a7e0eec00a4539816602940098c87190a312c734855307710bae730853f275506fe0df8e5d00260cf41758e5a837f06fc07180e1190e32142ab8bcb037f39ac0df8c6700522d92127c419187506fe73585391caa017406f853f049e0d047358e4f00e644b465b86cb0caa399c9ed80c50042004c05a84e509c6127c0ed81611ca20c9c0df424f8a723954013824f0da7395c1a0869a8a731b4c29c455f8ab2157c30046e38052316229cc027045d0fbe02c84131fe61d2487c41fb882a3984375858f06ca0fba041c02b07724eac39483b5081e108c7308e6b00ee1b8c72a81f703f6395c2d4858f01060f6c1e98e391cbe0d941eac3ef21f1020e0f78e5303f6399c73483d51c7200d404143d59cd2156c1ea83d909de14e4a098c228dc701dc2118e670776017458343798a82089437187390e75008e01380130eee105429f805b004639540fb8e5700ea41d47f986f50e9216ec2c78e610d9e10aa011c1e30046004c1bc807500ee395c730828303e2107472988751c7208947e8942486f3016c20a81e300263fe481d822905aa396c72e828721a50dbe02d874306de1a048198fd7021a0034380837886df321c642936f1cbe0dbc03183bb079a39a42aa83b48e87016c0008003006a04347298fdf1c6e157438ece6b0e0310547fc4431877610c2375c52b1cc111de212801305123d8443a438983ca089436d83370dd60e247338413203a0b3e03b82ce87131094532912f0762153c72f8363071239a2113c98f036b0dcc1b5840683170b5488982268027062c71c80130776398c0518e5b028a39947b483bd1cbd062e0098e6301620f2c1e0810f836a3992054c3d90cd5004e0098e551cc602a42098e67036639740d88e4d035a372c636818a8153398c23b8e5d035e06ac0d98e4d1b96399c0548e6508e6043c38086ae815302a463044779cc611dc0548e390e3a004c72a805d0e8639340d88b071ccd1d0e0098e5500ba1c747fc903b05aa08a4008866e8e3b004c72a80b100ee01cc7308e4f06e606a40d581ad1c9a39747338c4908e60ec41ec8e648153398c0548e6721ae1a2c380c7390ef911de29f84771cc6004c72a86e580ba1d0a23bc07718750bce16a90c0836b326472f41a18a1216742b040a9802639540d881b30151044e8328e5c815306e472e4083879a0682009c013010638e436981128107020c00980590362399c88c903301524eb472b879f023b104c73140a98da6004a041c013015e02a46438c85006a00dc7298e5f03de08c4117862d05e604743c14013836a39340098082836b11dc0da41a18826453a041ce51034a39740d38e670342020c341c6551cd5068672881a51cba068472781f71cae0c3c0e489aa8027004c1bcc16d1cd5004e71c834100260de400080030cdd0de6009820d22320034770420d80b23e5a0dac1130ab6321c642814b05ca0bbc106837701062ad438085d0822702bc106822e80270b3405180af045e4eb411981ef1cae394c03a80130e3a1b9471c4013859a02bc1178233041a004c2aa8e68802706d47358013059a15749d340139c7202c41bc8e53006a1e6488c8e4f0d021a0c0d68fd70dd6399c089810d08e6004c7328c991cbe0e247314379836a0de473541b59cba06d472781ad18cf19547334c65a75a01d472b4379815e157471341b5836e042c0a981b500e602c42d88e39190e3214632802b03f607bc0fb8e530772157c7e281f908320de47304c659c720d040668073015e328a627c78b1fe6001488d4c4b9ec202d414390711cb11cee20791071cc51c760d994271ccd1b960fb81ef052214340158023003a156c03685550dca0eb41ea8e69189e14e4a09814b0e3a312c39d43798b460de2630c4771c7131662ae872898ab06bc08f4701850a1c0411843c787760f1c1d9836b1cbd0a2e731828b1cae01d41498e6b00b602cc05784150d42436c3a38fcf0b76163c32a8e611cce139424f84b91c9e372c18781609893016c16a8c491ff2409c81d801104513126006800f2081310e20c9016987b0cfc0df4c3ba75639823d1c34d0f4530de14b81b716832bd40614b0788261d0a57ac0bf07b6174a55ac3db0aaa) (ReplayFast.packedGroup 6 0x321472d82e505de02a47298035229e0f3407340a983de1e0a041c02f1c9a397404e90651c7100be3e38e631cca0054009811f0f2a0b3401180a7013a38e46438c85079600bc72c80c102a2031417882e71caa4a2c29f8084805f027401182970252030a011ce63010600bc72a809d1c72008c72f80370782453c17e807705d5008e0118e5700fa020c0178e55013a38e402c801306d602a47fc80771cc2107405a828f1cd6037c29f86cf05f9037e03b8e61083a00bc72a8c57104e150473440a981be0ec406f841d1cc201dc1da853f0151008e7318083004600bc72a809d1c720164009807503d21a6c71a8ff90a7e3f1c819936f1cbe0dac06f8d95205e0ecc7308e6b0166163c7fa8243067e0c9c3e08e5c81bf027471c83bb0f9902a6041802f1caa027471c8059189d020e731811d1cce00bc72a809d1c72020c0dc8e5d082a10447358e6100fe30aa041c01500261e5408f402f804600bc1499042805f398c0118297002600bc7b080b50222008c14b80de805f15540414023813a38e472c80231cd200bc72a855501c100be72c802f0026039471980a9081e10747298e6103ca01dc3c540e59cc6396401780231cd2027471c80590026395c03a900920760cdc0b080e5016a103c83a40e59cae01fc41480e51cc1058672b8075013a38e402c82890e3903962a5854f0b5239ac2c7882c8153398c72c80231cd2027471c80131c66444420e8e5f1cc200f601b83c1007900be73180231cd200bc2e48e6b0a7e02a46ca8e61083201dc04e8e3900b2039414182af04ce3e8c72940e5804639a42e48e6b0a7e02a46ca8e61013a38e472b80e51eca397a072c41901c902a60118e690b9239ac1e98e631cbe02a40098e331cae14fc9d58e63082a027471c8e6101cb0d942c783d4805f14fc0118e69002617241528e6b1cc600bc1dd83d31cbe02a471980b51cae01fc0fd40a9884610747338e6100ee02a2017c013005e108c733877b0d4d02a61e98e5f013a0fbc71c402f816a00941d94023813a38e4011853f037e008c7b080130a820394735402382c239ac00980231caa068c71986d2804702a40b08e6b1ec2004c880840f002a0ebc73181e3005e3c04115802283c7027471c8e63079a311a054c09d1c7202a40dfc0e11ca906d60fc8230815305847358013034638cc72b90091fa21a0404e8e39078e02a20d1c09d1c720de40f48e571c06079472941619ec2004c072c2890d6102a611a809d813a02a473581b5084a2bd41db409d82c239a40548e6b1cc63d8400a853f0aba395404e86fd0e0640ec39c822503c607947298049005a0dac1b98e5f1cc20efc295409d81ca395c0548e6b08ee39642ae8e550a7e06d4731855b1ca2068c14d8e4d04a230dc0df8e530712027473241bf8092437a072c0a91cd6157472a853f036a039434d41b5815239ac23b8e59084a3d842ad8e51002602d4149828f052a395472b8e5d03d206d429f822520760a620dac55b1ca202a473582951cba0a3c72b807508ee39641498e5500ba398c88b86f91fe6104473083730e5102a62d881610b95027604e855b1ca201740b08e691ec20f245838e67044e2bd437284151cd630ac2188e5d276a1d4204ec1611cd201dc04e800f1cc20dcc20e80a91cca0f24215874d2076345411240a980ee02a4730416182c239ac1ed81b5221105861ed82cf1cc610540d18e4d00b604520adc3db0aaa37141db41119cb2109420e8e6b1cc208c40f781f71ca6376c72b408381061642071c4230772038c73283cb00560d8c1b98e6108223b8c7ac8e570e8239aa071d12f01c6397c9d58037007a3982071c3bb079a39a42aa8a6481c344947318e5b018b0b3417682ef05ca0dbc726409f8a0614ea02fc36b02b5005600a8e4d01c6027c72a8e5b05aa397402f80c50a7e0b3400980e10222434c72c411180be031429f869b1cae005472680e305aa3974166830d022201cc19f868c82230c3414f800f21361bf2070c28d0d36395a04fc05f01c60b3400a8e4d00b6009c84793ad045e396472b82911cba027c71a83250f79017e070805f1cb90386062853f01c60b3400a8e4d004e0b5472a828b045d017e02f8e39081e008400980e5016a0a5407040e595ea089c73184131ccd017e02f840f005214e202fc05f081e038c16680151c9a1a047e88e63082a104c3d58e6b1cce039472a82d50222397472d87a301850446062853f01c60054726801305aa402472e8dd71cad031601483b9002a3934062840f083a398403b8b451cc60054726805b081e108c733841d1cc201dc7f98681005211cc1da8e6507a20f6472f936f1c71038e07180151c9a103c062841d1cc201dc33740e38052038c1d840e7a72639a2072c4150dc639aa071c0e30d5e1ce42188e6281c7005472680c50219037e2ae85d0810b0bf4042409f80ea005472680c5004e027c72c80df1caa0a14071866f068239ac2ae823081c70a14013913081bf039400a8e4d05aa07a404f8e5900ea016c01480df0dd23fe412185b71cd611dc7cd8e38813f0054726807500b600a40718e61013e395416a80e501be3fe42088e62813f027c072c423084a1a0c733409f990a321c04f8e4f01ca039c2af873a81c7027c72780e701ca00a46438c85083a154c20e809f1c9e0054726807500b6031401481e905aa037c3748ff90486)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b32640ced11daa469263cc8c70aca230a63bc48714a12fa61468be898e3109c2e74c6d8ba6102405d8c668bfb06b420f8f5b0052443a2f9c5f30bfa1582633c40921e61012540ca8114f616b46144c658ca2193c1208271081a14cc2e94c61a3ae15b413885d298b30ff463f4c57863e231a627d3dd0bf63522625c15321dd312624880e686df0dbc1a24c479eee3e1a621c237062d30ee55488e502ae2a5261bc6071dfd306e30d90a897f724b42638bd0979718148484b838372173a583d2f7130d2bd6193892a834710840d146ad864a0ae430d87130e5e0b7c1a186ad1ab12ad627484f1099a2ad23e6c72f0fa60d143e68e428d5b3fc43564ab5836e3ed213dc07904f50ce683e8338950b0a5419c492ba19a0d12084c029003e0422479d23d137d21d630a90a88517055c263828a905b2a0c47980f515d5205e02b85330f4d1cfe39f8327065623d23e6c1b726ad1ed63da8f868f972a548288a848f8f390c85693428f8b408c2ec932c8f7f1efc5de47c1864a4ee23dfc7bd064e24323decb970992247a3d5c585047d1e8e1c1810c8f3f2e6c2d98b9c8f3332fc9a14795935a16ac4d8446788ce34b23c5d17f17691e0e3c1898885e30c9415c82f121ed1e0e48980f516bd1dee5ad9387121d167e2cf86008eef3cb47214751840645323a6c17726251d26193905286274ee418993c11f3a40223a1c32b1e751d0621d84cf08f11cee07e8105005912b626284ac8e3b0fe49fc42618b5a09820c4c4c903110e76248839c8487179c12142559f9a0952381c6451b2109661548258806300c403146fd892e4f920e3c303038d1bde32293ea835306a47c644578b56115a375d06717051ba63048cf08d57182435546e58b56457a371c5ab251d1b7e30c92168db7123484b46d38c9e3cba367c5ad25211ace30592ac8d6316bc37b46af8b5e44aa1a7c31b069d1a9e15f92468d3b15ac8e346938116459a347c36b26711a362d085a7084a44d20f9c05303e51a0e0d58dd6897312e42c442438bde17f42fa824281ff041c07f910a8afb15f41cb85350bde468a2d4c39f0b234d8429a85fb0a0e11bc68d91c2846308c471b85070a6d07c60f893ca8abf0aa4873834e88db0c749eb439d820a0e74236455b845608022acc61f064e42c4818865a8aab03ac94d45538c0a45422a5c6291ead14e619293b902ee457223bc1b7052e4342233d0952625118e23f90ec82230c6c08844318ade416a215c0f5270110461d380510811102e803837b23aa1ec49be87ae87df0fe41c8840a87db16ac2d78a4a87ab181c3048bc2879b140c14e83c9872e35921e3c8170ba50ee603a903c875f01542334389993e44521bcc2b505910dde0ab93b886e71824698436f9e6e0b721b1c61b069718148464341865628f219bc2b922710cb63ab860b25ae44e2186c60b0d8a19343a9870f06190c562d782090f021c1c186d40b0a510bf627985d51fc2168a17dc0830bf64ea2178cf1d0fa61f6c38390ab0e6641ac98987c526590bbe7c98d2c85db3c5c00242eb85ea169a173c29503660b9c17590c909490bae0d98295185601ec173d3bf06710b9627a86230bc10b8e22083fd1a8e11ba167c5ab25b10a661cb853c8523159430b901e85173d343e990ab0ece480c18a40038832000a141c3770761099e2ca8f550625093e18d93d684870ddc1da423b9f022bfa11ac4d92615089e0158249049a0a3c88142258a22020a111c027003608620d0cf09034239ca0fdc7810e0e401429441f98c163bb20fbc5c1183507ae1d0846e83c716f48f741bf863e06620dcc27b232a10220d1c36d080105860ed8c7682531324495411d80fe107c7034113863a34fa088c2a906b1043e0a9830f09860f9c7ca410d899203d43da846281cf0e5423840e5873611b42fd8d6481c716c49c740e18b624dd206fc2df08e63cea032cea520a208fc032815c818b08e475240c38b623d1a054c571053902762b58530811b06cc271408387fa169a017d27b17f5008e14a8e0a802b3b9c1574013a1323b9c84e4005863a0d72001c3651bb10006011800105c6027400180c30045000e0028001005e393404e8e390682398c73584130006399c72a8e5b0f46044a002c001005e393404e8e39059a00147cd8e54800b398c001c09d1c72104c20a8e671cd6157407140018106001472a8001005e393404e8e3900b23e5c00180350cde394c16680c4800300bc7268023014a027471c80150026321c642807500e600040068e571c9e44640fb8e1b0d021a3c7eb810d011a0d2c3df40058152396406f833f03d6027471c91190002001206fc083004602940098338800b008c053809d1c7201647f98ff91f2e1a0481d800521ae08941dd8d768153020c0178e4d013a38e47cd8e5b059a0d34054807500e61a4a054c0231cc6029c04e8e3900b23fcc7cb8681006e1f2c0874083813a38e40178e4d1cba020c8328e548107020c04e8e39015200d472980c583de008c052822e8153027471c80591f2e020c0178e4d1cba02a472a82d5100902a663280838106395405480c51cbe005403a8e5703ee01dc73093951ca60034166802f1c9a027471c810d1f3230ba062c0a9001a0004166802f1c9a027471c8e6307823b8403140a9813a38e402c8ff30d02398c054936f1cbd02a604e8e390046029c0508015190e) (ReplayFast.packedGroup 6 0x11fc3e3817b122e13a4266828b0cb62e243e98cf10e0e03ac7dc8aa282f70ae423f861b0eee1b243ba81b709d61334850865b0aca1f4c3ea90ab0e2a3a949dc82dd02f61e647f385ab201d1b2615c847f0c361eac0db84eb099a428432d85650fa61f54855871503763a9416e8a4f0d911eae7da8ef508e624a23bbc7ab271636c45e942f19a5a414c3d887af099a42ac1788dab27721ddc65442f1966e46ec2468d7a84af31fc5748afb04ae3b1c12b847f05e21eac98942f18e5a3b4c1788e4284af414c23384cd036e2c3c24684ea819b06fc066825724e211fc63f87c7124e1b9c96d847f0f561dd2559c41b1f051dd615c861b068a24ac7da92c31dea4e2c1b7872f0aca106c2398157215613547528775149f40ec80446e78dce2f0a493c47f124e24bc48b84830f560ae430d834512563bd41b7872f0aca42ac18947c7956a2cda3d5c1b709e11e6630285530dba3bb42b187d3052e161683491a485e313342744257819a342458540cd837e31fc3cc861b0b0a18dc3d887af21561d5c3889053177a106c5a682b920a23a9478982e105ba01cc06681e904ae1eac8dd82f102ee05ec5a293e117811eae30d86370f6218143de8b8519823f9c28a87ab20ee4f022c2c7990c3631fc6969053177a1ec43d784cd083642ac38887c70572414475282e105ba07a412b858523760bc40bd8e3519823f9c7e387aa8b0b181448b8b85099214545c342579a5a1eec3999053177a106c3d88bc3125e2e349e383430b0a095c1dc47c7966e33f48dd479998fe2ba457d905308ce13340db84ed161d044e0eb8ce3022636cc0d984ec8d5b0cac69687b121562adc1778e411112080c3568a4e837f06fc4e645198b564de20dfc1bf03ae26444d18d0d0a311ab611b82588a33075c6de41bf98fe2c340df86ad0f322e2c15c861b0c0a2f643e3847f020633d46b984331572294c28c90a094a72f442678bc88f8f05d4178479998de06fa3bbcdb9257a119a356c1bf18de2d320dfc9cd169231fc58681bf0d5a074496d8dbc8d5b0ae40ba86ad15660744178847f09d6133478e8fb50eee4a5c10593d48d5b0ae430d817503a20bc423f848309d61334850865b1e3a15943e987d521561c54189937a85e30ae47688db91902119c78987b1083642ac7e9932c837f2f0c5c68abb03a20bc4356847f09d613343bb87c7252e40dc075815304be06fc52946ad8c363b443cc90131faa1ec43dd815301d642ac39981bf064a294a178c6ad1b7a11fc24184eb099a0bc26decf731b711ab615c8605098a47043268fb10dba1a8c3998725064a1ab25a4cc7f161a2d1c5a68b37169246ec95e90529b6f02640cd4b0d961e2ba46378afb161e07445858b0d09063dcc3a44dab86563b4c8118f3b099a36ac9dc4db19f6a4e2c2668dab82a644326ccc32b02ae359429090248a333bcc28c92969acb055c2638d649b27075c00243d586560ae43108be1178e0f5421b84c51dca1b747ae84f70fa6408c5f28ea5046e0bf26bfc0f5215135de19582b90c2a18dc78987b10f5e42ac38893a1062649f234dc32b057218546408ed10f621ebc6dc90ab0e22106c752869b05b935967ae902320a12f4e8e28bd2825304a449384c9098e2efa63fd0d515f643541958b36849b19ac63f41fd83fa0932693c2c50dc61c2c2b187711a4e4dd26afc2ad0b9d356e18d8f50881713d430b86050815356611c8cba9697241c2638b4a9aaf0ad43674d3f9a7e25ea6a8cb531a5e40926a6d1e91f72080c69cc0eb1a7135161bd91af1a4934fe10489629a7b2ba45188e41152d34e66da91fd1ed534be6978abc9a6b0c7c85d4d318bfe0a0a697c20914a9336e0d5926e98df1234842451b8c320d2a28bcc6f0981145630c84350572146c28b85150a3e1aaa28dc619086a336c31987b10eae0cdc28d90549a570d0c11b82971ffd349e2d885929a470c743e44d1f8932421268cd27108fe425a68ac3e7279d16269e78580832b13a42788bcd01720654633801f0b1104a626281289a1b11fc2784d0989062c32682c56513a12d262418b4899ff10447874cfb85ea1802679d3f7178d33c623f8d7325b5038e11b80e299df0ff469d84c11dd211240b54ced871e11a203dc0991ed60a8c1558db5033a01ec97783f707ea4d2c013934c99d708ac9684291856a0a42671c31d201533762668eca99b3077436c4c6b9fa231aa192c325267a3b3265fc31f04f1306e1598c1a8cf7120c33d84c9197d145e28b8ef099a713249f04cd18c521902665c435210d331e83185fb1a7532fe2419054997b074c9704cb993aa28142b38a089967158c9bb4cb1873e431a0fac1f5058e177c8c14cad8af2124c6c540e58922039264bc2b50e0e1a6489c820309e614da531ca6309062962642d40f130507be0f78e928b17252c267894080f701ec8aa41ef9cfa06040bb8e6e82b7321456a4049809207bc2c5806d014a029c713815b2146325a654c91702ae2e22652c07100ee39da651c1571bdd3236767846e8b17162c64681ef192e07bc648458b8af6162a650c43b1729326e32386011933112464c41bf83a206fa64cc4470059325e024821b0a024ec2648d0f51eb2174225cc36d097132360f78049072e086a2c5c0490b15322e27881a709d1322688a86610a7508fe0f4823e8a23144412385a2990f01f489b4c85899e)) (q (ReplayFast.packedGroup 6 0x6cc09782b18b8a022a097c08500d206cc2b18007075a3d842e88287011501a62b18007075a02142668f610b9616c42e2808b0362069c9f182c107564c04034812f02c34ac4876412f892e4aec96386610291022e27186fd01690216003844b080e0ac404285090b7a418a042c2b1000e0584042822b045a112c30a8f61075a022c34982970c6e1eec39987af0ec21ec4383876908f225e44dc855711a23304285869920a611dc290812e8ed311e43de46938ac617442d885578f7e155a23cd0b111a1022e23c92df016a022c34983f90059142e31b87bb0e66195466083430f1511e608d850a8563001c22581610cee16c4158847921d917ce2de85ca82c3158c0b04557977a234491b83270f15142e0b292f088f3133c4f84477886a11e2225c5632562058685b8160810b001c1d6816125620214203c3230ac634cc5de4085800e18b47b0808500d2101c10fc21f05f102160428647000e158c7b083ab2416112c2f585f3260217141cc86530d263f6c206444b800e18542b183ad02c24ac431b87af0ec218b41809319021604641f2844b0b620ac457389da8897158c7b085610732442a042c007075a3d8433b85c5010a01ac03480b502364f8c203c3ab2601021600383ad02c24ac433b8f61241602141d58407260202ec8b34085877618b429f82cd2632112c7168da718ea388c2098084889718b498c8545075618b418085570232112a203c5630c5a068400383ab075a19dc2e28f61016a046c9f193010ba60abc1cc8097080d0e865f9906682c33d842b1849702c2172c3b48776856326e45de8327134d001e23b89290cee16c42e180070bfe0b0415f82b1099a136c27190ed035a11fc44584691c56130a158c007057e0b0415885ff0cee18542d8892908ee23cc285847f21da2ef450d83271a161e647ec80eb08de0e84715450b800e17fc33b847708d20dac93040078cee16c449484770c2218b47b08007099a136c8768647088211fc2858600800f19dc2e1892908ee18b40034a51949e11ac234838f0e75293e2218a4f1d9d001e930844306d6001c2344a4f8e760e84238450b8a1a142a518c4e3035a130a141c5fb01fe11aa003c6110cd60ec41418d0b003e1a3c00380091ede286c725450b8bf6142c39d846a925311dc260c48d0f6911de49786770b6211dc494408b8982059404580b49437294c499c56b13f1022e20484bd0116326223bc6770b6224bc87684cd0c2a23cc2b185d308ee13b2497c7c71392120c4e3492d8ad626b2494c8f3177a249e19389aa922f13145b6490780663ea2468c90d0f2a48da446ca1b1311222e99b846a8f8f15ac3dcc48713b91ed67b085631aa91eae0f9846e8f332a5c2b58a9e825704ac27647778b8a02d23bac56b24611d1626488ec8dc7133c721402383b6008a364c4c719451ab626487b88a2b1324262894c89bb122438c43d5866202d2178d1a5245e4b3a145cf6b25de358402b939a837f033458981bf05162f7c5a98be10db624cc15c8607178e132455e8cf305e2295469785af18a50bc61788bd70636191c32985e9157a0ae4303832b0c424e1c382870f1da6408c828888902a608dc25f84c304b22f3c26683e7040610d4172865f1a4e2f8c2d8824d17c90bc615c86070c42055c21b90510e3e1c8c3b9876b09ea13dc1788cb4851703341458bde85e32f8c68a8be4851706fc0668be105e231bc14542f196a6044c55e81d7063a2c4c19582f11aa2054c990819885e3191c5a98abd03ae2c4c15c87271dd617a411a833d052a0a349ba8259268e158c10186e317c90a2e0668bc716a606fc55e81d717ae0a2c68687b4851703345f08b53037e2af40eb831d16260cac075819902a635443939045195e448c12c41bf819a06fc5ef423f8c8a12da0dfc0cd17222c4c0df847f156906fe0668b9116262af40df8b53057208fc2468ab4847f24cc5f08bc719e64f2408687b50b560dec5eb8f0f17c906fe0668be116262d4c1958335037e31bc11f41bf8b5616bc5f28a55037e191412bcddd1dd508fe0668abd17222d4c19a8b1306562f84445888d07aa2f5c32381bf1bba3ae47758d2f186a4a520dfcabd17222c4c0e8919f09e2133409e92971b6a34ba066c1bf019a264411f825708fe0a2c1788b4d17b214546d58d730e0a137228ac9cb0c0a055c6b285ab0b5e05bc6ad8a5085e306fc0668991047e095c7b089a3065611fc8f684cd09e242842b183c6851706fc45b42579a5a1ec43d790ab04ae0a2c19593b91b56055c3568bd285172d3c145824f1a790a2e69687b10c222d2c7f38a310636359c6a78b5084af241c6dc84cd23da24b211fc0cd1a32264406681bf04ae0a2c69687b121563a94828815702a60ae43d787110c360cac16e8db9177a106c26682f1047e19ac260423f8c3618140948bbf19823f9c28a85ab047e13543a286ee85e31c1c5e1938715750a2e0df80cd1322095c69687b10e0e2d1c9c38a9684af34b43d8892f120e0cac5de85b119aa42ac46890511d4a08e47f38153046e24c417d812882f70c6c6b340cd837e31fc066825702f60bc45a6847f0c3624b436484cd0516196c5e887d31ae61c1c26ec0eb09b91b2615c861b0d92414438f87250e2a1f6c06f8bc88d93054c0ab910d17a10bc66968b4d0f621ebc8558dab277224b40ab8bd082f7095c30d8c7f05e2) (q (ReplayFast.packedGroup 6 0x236c95880070c2a18dc3dd8733115a0d0c3c588f2949332cc06141d983b20ab45a0490d9d022d0c73f8ea2915b29243de936312191e6630d920e8187030c3cc80850ac60a648a9927f0791030e3cc80852576030c28547998ac6030c3cc47cb98761f2a333d3ab256513062b289c0880f404c55540c38982030c9468084818702142b880c28743183c77340c38982021495d92b1010a130495d83a111b6158c5de8d2d0f621eec85587330186001c4d0896b160603145da43a19ec2130420380850ac647bc2e98ee90b62170c78b81c3063a0e84323930b02ca194c046835b19ca15a610b8c851b0d0e8630a86370f5e3b4c1d08bbd122e0cac2b44407880e021495d84c083a7029405180a703a60cf41764407810a15c48f785b12562101c4568df6880f001c203866712663d145954a4995d22c624b2c1cb071124ce4998a290b5628aa499c5ad0b5e2cd2479d2b1246d1dd61f68a491771199e333840704721dd246dc0070bc9234646d9252915b2ef419587948ccf001c4c644dd94be296c2d68bfe898302142b880850cce130445684c912ca25ac24487b48983021426088d11182132426389dd13f213744f948d1810a234423f8e41115e13244be8489130523463da86930f8f2cdc4ed44c1810a001c45884c90982265c24486928ccf199c3e383ab12d91f1e2d685af1405199e33387750c360214660847f0f6a1a4c9584775800e2572333c085246e11fc3da86930cce260c92482b30d46230407a89dc8ccf101c33384c08d274acc38c8f088ccf001c4ba92a9133115a600389968983001c4c94407800e2672042c08511a215a2042c667010a130420392828983021458344078eea1a4c260840716191dd626089cc8d37132407a8f7889831304333c631053a15a6042844a898302145838085250602140038569090e266c30d86370f621c1c9c388c2880f429c45b4351875a35ca042c08509821f1a042c9cd0f8e3d842b18775126602149aa936106a2199a042c7750a7e32cc2b58abd080e23cc042869a9267158c55d89328eeb158c3ba8abba1861f1a3bacabb08fe1ed43ba4b498c2a196257dcafb138d24be38287111e191f1e3e38563025624ba59bc4c9117d2c4e2f2865895f712144eb4ae9899223f2497c7c70c620a742b1866b18d91f1e49787c715f632cc29f8ae91579033631880cc961b001c4c84ae995d223ca57dc0070c6215ac0664ae99a5a1ebc76990f71902106c19487110f621c1c4c2882123d243a493e4abd800e26623e3c0070c6203343e38abb800e18c4066856b080e2aec4c28a0312da0cac11c8f271a592aee00389910ad6266209bc137027a0d6a55bc39f0a792a7e30c861715a12a5e52c84c514d12a161c8853494a702442044053809e014c0cf41cd839a067a3a2c7451585046e1c9811a925b0e7c29a47ab89e64632231cc9909790e968f184cd2775046e28083a50115012628183c8800f158c0038a530092001c7b0856302364d841a8846326aa199e767873b26d5118e02485630b9616c486c85d302361b6c79184ed09e2133423144d998be13b21c4c4d909d90d4600d83a5125a158c9b0860f1ec214d42fd85f50bde1eaa08dc0070ac604ac08d43398392051a095c60f0b96174c095822b084243ac66f82711acd08ae15484091dae30c2095c5d30552172c307923323ae170c63083910ca60ce4921411b800e0124318829d0456158c2e587b50ba61e6463685b108fe0a2466f85bf07fa08c43338a8502360e241a8411b823613940954a859c3e3dcc876435185ee0d440a3422ba3ae3d8c91991d700ae1404316860f1ec2158c93193010456172c2e98c6d193616f42e1909919251ca6181833102360bda024c0490e52001a52acba309062e5a49bd1cd126d294e1cb8c3f0ae2172c21290ea8e530f2428285630ae21ca42e54a1b83562a12496cf610ac614f429b83a51a2124a629e83911a6d012649480491ec924a602480070ac6090c29a48d19ec2158c9b0839f196214d40f0c5070e7501263168631000e48cc1cf9271093a475c2b185010722498c02485450c1e015c7b0822b005a036c468829d260624a405380b103c124a6003923307220ec219cd10f0672174c20482731f51234691991d700ae140431685630722498c115937704291dde2e5877718d91efe69687bb0e661ec4855832705de4cd485847998b96474463647778b6240423b4c5af0b5629f234ec2b118cd1a4e23f87b48aaf3d842b185cb0ba607dc019905e800f001c22585570abf125c3da4557800e142e95589f888f30c74913447783860d6a225c69d1a0a1a744e741ff83fe1692203c92d13450f969f489da800f001c18183e50662046c33b855d05ed0f967b080070ac6172c2e985c31e2d0eb62208d46875716ac4b8439da4762602158c0a3250d068618d855e810b12144f440698c22191c2208600800f001c7b082b100d206cc04291ee80d3001c8f7816d000e01a4158862d0ac60e740d5910d03424aca12ac00b04a90ac600380691ec219dc1ce811b05610e7600380690cee170c2e284911ec2158c05a806b072a0f92158c3ab02da4f8c2ff839d260108b67b085631a0e174a0b0c88b0059022e3088ecf261d02162e182b080d301a41168085099a001c7b086770b62170c0458161025f125c6454069810a001c7b083ad00d2) (ReplayFast.packedGroup 6 0x18c40df8c0d0a722de248dcd7f17392416042846691b7406c140436d81ca186c042836d0c6a1ec43dd87070e6635344c4436d8c62236c0e886e7257602642068db509e24bbc1b683ae91b703945da419589920652443c4f7245a2b9c83d487da46a13c2406cbf7098a305a3deccc9250a32ea3dccc17098e254a0c9c0ed18de0e7c185819308e11eae5a3848516a91b9e95d829c8a0f0a741e48bc10a0e454c5e882148da7406c63982808327064c20644078c3618d43d887071f7203ac5e380f285a7477c561428b8f721b9a072c61b01ca021431a87bb0e661ebc76982f0841f02641458d610da629220cac4c5123903b69929389149e4f72072c20f01ca101c30d80850c6a1ec438380ed032a0b4c2d689b7278e22d2169ca11119e4e1c5204195880e0214072820f01da12343d585f7088206547a840ed8c3618d43d887070c620c2c3de89b701da203455340ed8c3618d43de89b70f5e1d843db876f0f62181421a848310fa03b426488e505a624142b68c9690fb125c2bd8ec48f7b186c31a87b10e0e12345f088870f7a121443e8aa6910f1c1c551887d968247a23deca95091a3b142b687ab086617ec8409159110e4e2476747ab891a4f7239bc4970db2101427486d1883e019a2abd2cd0aad083e1078407010a186c31a87b10f021c1c39b86d10f562e2c55247aba5b62efa39bcaad12424e1c5cc46d18776186c31a87b10b5648b43688737154e2a94241845b19811cde30d922d0c6a1ec43c0907b00861e4c66484f70b561ebc3888605056608141b182e12272236c58380cb087a1cda368c757211223945538cd31549083e0728407041d0a6627b852724ce1a92107c085041e186c31a87b10ece123414c80eb1fde11ac238843306f648b45d28aad171a2eac55e848524ba34942c38cdd09d10a6630d86350f621c1c3028be31f7216ac91688e50dba0dec2638d9b1551083e0428c490c3618d43d8870701d62f8c54a8bc881cb039420380851d920a6436887bd01db186c31987af0ec21edc3b787b10eae03b45538aa3154a2e4478540ed8a26186c31987af0ec21edc3b787b10e0e18147dc91e90dba080c01f85ad23ae0b4c9c380ed172621f45cd84fb041e2d2a169c91b12320b4c49146d1853225e4042861b1d9218cc5e187b0841f152421e8e21029a1b441074299810a186c76486330f622e8c55580851d922cdc5d841939ef6064c8248b7081cb101c30d80850c0a2ee42bd80e514aa18cc3d887bd0532080ca0a8aa7154a2a543d5480da70e246a072c0e52706041407e880d1a212ee6203861b010a08ac52a86330f622e8e3de8bb10c0a473a3c5c5ab0695101e2038a430f151eae3ab843520aa1eac89c4b9186f60b4c9198aae94874aec2b8478b8f16021420381d114864aec30d844d25b618cc3d887811b6a2ee2521c0eb14852e2e7be8aa29487186c04286050c6a1ec43838b8b1f72290c556843509ee2a5489c4b8b8c361c1c3c98fb9155a2a9c2418b8a8f17021420392bb0f1631bc96d478b8c361e2c5c886330f621e045dc4b9183a236d23c5c61b01d6040c8498aa4880f101c3c585718c620a72203c78b010a186c2038a550c661ebc5cb8ba3086a15c45d984fb16962aaa3c5c407010a186c52a86330f6218145cb8ba3176210d427b8337167d101e203928d1d91101e3c58103218a080c203478b810a186c31987b10f261c1c3c08bb10f1613dc2ed907b06f6080c5a18b909683080c62749419282131c6024a43954e290c5a08ba497c73ee45564be18af636725efc6350f621e4c2d584f7245a2b9c76f4a9585662a525e4c6350f62181427b922d22720dec5e44325a3d225c419289b097af26644ae92d512e92f4e4c993c711612f468d6829c979f2b9c2ed4bc988663f225e3c20321892f0e38391e917123ee25e0c57b05312efe30d86330b561ebc159925d160e26da5dcc9bf1fc641ea54ac2b915292e4655591eb148d2e2e2d58b8a85a710d430d82d297173e4427b923915cf080c1bd8b4285a713ec840854905a62b9a5c4c20301d643121bac3b506ea11a25c3c48d1e3d2e16305937e80f70c7c03d4b6d863632f2225c44b19711d0630f8740966b14346754a85814e2cd2282c50515092d4e0398ca4808b3fec00d8fb30c9e191c022804725e92d3e305937c81bf187c06f466981a219a25a6c5ab1b0908c6142823085cb181c1724b4b8c16484258ccb1914e916a699285a8966b02b49f64a2b810a2cd496a8a2a968734d4969937086ff0dfc27c852696830acc3674b378c721ec4383878109ee35142ed4b1998ee296258bcd0103312c367b08d54960f181427b922d08a21a92574c935098e2f9a47bc8f70992131447d48f7962e131c47b4abd9242131c5d54abb919a131c51a48f396364f1c47f48db97264f1c48d48ad922613245af455799422e4a233c6050d6a0d2c39a85d50c32186c2938b22829f06cc6d940c3829e030c62a425797f213244aa415181ea4f8206bd1f51635030e0a880d7029d02160618085045712443494163836e119a061c22b0186001c2b19377066a236c318830b1bbe095a08bc163022e4bc2116c69923d22bca115c0c30456028c053822c845723cc05880c30ac64ddc45685572416172c210822a949300cc32948f3a49e22b60428571010a157c52492b10ac6236c5de85b123e2)))) (q (q (ReplayFast.packedGroup 6 0x3a94828823702a6055c17d839c9197232c46490ff01e52c2e1c18b0a83bf072c0ef438789120e1a0bbc4cf1bde05dc7da4b918f621eec38390ab0e6603925c6d06b0d3203ac28e8b8508664daa5c5c0f50596149489f4b89846e4baa146c0af051a0bd25bfc0f517952df696a88d28a1b3d849ff42bf8a1a0afa5bcc6111acd110e2218cec86270ae418947a98c161ea253ec6071f1d1f3619387cc8cd3016c33441cda4da0732009cedd00252876243852e852328ec1488a7c931b0acc15a898c941b28345078a1d142a284c15c84f50c0a120c66542359f164fd411a4b71a7320faa28cccd50b6214625aac5b114ed0d561aa8acc96333eec8304abf8aca261c924899a94bb25b42b2896e870f366c1c341fb990a14c46d68adf20fe1ec496a81fb08b229723d5c63124f24b5458c4005839e00123bed1750ef91ab63d5848325d9180618f86ac8237183c3238f750882366c353811a88c738ac23141e18c1e18040f0846a926b30345ee490d97261eec39987b121561c1c55f893501ca2d522adc43b1709041e00d810725e9036e06d8c8883df07bc71d8c5b12190afe15f855a83fb18b412581fd016634c2271cc7109c52d1e1ee84f096830f74274452f81ea14bc8a08632967703d49529386959b173c2788c8b03bf077c0fb489d9e964e1a348c69111392ae6566848515712ce60e481db03ed2cde8b5829c963f26544fa8969018a26a258ac43511752c2e243845c9613158c66f808495ff191467d4a738af614f2537ca730b5629ba57bc13f09e12bb62ba85d0947308dc1f38a3895cf0a8c2e74ac189ee13ec50049d988764a622c9cd5d0b250d961b284c70992276255ed2b113fd22f62b18c3f0109015e2e790991c06103402b88bc927324e46144aa79d86026a54ac4f31a410bd60fb85a2844f0bd4113802c94af2a54a06492389e6248a469c8d30992131c52b4a958bf64d9253dd3ab080929e6575848315d91f063e08a491d9929561ee8f0e91a7234c26288d6818f44140634a4f90823e0a524c23702a60bea520d2291481290e1ca840c933f13342d88cc6846b08d405a473f8e7e249411d867b133d1eb66ca87ad0b4128ae206939b18cd289670285ca9447120449e484390860eda49fc4c5099224fa033c06709e124e65bf823914f50cee059833a8d8b0d8c59544558d8a3604778875308a9246e2878227844e246a11dc23b06563e0459d434b97b24fc46124195832a0d2a492cb39064e0ca457543b3876640bc6ca80b303fd248e98285a092370fec2d34919a7a61032482cd95260d240e01483a691eb19ac9e748f3803e0ed2473ce73271e160245ec5a30b4a01fc17a405580aa0e9a14fc29f226644623f1cbc5182a300c2408be48187030c1ad472b8e561d523c1c56f1fd51d3605990208d5b191c7d64593a18a4c941cf933b081a013c64693890136029c2008f10897313a42028c8b1f810e1e8948c8b14f10db61b688eb098a239a1b6c4c9098e2b021b2c8bd098a22e21a5c919098e2e52192c7810f26176c9448592859f14545fa84c7127109065f584c9128506fe38e930082cf32ec949836508320e1a0b1c167005903969a1874d20d5035e07280d7037e2c2412089031312021483f87bb0e66058c23f84f109d206dc2668347245e432a0b1d3a5163e1234278816315ed090631881bf0dce06fc0e880e501ae2624515831f013213b4206819b09724bba0bfc4872749035e167817f01ca035c32580850c2a18d45e987b081af185404280e502fe0b3c2a985ad01ae232c5118a0d0d5a289206bc0e502fe0b3c04286350f621d5c38387af01ae18c4185812b0af615b41928241151623e49b68aec848315ec3078483086a4f8482a882d06f6103480d8663048214ec2798b8512e90c9658a8b1d161613ec2d986de859f06fc52180d683272bf41678f2911ea18cc07a87b10eae2bf49f08afe82ff18c40df848d0326035e1a580e515222c140bf864b037e021459186190c6a1ec4383832501ae23cc0e8836d0dd328a43df8af286db36d407591c8864b0d2c19281be869703940428bd70c2a0d2c0bf80e5010a0db412884f70c9618d49168edf0f621ebc1bd80430e0e1e4c4c984c908b60e0458388e10fc641ac29cc2b708cf4abc3de436d8c2a2f7a1a5c615010a06fc246922d06f611a46cd8443263613a2167cafd09062bfa0bfc08501ca05fc16785530b562a4447f8b1b01ae4782167c08501ca06fc0bf81d1059e2a445918b1b01ae462c37480eb1b6a24ca167c5ab06964aec30c8605277a0b3c58a417f81ca02140df848d02fe16ac192c48d09e206dc0728b05010a049c495417f869618645458bcb01d605fc23842ff91fa131c59341bf81ca265a0bfc37b08cd0396072817f1312186c04286350f621c1c3dd873321560c944e1417f86da0944072861b010a2624159817f0a2606fc29c90a90f06186c31a87b1215603cc15990a9007e0bfc766453981ca26241b6817f037e0acc30d8085123624920dfc2b30c360214076847f21522e24809417f81ca2624159836d0c3602144e190a902fe231407a89e082ff186c04286350f6242ac4c482b3215203ac07986310c0a31244628923091a3fbc9b5847108660dec89c81bf02fe241428e8c1316fa121429c417f898e05fc3e08b7292472624159861b010a18d43d890ab2152) (ReplayFast.packedGroup 6 0x95c5bb87c10e3e1c9478c864d0a421a6205cc051017104ce079856b0a26033400e8565032604ca11dc12901e6064c2b58513019a007406b88bf0aca1ed40f1824908fe24446bb893a832700742b2856b0a2603340c980d704760ff417782ff15e2031c5938ca316410bbe3da81e3049211fc9d28b1c8477159406b93cf1335064e06b81e3120104a600e80f30ad6159428980cd026604a406b856b0a2603340c985650ac608ec5558adf0b7a17440ad8297206d08ee2b58513019a159406b87b50cee078c23f85b119022aba0c9c56507fa4f3c9598405158e0dec33d8ad08267035c0f18a928253035c0f188ee81e7007409480f30266064c128907f0f761ccc3d88707003a035c2c180c725ce42841f582c5083608ec1a186d50536466c37c886f10da3fca11dcb3f1606247c5d481570f09064e30a86350f6242ac56a80c7151e23b41bb8a9c82e303d42c54133803a03cc06b83fd0266342c26680c7214104ce00e863101e6035c0948ea106c604cc787837b0e7e05c485085fb128905a68d2899f21ed03ce07982490252007406b861500a218d40b4801d01ae238430a86350f5e3b4c02886310a26064c07485b1047509be27a86de8477499411d83ea832b12143a041938c2a18d43dd87330f5e3b4c3d890ab0e0e00740c982f1175a2cf45c6840a83270ebc58041698f761ccc3d78ed30f6242ac0b487cb05e22a0c3718a8a81e7185400e80d70252238402886350cce1ec43d787bb0e0e42ac769873304de0bec07982f10c6a1ebc769801d11ee154c0c9890d0dc62baa0c9c7b10326120c53c8b9111f1064e3ab8f8708ba20b429282ee81e718d43d787b1003a181c0ca85570dba23640c980f30a4a1474196426f8f761ccc3d78ed30f6242ac00e80d711c2014413783550f961cdc33d82f115151cde1bd873691c319142de8e730b9e237601982690ca5199e00e80d70252014431a82eb0f761ccc3d78ed30f621d5c28980cd0cce2c2c492890d087623641a182970b9e16c493248d997362bf4465c4f51695199e31a87bb0e661ebc76987b121561c1c17dc01d05f60bc41d744118b02174a1d7caef01ca23ea17dcb9516024e1c48e42eb8f761ccc3d78ed30f621d5c0b4826f16162a1c1788aa284df1eec39987af1da62a941788a8882d31eec39987af1da62a341788aa880a33d841fe85191e1e1024028809104ea09bc2e782fb05d605a40fb42ad94262c2c50b4129855a007430a81290c6a1ec406b83af003a18d43dd873314321ebc3888ed3144e0acc1708a4721ee4b3c8d2841b149d0ebe3c085af25aa3f9c1d7923e855b185409486350f621c1c1568a2711b228649c38a5886c7007406b851308210ab62d792d506c504a6094801d01ae0c845bc4129855a04a2287c49709d10ab683f87bb0e661ec400e85130c62035c05c8b7d1fce125c27884e9036e133486585b10b9e0a5c1a389608173078c05c4129803a035c09482ad0b7a14249e785cf2646418c1fb8fa91e464d02094c01d01ae144c31a87b10f5e1eec7698733082204a47f38a2105e228fa208c3fd1e1e10442878447177d0ab600e80d7055a18d45be87b10aa6199c3ab8fe70b96174c2d882972196133427484ed08fe06dc8688a408ccf144c3188580855b18c428980b8803b00742b19377003a02142b58513055a03340f18666855b0074465801d010a158c1fe85d3055a319a465c0850ac6144c2f98a5d06ca2afa3a2c5b106490d8e3a28363151d14661fe90390bd2179c25e84c320c606b452981f683bf3c9466a81df0b821c9c9b984ec875f11041fe82e3276e0dec01389230a4d0d5630388e311c223ac47788e90572276204ec35509e1007683f801d013a0c6c1c387b687330c6c1c3c2a90a3100761c3801d1312027483f87b121562cbc079820304b208dc75289b0870f027466a85b107d60c8c0ee872684930e541c3409d803a09241cc8513075e232c04e8a6f0aa50e66124801d073241fc3d887070f5e0ebc46588dd278e289c6d58a5891bb144c4468933270e36ac52f48cba0fe1ec485592d51312031454743af946e4b5454e4399803a41fc3d887810731092600e907f0f621e0412485b103960e6483f87b12156181c28983af163e4e5c0ab905112650ebe83f87b121562c7c2638fe70aa616ac51d43998a2643fc83d898925aa2372124d0cb099a455a0e5c9651ec2357c2e78c6707ea3c5a0b8c083177e091c64c4133812e0e64800409d94d2131c46c401d813a0c6c3228f51003a41fc3d890ab0e0e260c4cb80f30406096411b8ea5134a4e1c459409d803a41fc3d88607013a1b74099924d24b104ce83f87b10f0248fc3a28441177e2a54171409da0fe1ec485585130b5e02744ae80f3172643fa04ec5af1432007600e809d0b7a335204ec01d0a263d8431882a90ba62b3424b8580803b191483f87b10f02144c5d188cb03c614242de8e73279e4c8c6af910320c6173c1fb80cd049238cc00e80270396322c04d8171081a28ac1bd83af0c2202741a9813321fd232e83f87b10c0e2e8c36e86310a26232c26380b9130248ec92c40b987fa10247878c6d18ce02e45a3858091972e8c28988cb21fe4b5482b88ee978711045dfd0631a762ee62d892f296fb2df41b64ba38a2616bc465895d20fe1ec48558b9301e6256a5c9cb9312bd2e6620f8f169727)) (q (ReplayFast.packedGroup 6 0x16d420b8f84800709441f985f90b9a4c7c29986ef085a0354001422fa11e08bc14985ce85d7406c03680a714fe2462174c5010ade18a493193110f1d0a0e3ab8707278e09362648b8a843b0c9c2b292d507d642845598f488433001c96a40e58e661c3c39280e483fb24dc4ab4197868228b20a4ce030b99024e2b0809281ff001406b4093812618440a48647088211b47ba8d1b01ae03fc0cb4149829203fe2fd84f31ec20a0c07f847f08de0dec0fe807b040614b431c41fd88fe024c0fe85af20d907f623f91db0bb625c20a4c1fd1a36024c2898f61012a09340a4831105d63c242ba800925de3dbc10c8663043a0ba400543119ec207f468d80950c22065e987838f0d1e065c20642eb862205146f9424d8c221a9c784800925de3bec12641fd8126144c04a8f09256649047b08ecf0bee184497781fd049b085c15f4093812a16f404985750499024e9e783fb0a1216f4831940d0c8a0bac59a831f0126022a2b0c0070129157e04285528aaf30ac2e745198ac6413a0f1c1e311e90bf62ee8b8905f9142e1cb829c89c319ac7b2840489830cd400444898ba6173c2b1874488ef082461944558c1642f2200c48901cd0ece2a78e04875f126c93a439b8036240a172c70f05c90e4e77782ca86f3001c1f543778b3a171a1b1c32302210d561cd859086633cac1bc4213a6aa00b41098928861f191c8de4151899205420ffc5c903fd0bfe46b84cf11a907fe152854d03fe1ca478b42fb87fa4eda0f0c4411b36222c1c9930103c10bd620e868c841f0c7c63781d1041d0bc60fb85ca85df03d44f142ed94c203d446f42eb8c5a39cc344933e85cf276c26289f085a70c7c9ce42b18c3a187c4f542ad89b616d2148c60708a908d6325898313b6279c4fd89ab056a08d2146c989041225c213dc15715b5095e18e833108ed091621a84810f0d08d621a8234811f0c740e7808e847b10d431186aa810734ec831808327520ac40d68c86846b188c1134165a0c64ea469d85bf0b82059415884e0844f181c6d441ff87ee07fa100c4a31c8507ee93b8b96820f2bec24184871391031e10180eb00f5024e049810680fb01f413d4095800a031c00e80d70c8a144c0fd8099063e3dac04a90e683f700cc77541c391ea112a063c00501ae144c0e185630aca031c3da85f3130e11fc52e8e411335070e00280d703f6007406381c30c2a31bc0e8919f09e2133423f86330f6208d417541fb818e4aec00e40c78a26001419a86310616085c64280c71d61070e48d83fd279e0eca04ac09522d106f61228ffe82bf0ff467f415b828604f46da40cda43e2b0a002c0050ad6144c0ad8cd90199056e00280850ad6144c06681e30a15052622192f8822f0c740cf93bf01f64112089d1bf1e8101867d0835a800b0184002801d063a3d447748009020611e4201846e815f3b3c57f4061803a0c74002810319b6420a002c01d039e00740028099277e0aa43938caf1ffd001600e80611e2a0012030c1cf00390016002832300c216c41f54061803a0524774800503664c2c18e80b100c2045c047851323de02bc0de8dce815f0c740c9808f02b5001600e831d022601840a480af049602c408b808f0a2600140af81c30b92085c78480090ca632146c641c38326144c8f7815b211e06f60158401074e10120adc15b0ac1064e2f6917a82bf007418e833f02ea127c82392fb02ca4ac409b8d431ac638046e1830f02be1b1c0de4149803a018408981170a263d840e99083063a023c774863105da170c2e591ef047a05240adcf090f4e10120a4c3f50812130c6e0849d031e052208bc11300c2056c28981170b5e29ba0adc6150c661ec43c0815b20f6262496a829082b7144c64241178a2618546fe81fa811f040494f408187fa023c2044061803a3c54a0681d300c2064c00282a5010204749b485a0810300740898f1500c2064ca0681d31dd2070c0d693a909b5018600e85130226085c18e8d6700c232146ba406180c2007478a940d03a60a3419e81ab063a044c6b3851319ca095c2b44061803a3c54a0681d3000a0b4c00e8f1500c2044c002930d052e0254040940d03a6144c10b831d1ace17ac774817506b6070c08b8227040208dc0ad87ab077632146c48d4b1b06098e3be81ba82b70074289856919ca056c0a986390f6242ac18a8ccd146d056e31c87b10c2a34ec289821704c6078c506815b25423622131c7570de2144c06682ad0b5e098a0e1cf15281a07dc42782ec80c3007478a940d03a60184146833d038606ac9df4061803a3c54a0681d3063a359c002806105a7070c0fb884f1e2d018628982170226007418e833f02ea067c1ad8139026e018412bca6325aa0b4a030cd871ac631d401a8060832706cc5f4833c822700740eb84f109da11fc2668193022618e43d88235862a08d211dc699147508d64af8db912b9064e04c872705ce3352089c01d03ae13c423f86150c661ec43c084ed1f160c740c9898902260c942ed8ce50b620dec0d685cf173210120c9c1d709e23ba478a84ed26463e2c18e81d3022608d467281ad23620bd2099c02b22f904a696a8a3281e70c6c28c40b99ece267c6ff401d81e615ac28980cd003a035c0f1801d01e615ac28980cd01ae08ec09481330aca130405c855f16ee15943038d99183102e62b286310c0e144c1fe92b30172) (q (ReplayFast.packedGroup 6 0x7ee1938378838b15b49bb4163810a146a08ec3d31ec9043e0c186b4814b029414481c481c328c426d40898b3a0222069c2b3125e3ee200cc57923ce0064213878321d503162099420810333a46738652805f034c4d580e1005e047485f82390e36020439287db018a0a5c2bc858481c3043c070408181a60b34040816303cf035c4ff40c59356034c017811d04721c6c14b90bf0e421dc438f8735021e192c56e84f7252616c42e68563018a14a208ec10f02c62622087c16303ce043c06989ab057202040b1802f023a2ec411c820923d61b3c385856305b21dc413092072525079e4fe810f1356034c01790bf0e3e3c640628698821f02044de802f1356058c17389fd021e46748f289fa82c70b9c06989ab07fa0cac0b185b1198e169426682371e7642b475240d381a6265a08ec0811769034e17380d3023a47da069c0d3000e27fa08ec11d0ac6034a0cec57b0539034e3e3802f093e02040ba89ff135626f4193907f04ce0de43d884cd083616c4855881d1036331c4fe912d04724d2465b92eb01a6057208ec5630ae615e4062823513f10386555808185ce1f1c18e802f04a202040ce9039042e03141818d74818b00bc1288c848103038400280810f8e0b9c01786310c8e0c747d68b751656079c2d88c59010a308c062902323de1ebc1a5863881030b9c3e38ea11e2a3ba408e83fd0102418c97481f6823b1f1c17380e1023a191c1d089ab13f607ec2d9802f0c96185c31a87b10f263e240fdc02f0c96308c909898883cf0b9c0178b75065603845a481630fa6308c85580c4823b3ba408e8084833b1f1c173864707410386070819d15c103863e382e70c8e0e840708c25033b1f1c17381658c8e348a070c7c7063a0b9c32387c9005e2dec1048f151dd203842b18d570106309a08ecf150105038617387c71dd23c540b287c7063a0b9c32387c9207200bc1288b7b184e08e408e85cd264e038208ec02f04a22dec61382390112038610b8d6e819b09847db86f2805f0b9c07087c7005e03344b58ea10606026418e825701e60a9c1fa92ee81e73f2c1ac40e1819a03cc4b5402f92d6033401780e101e73a84079402f819a1f1c4b5842903ce00bc002880c81c325ac0f380cd03f600145988621184e2dec195819d0ac604740a990510e4a1f6c0708658833b192c3e3896b033a079c066800516623a9411b842c833b13dc38f87210e6a1dc45e7907a823b079c59887c712d60264066831d1b6e2db40ce80eb04da04741508fff1ed608dc1018b7b15c20cc4752411d823a4bba0fdc0cd0f8e25ac21481e7184a2cac04281fa84db03343e38ee9097d07ee0f380cd0f8e25ac2148c25039e36d40758c1b15b9079e0fd80cd0c1a1f1c18e81e683f703343e391bd013207ec00482a9022245bc8bc83050006443a0fdc2a91f9905a60ce823723650336066896b04da03344b5827d0f8e02640b4864b05da07ec30a907f0f621e043c98887176a0ff480093cf06f6401c5d942ed935603344b587c702d209fe18f907f15ea0c9c3d887bb036e42ac3998db704fe0d0a13ec7c701b205a45d88c2516ea09f456e427f852e054c6218ffe84fb1f1c06c91a9056a18e471e918706aa1eea0b4c16904db2edc3e3831f15c20bb45bd41698f8e02140b481fb013250620b4c0070f8e05a406c8095101905a604280070f8e036404a8b2b02d22dd43e990ab0f81099e00390a0821f0ad4193864b0c9218742d984fb1c2e099c3e990ab22724d0c219810e84ab187c30a8a6683e313dc32586e50bb2099a0e0cf6b03e23ffa066c60d0f8e07040f38d910c8e033448b8b58819b1f1c6c88647019a1f1c6c8864703f60846193831083cf40e454b41c18f8e0c7c4b541638c420cac32c87d321563a9452490508243080c58441138c960e9432b40fb8c5218f205ec3f7081100ee005860f18621022005c5f522b6036400585050a6e14d41cb93fd0c9e00ec036941f014a02f413e403b8c8e191490d800904aa3b64331400b81f6002c299826c8017191407d91490c9e191c2fa82510a760e5c1c886d307d20fc402e811305020e2c005803b232a134409085f8822709ac8f991090bf103ee2fa864f04a203ec13f853b04f2100c639800900160fcc25583e9064640b42e481e7185a33e41d4858f00b60ee207dc0fb0a6610141f385f50d0a0f2480d40fb8a66103206cc60f063e026407d8db51b6e03647758601216a4114058891881f74b9404c831f0382454c2048f6101f6067403d8211022610848f3850681f735841c88f6101f614b4109411382260fbc0b14429885214b62bc85068a0346447ad446f81320d3a214c429085b0aa47ff4429a5ca464c1479374871f4db43828765204632d451c8ccc86ab080c3998d388683182c32687251f62080c0fc8889052e08dc65f4311862203ac83587050e0e408c3978d2b11110c4604c831f1b6a06740db8c4a85f7110417d42ed864e0264176872f0e0e42ac83591a127090bb698990b1036e0a5c6db8f6b02a61d420fac60903e9083e9a792bb041d0a4e14e857b06a9068630586b480a7075c18e834f00a60682117c60b0db908562a882931c4d07a624f84da81ab0bb450f401f80a60852001c01f004a00ac32282eb045e0fc402e8ae5001212ac005833514fe1b3403b8429067e0fcc9ec81e902663d8c12880031856) (ReplayFast.packedGroup 6 0x3b4c089839302361a9c010816087270e7c4e7848518210c9623f90970205090608180130515078623f871903c209042418325020611fc1c980130a1a2ff21c9c103010a16cc27d838f19b2035a1c7c619242a03ea192c10300262ffa120c1e1090600744f080fb0f6e1dbc3d881030c32120c23f80850512089c1bd8f6109d214342448c8b24e60c942668b5d052e3c5c2ac879e83c3040c325847f010a1c640f08241003a185407d87b10f260e3c22b828906f6101428683e723c62fb21c7c94709922fba0f0c0130207040c017847f010a07844a08619090a260c5fd80e701d642a415a89aa83c300bc23f80850c8e3dd46b98d9b01d60dec1c789351306306c7639165072e313c0f082030c260e4a1c7c719005d040e017847f071e040c6b94397a462273a1c7c38f251a00ba1c8d06b13550e3e1c7802f08fe24d408184710c2a0dec144802f073e4ae21c7c47f128212145fd8693005d0e2e34c89aa87132624042907a8043009c0108a5107350de615987911f7105262bc814886d718a496041218c363c643d991e9024218d21aac3050cc507e630581f91f62193414b82030e4a4cbc13c43398b56157a070c3fd01c234ea189c5031259033e4ed862b1e8627e424d861f103a11fc21a802f059a041c8b8838323f247dc3ad875513f6158c39e876f0ec213d411e83cf0a8e11ec20a80cf0cdd0bf62be8da103910bde6238fb885d306640cf901b262e37041d742e38c8e140216bc5af08ed086e8b98b36817b13149ac401f9f66193c7d3801f216602f410d42998b560a620c5c18b0625089e30e920c83bf0a5457341d39fda118a0bbc4c91675028605081d2820f27340bb8d1f020d05de4e681df136a22dc083880f10223fa44c890d512f605dc4e393870e0a1c1c769872f1e7646941a1841b1f064804134417792f6077c4da81071fd243544c8849902ee46147dc81b70e0a13ac7698f6c82ef041c7f4899103be26d486a8499116e03ac6b989cb1392131c0bb41df820e077c24c89cc83bf25ec0838f3f13220acc31083090a96190c4e489d10ac615e44e789cd03ba077c82e8d3f044e10d436d89c683bf004c4e785af0b56258c0ef89d284af0c9c17e410784ae27344ea8107000e0254134c013139d041e4bd89d520fe26d408388b71722268a083c9cd136a27540e88c6f09da041c2668749134509862d5888684af27544bd8257000e02144c8800511ea273c00988bd16120e7c10192052025095e12b89cf0026273212bc9d512f641fc3d892d512c60aa428985d30912173c2c085bd13a508ce01a8c6b2181014e04c80528293052466f41c58b66463a005d3770af227fc0e29377001614b445f4231890e276a005d377130608c42bd85630c2e0c6c0058f5113b6084c07a9093161d08c69bb823112aa15ec2b842318af62f6c2b18983165a101c109c02f143a276a0ffc007060604441918b7083eb055c4d541c98ae6095c8eb419d8ae617ca0c7c19d0f420a720bec4411ada4004171818f2751010610484f70b5a0ad411c869922ee37e4385804105b21dc435785950b3205f420c900283671414109412b81ea276a07dc00720fd036e2b7867924660f441b582e920f103062b780fa81770394326407f81ea07d2027c5ad0abd00ee16b85ce802b4b6c19386ac8027005427680130af24afc8f38505084e0ec2009c6e700262f0400a84ed23ae2992009c01509da3d84009804f007610242068bcd083e14cc1c485d3017a3c5c190403b809e004c13b803a809f005427680130c1e40e43298bcd001600ee84c804f0ba50056009860f002a00ec03f857b0a6610343d28653053a002c027407f80fe172c86c85d309ce005430780bd1e46075c26c90990176103205ec2710157002c7d6407f802a183c27483c70ba601fc9af8c5f0ca609c4995403b8af200ec29a801323ce174c05d80ab28120f1c27440bb9f7e002421093d2815715e427385d30182479c00a860f0f9213641388c38807715e400a85f50bde18fc2e990d90f9209c470f4015802a15e424c8d8a802b005401d84e88137187481a403b83ba026c0e481d10282050c3318fad0b9e3d841908d07083a00ea04dc01509d2125c8eb8e04802b475c0ee809b002600541e38563177228242d881b70c3a098204dc1dd0b9e07240e8860f013640e426b832103923d84683409b89ca1ff420f803a802b02ac05685c680274f9c009801500332ce42e74015817a004c322860f18be140c9918f2280270de428193230c1e359c322801904ea004c05d80150a760e8c04d401986f2140c991860f27ce19141c580bd055e0d4c1aa8019046607fc11840bd8c1e359c281812b04d217242d1401989da02f49f3850326460e2c05a81b1036610341cf83790792507c322860f00320bdc1e681e30c5e036c19c438b88120ff425284ec86f3140c1e484ed1fba29921acc157071d05260a4938e86ab4c747ee434b873e0e542c04331947a0c9c526404f8a6615b4206804f154d0bb64ba895d04122662173c49909e10ae69e18d7482c3110c0b042a7899214ba150cc41191e31d2144c085245903b62c9839f091a041422180ed081a026c8e5840484fb08e40f8426da3e242c2130c9c5258626ca0b4c28b19b246a20a5c31f013205a469a40478c8615fc036801b008e31540a542578a0a0ba211ac15720a1))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc25a87ea81831c8c060414980a220ac0518149035201cc03a88491ad6212a0d4c149033b44ec4034165802626aa0a4c149001e01dc03a87210e461dc43608cc90b36209c0ce816505fa21ca0cec8550323004c4c14165801e18a40398071031205944488573278a22820b2c00f00e601d49d7820322ed0526007800d00e601dc03a87e50ff2030439087711992166c3fb8827275e080c8bb87e081830034051807300ea1f946b587e680df028c060400f914a004c454816500de224c30880a3001a359c190800f00a2227a037c00d0ff609a442b400f801a1fec0398071098e003c3b686c3030e06dc9d981c911250036006882e801f01cc03b84b511310036051806f02920034183807300ee01c46f28e87001e3a9a0a4c00d00e601dc03884c1066a22040c88859065205220c8c00d11020cd4260807300ee01c419381499d52003c745408990b60c9c42c400d801a0644044800d0322052499385ce829300340a481a8832306440ce938f001a06a6039807100ea22044d58841114235ac39082d90d5e260a0cec07500e600340388881135621044518d6b0b5a1c8416c91e7190a09920c8c5b1001a06440398075110226ac8a1861d033a209a0c8c5b100e601dc03a8881135621044518d6b0b5a3d542cb400f8c1a0642006c289013207545a9807100ee01d4742800d1d161f3c341400d80ee07540388099001a3a4414086551d1d003604c807100ee07545a98a1b1d160b4c0d48e6d05023a3c13d84731d1a003424d8e04801b01c403b800f001a14fc2ae8e8305aa318c114428981320754140807100ee02cc5a991b51d16109403b80711d1e195474841d5813207540388075193a36420eac1d50c524eaa0eac2d3232a18341448d290526372425d81d50c8a167a149c281013201cc0388e7485130b4c381919085030b4c26d427b90fe0c9c43340c190ba44ec425406f80de1c0c0608d9083ab46448db8f40818301dc03880750c8e3f9404c8c9d04f632aa037c0a30182125403784f122da322c0ea857f1ded0306401849900e201d47f48c6f1b4a1334144828110c6217c4218629018218f4439856307061ac2144c07300ea20ec41e8839106a189c97e428180e601d48bb820900262082051c0a3018620ba13dd1b705c505964558cc90f2e1c940b241c98312215a0b2c87b2276215a051c0a300e601dc452889b008e225421d8983092600bc259876d0e4a44ec4d540a3914a0594187860d208e0ff463380a30d3a33ba0b2c16500e601dc0388075130626ac45187f522761c8439187710d82166c6648189104e22844ed869708620722134c07300e2062435c9023227621ea133c293005d09062b092d51305089e19783d483c30e444c141df87fa351a0edc27b15410696872828082d3198c400806c82cf0e2c4c1416382c6263a023c309008d058e2118b650aee1de208dcb1923d5044602282ea808f040c3218579018627e406186430236011c79f81110ac6265c159924d12d60b242d792548223044482e81a503be0cf20b0c31d1df1046e0618cd113f5040e0618982808f190407585f108d6040c02380c383ba0b9a023c98301ea3cfc45f831d039e3be40618361017e011a081d09713b503b654880f511fd00862c085bd11cd005607680210db6005404285530042040c06b847f02362e9c07d87af09d23b4c2668e4316d1046e01080ed18de004c08180d70b562e944a180fb159e2e445b3411383b64eca081c01502c6121430c80ed0042021431a81030b560924134410381da00840818249171d040e4c4802101da0924637893117222d42076c02108fe021431881030906186408980d701da046c3f18b9d0c6a1eec399850d09e230040db84f524120e3a08dc0ed020600542d5816281db044c06b80210206120c076847f010a0a2c5ff850d17fa13ec2d9838e822703b40b481030c320054042878b004218c408d4103804218c40818113023733643f1411381da040c08980150abd044e2d58168820718c406b80ed00420054042810318261f8c5f7898901f61ec495d8283128d040e23f855301f616ac3d7828b09d23b4c28684cd0cae3042076c01300434ac4010847f0d25008601080eb002a11fc042893515722f2c2d58397189e080c8c0402188fe00540428021189224d41cb8c3706f611c2010c47f073e11c200ac10308fe421400a836501da0054081847f00421864242811302360a241bd84b882370214498840101d626248cc89128227121404284c702262f5420080eb131246645b94113898e021430c86350f621e4c3c08485089a0a2483d804302ce08dc00e847f0c320a241bd80850c6a1ec43c0907b04061ebc27b87b70ede4d9c52882bf0226089c56c4113969e26a2010c0ed002a021401084f71176131c30a82890c6a0dec3d887af15962d3c5b140ed802a040c089811b02c203b44a141618236131c0768c06823724fc5744113802a040c242811301da09244e7411380260b3a010c947098e302200ac47f0c62078400a87e31b3600840898485073e304a089c39f139d008600e847f0c62078400a87e31b360dec6b980eb0c96021430a80fb0f621e0429385dd2152262200ac1e1020611fc010801d0c2a0a241bd8d9b08fe13a42669097002a099a010c47f03c209046cd84411eea1844323832501ae03ec3d887af0f26) (ReplayFast.packedGroup 6 0x27744c282a711824aec4fc40ed8062173c2d885d30ac6183c30686110b7a170c2ba85c50aa2041c0768823140a27744c282a713f2405446040ed8c1a184407689e31062282c122802f0992405446340ed8bc617ac07f830106462ef205fc60d014a00c42e985630c1e18444f489ef12fe275c15388bb25aa3dac4b340a58c1a184423f84e9157902060768b1a8087120c0774035806a31a40218c5080db02fc02cc8f300d900ce3358033265100d601b80351af900c60189329006219ac019d3ef080900c67b080810062029466c83d70c1e00cc2e4860d0c2201641d092b7000a27fa052c3db010101661818e7b1bd500c605286d90c2200bc0408119050a18342b183bb052e183c01985750b92085c15790cf0a9a02fc0188e7b1fc64f0c8718e9d064e1e52018cc511b0632546c78059006240cc14441198066065c48380a50776183c10b830b055e433c05f86fd059a178c2f586510c1a18443e782f926320c0408c8125033e0a840b583a303de07f20cbc0a50776183c2f185eb050e00cc10b830b059a0be498c821f06021b6409282a11cf60e8a052c197014a0a1c14283330497178c2f58fa4832f07741ab8081016b39ec1eb8dea814b00cc791408181020bc42f993ab0f861012040c3bb0ca2029400a80851be238bc0a183d907a204f40988d6918fa38a470980811a3a4dbc9c68687059a1b2c61e9422814b029466c80b5032e183c30680332786085c308898313b6309461380f523ba330c1bd92450819065e3068956816b183c30680332786085c66c82a5039e092c6b7893907be0ae41a68303016a35e466193cd1b8233dc613805b032e01045bd40b581d61844017860d0c1e2a0422a40a5814a1bf430689fe814b1d2c48385e70bc602d405290ea85e302c405382f08747369c1198d868573183c306821705710cce019830b920e1834185860f042e35d47f182ed06660ca46ee43a18c1e085c7118d8718ea38c420a803504190e7e193879a8727125c286435f8fa643dc269829285471b7432687d305cd0736303864d0e1e1b743e987130c3a13d487891a51f72354c87b80cb0b7211d411441bd81ca1f6a0d2c2b5160d040618f809925c606f401985e71ed606941af81cd0202320a0dec2a303790e4630a821c80ff132403f438f9306084c4a9438b8ef620b2197c095065d0db6469836d25aa0b3a1bbc4ff09fa1b5c0d143738c36185c940879912022c4424382a686c732140b3434f810a223449988d1113a1372197c02f0d89036e2bc91f70af2036c2be8a24861b0c34009860f2072136a186c0ab18ca475c54290ea815702ac1868533064b09dc206430f994e10320e2c61d03890c362bd856d061a090c29d430d8af615b47b241e785fa004c0f342fd863602aa177d01b069d0a3e147917906ed0b9e8d290f708360acc387867d23d209a4786414b8412052a171c4990cf10b6635185df06e50b4e34f86cb03910b2607d8d710f6104a60948a98857f26b4120895e801b0034336421d801a0872149c00d1f5d0836006820c852300349514289801a1c02140c00d0cd109ee006866484d300348744115801a0452132c00d203908a60068b44802f003400b41d5801a1a820e4c00d2259070600690da835300347fc41a3801a19c20cec00d207d06260068f82811b109c04641878aae13b20c2c3ad1ad905962498046829716bc18641498b5e08247e191e881834e1c07a918881470824148408981ea21d203bc2ef131501d69db85fb0b4d0106006804080e7358497781a30b9501c62d880e880df03ac0a5400f855233546b381c0801b003403787b101f6201403787d30f621cbc006800f1da211fc87b84cd1ffa06dc277881c80df01bc855819c80df42ac007807300ea35ac424400f901601bc007800d000a2082037c0131039003e00780fb0019003e40587b102ca01dc855806f049e030485586f100e201d4051800e80df42ac060806f10c644ec426406f801a00148558793199201bc0038089208e17a42f38bbf001902260068005215601cc03a808910921f842648fe7062e0c0c1b18832811342ac35d807300e244ec0a440778f621e4c855800d00ee0304664806f01120012060c855227621ca03bc767215601cc03b80c1030e44ec0c240898c8a3d4c5bc800d000e42ac378807100ea0c6c00786af0b5e02242a941878ece42ac431913b018105960b280130f6242ac89d8982830b32d443440c180e601dc060414983121f92060c84d196a2142037c989227621da007c839227620ca006c00d00de1ffa006c07100ea003c0db881d001a1afc16c80131042028e3578802801b003403980712766204c0c48802801f0034007807300e2028c0c38185103a131c26480eb1032365c40940a38146201435e8f190182080c8f4880281831af478c80a3100a00340078803270e47ac4098cad1041028e0078da10146200c1048820814701bc0518217001e18ac03b830723f23ccc6ca8eb281473684007400d801a1f7a044c851098e1f82037c06f0292030444d84c70146220403989ab064e37bc44a406f8292206406080a300e601dc044806f10fe1c8c3b584b48113131c00780a300e601d40d4876d0ed61c943ec8d6b10ce133c6f78fe921ee02220d4c00f00e601dc65a84b509621334928888e818306a43b580c08353052400687f100e6)) (q (ReplayFast.packedGroup 6 0x1c1c769872f268a43da01ac035007a26ea01ac03513ee27c424c8fe9156a265201dc383020d00d601d804f0112023407d80b5172200d45b780fb0f620a0c5ab40b5806a013c04680890c2a1fbc4a6821911ae02d4470894f043a242a05ac03b006a25344a883650671023607d87b10eae022401d803d123a26dc0a88ba0809f27c4009804e811327c4044803d155227c400e80fb0f5e1eec769873315364c4c035d2bd1c8500ee046806b003a00f407d87bb0e6627c459e848d276613a464581b7235600ea046c9f1011a01ac00e80fb0f621c1c83580eb0d320ad400383150f021ebc30a8605091a4dac14c8433170a13d401e80a5148a2eb44708bae814b1eec39987b1215642c436a92ea811b01ac00e800713e200f4554848d09e206dc57a8a9a80d727c404489f100d627c4009804f01f61eec01e8bab01ca2dba044c01315ad01ae009894c80c7492c06d80cf13c9017e0e682a2809f00f4015801d1651012e5848c4f27be431201ec03d13e1010e0098b6e807b2604025804313ee00f40098969043227ca026ca6d0432307a025c03d008607fc4fb40438086260c021816524d6041c023847f1296276c4d580db0f46305a021cfe9007b00f4025803500860074594894d17ea145415980f52316022423f87b5182d012e01a803d003a1b6c60b403d807a27da021c03d15b600740c88ad6807b011c24c8165005e49ac083898312962c9c4ed80c1180900d600989f08063160c027402b859a00740128bb1059a009400e8921174a2ab48b189b701ae22140158fb901d64dac246811327663fbc2fd84e9191607dc36885a080570b34012801d12422e948b189b70c361c3c3dd82490c6e121408340298e8e1bd40ea826500ba0b6a012c32900520a5c01291f307d500a6194861b1e9200962b185cb0b62158c194861b209e40d2011cc21048229c2000c0290002008c018802507c6174a012c025005600d4077402b8056000401183db1c5d00d6000803d004604fc36c8e3e8057158c01a4025807a009401181450055009623f803d00462bdc73d4001804600c4328802511b60002012d40500450006011901b004600f409c81450086041c01286510c1a18440cf804b000201346a58c951b0e060451180ee809b0094307860d278500060188cc3199e0974000404b820e18343088a6101aa33842408a66808700f409f8022804b00f4011813f004a16c426690cb0086009401e8023006219443068f61000e01ac61594068087010c01284cd0b62041c876848501dd010e01e80230c22010c0838145027233842788230808700f402f8043004a008c01886510c1a04b4035804b1ec2001c615835d228d012e5dc80248087008c1f18034804b00f4011804d004a0514021402b82723382012c02b00461944075819f203600f40118145077600ac0758175009a00940258d631c5a098c711402b807a008c0a2803d00be00ac02686110b6200c40128043009637546b18e2d1c46104c4ed898301ea1fcc1698bbc8097184422c89da8087017c30892b119c10096308804b13b600940218cd680bf04e4011404b804600c470783e10ba500ae0268611007a008c30781070462018c716805f1c1e276c4c1804b07360e9c330802b19c2074c0b84063828a008a02fc6110462183c71183bf13b60e0c1c7404d807a008c0a284ea807b00c401e804d016a174a026c04d076637c2026c03d0c1a041c308804d1bc20f0c24e8dea809b008c30786110f3900f601180310ba600f41f1854f14ca0504276403d9bce00c42e98deb0046017c1ed8de100670ef408340298062173a011c033014a1334018860f0ca2183401180350ac615d42e785b1005208547718c5104f2432c9e14029804600cc01a83d718ea00c4328860d0c2200a462684f1007a0d7402690fc807b00cc01a83d7005213c401885cf011a0292014c0310b9e00a40528423034e00f414a830e807b092c05281a7004600cc018874f19b2138a01ac0310ba500a6019802580620f4c2e94023806600c42e983d307ae15d42e78029014a108c1dd860f0c1a1844076816d27560094099803500c61a2c39c80bf157a00c401983bb006a018c34587390b9e13c40db8023007a14ac706403d80660eec01880630d161ce43408fd10ba6158c307860d007a14ac6d18d831a2642bc1798233053e094468193c28047343c6cf9065004637ea05fc0330776388c2958e18805302942118033077600c4307860d0c2206c42e985cf07ae03b40b68133004a00a408f82cd017e2af41d140bf8db2008c12540a5817e029401885d3006603141eb8d16818b042c01885d300660eec08c83dd026237846f680c51bcd04660858033077602947118deb1c5a104c0928ce1085e3dfc97f410b817e0294622818d18e900f60188dd118ba00f46e640ff8a9e160205fc0310ba6173c30780bf026603b621287d0817f029405f810b0062174c2b1860f0c1a03b42c080ff0232282427a860d021603b450486230c2218344f18435131600c42e785b10ba6158c30186a9056a26ca08cc0310ba6158c2e785b1021603b4306860f0b0203fc30886150c661edc3b7811913be13d42a341198062174c2b1860f021603b4306858101fe143c01885d30ac6184430a86330f621d5c2e78651005e09044b5905504f20dec147840481ff183c3068611140a) (q (ReplayFast.packedGroup 6 0x14a08cc481020d044e3058f5c80d313cc03441119ee6196a085c0f502f101be00886470111003e34c906b040601ba000c001001d04160008c3081fb00040da40ed800240e2067c0010d4d031600083528183000478240af8002194a04fc0011acd02160008395092249a462480fd08d204142f885fb0bfe08aca0680af14861014042859d048e49145768a7a810b08ac1ca8e7314f5010e08380430026030404f80850c620a744c18213117d027e02180cf0ada031404f863101820a741018107002608c42b183730c661ec4383898323d2084c47e40c58086033c2b680c4819f23d40218c3f018b140c3d640c18086033c062856d0182140c6a48f631209033e02180c10c620a74067859324ae4cc2067c0d7008603142b6902b1abd0316000804326c218c4060829d156e3dc464f8313018a17ec2fa85ef03e6164a062c92d00850306021863103ce02ac18940a1a162094c975408da1ba068a021c0950057010c0468bb1008602340158b04811b02840468983072e34b43d787bb1da61c44062408d8142010c015c02b18de0232050c0a1020e28a45488af301821efa050c043020e028401588ff15222bcc5c880c11a5902860468043047e035a046c043020e023401588ff152205fc58d408d81ae02344db8883160a2ab424382b31a5a422c3d887af01e203dc38387570e22049c93e9053177a3c4c0a684cd0b62028422e84cf06fa0032050ccc7002102360ba808d10a62a445628329090e457482980a1177903168459013007e0acc30d82e119020ca48298f1305ce3c3420d8543044206a41408d24811b02340ba80c508fe121c1188b1b14b62d6c0e887cd0e0e42ac1168ecd04a64e7c27540c5824e34b43d887af0f761c1c3888733045a472416186e9068a186c1708c8120a6028620d8292811b040406b408980023baa040c001208d018e0008ee68087010c36d8089008618540408063011a18dc3d78dab057d02360028998810302240218441011a11fc6b981df0029010e002828b000a023402186310102186c05080cf0e1e1eec0628632819f47246dc838a8143133402180810c3602240028063011a033c31980a10f620d3c383908b198e2d541c540cf8c6203160e180848143001430d86330f621c1c8e4838b14ee16c40e5832e81030014046804311fe2c6c04093a2811302340218107014203141188088818b0774046800501420b3c00880630086185414580c50102404c92e86370f621ebc38390ab1da60e2c8288ea50e86055c12d82fe818b004400284ed099a129463383e7095a422c58d40a18db60282060c48516450286002808d0c2a2cac91183970f72004431b87b10ece028425781f5118102866dc8b66811b02345c38479000a406c18e846d1ea2488c156408d8002023c18e80630086001408382171ace194c81c808505d60fa4008866313ba0bb421b84c5090e41fc6928e9d0a8a1ec4672876702a612cc2c3816e811300145958953214e276a031c063000a27e2031c06303ae3e2c15487270142061a031c001009a021418d8043000a018c76d90390022022483f8c1b0f621c1c855823501d64dac1c540898002010c0268063063640e40088f05000a0214579815706d2465c10182ee80c7021400288ff12b20acc83f87b10f5e3b4c00090ab0c2a0c6c3029039121e004453b874306563a942c684a6809b00040bd4043800a261201ac00101110046008804d008600d468f8ba8809b013400880db008e00d418e8063039e0c2482e821713e60e741748d2302760fa2031c035002201340318d23008b0c14023831d06aa01140a08f6f06b5018e02180111fd22ea2026c01124d626ec021c981011a018c021803502ea0e740269295252e1bec20d805b05250236008806306520b3419f808d0069017e305805e811b0c7c6c88193066a3ccc088836680c700444ca8fe900c5013615983290e11010e00880db13e5004604689f7006a004406b8043079a27ca021c9f7012a00464fb804d0086086454d89f7009a010c00880fb0f621e0400385db06f61e4c035d2af1ab1010e008804d13ee00d40188043002614b42d4802e808701340088043047227dc003808d1756466c56b4043802201342d689f7006a0b24021886b04ce2dba026c035009a01ac06080d916dd030601a804d13ee03ec3d88707018a01ac026803501b22b5a035c035009a00444fb80fb0f621e4c3c080070c2a0982026c9f70022160c5348013009a29aa008c9f701f61ebc76987b70ede1ec48558007059a1854046803502ea03040358a45107e28d40fd8e430836033c0e083b91f9e00440f6815d265901ae4fb80fb006a27d41e680ed0f5e3b4c003808d0482086454d8aa900d62bd2077cc6f048103b63d88707011a2eac5b78ad7018f1a6415a80a48183000401a80c10dee3baa060c0c70181033e19392eb062e177415e82bb02ba1adc65b86f5033a15242dd40c7806a27dc07d87b10e0e031634c80c720d503064fb8007011a00d413f8aa8817f41fc3d78ed32336390c0fd841b077102360008035063a359c05f89f7011a001407d87b10f261e040038615006a09844fa40bf800227dc0468005006a0c746b3804d81f61ec43c080070a260e7483d804d071102d6101821a811b27cc0c7803481130c746b3404fa0fe1ec485591990aaa0c6201ec3290e0a) (ReplayFast.packedGroup 6 0x1ae04a801d01f601a401083390f76001403580e5049e00844e1406b9fde26aa034c019020e007404a80fb0f621c1c3d7801100d61a6403c807d00d214748e9407d80f2008419c89ec80f3007404a80fb0f621c1c03590ab000a003c010864b00f20d9404a80fb0f621e04003852706f600743d78615169d01e600884c709ee2312035c005012a001c07d87b1004201ac03c89b100eb16ac03a40798022131c459407585920252035c0990f0210341bd85db1361008600e8021012a001c07d87b104061fb41bd8005064a027a02bc0e50fd1009e47a83b480430064289863100ae01ac01380210ba5009e31880050032015c0358513048e009c03e83fd07f62e0c39d809708063232035c005012a19147b0806b1ce64f3c284826b048e0fec8dc808a80d7006427040578102006404a80fb0f5e3b4c00285130c6201ac08080571ec2238407485b1167213b426686ea80af0064083809501f61ec43ab800500f219141fe811f14ae4f3c02b801b11ba01d2035c019000a144c318806a80f3004458589da80d7238420840278b12174a00cc0270c8a00140358105004e01ac03c809d00321b62013c091010a007404a80fb0f621e043d98007000a181405985ab0bb61ad41bd8365004e03b2059c9e105062312035c005012a01ac18d8f250552173c0ec8303038e07dc079409d810a276c04a80fb0f62024400e8283117d01ae0488085003a025407d87bb0e661ec43c08007081a0dec2ed87ed01660a0c04e88b5116601ac01740b3917226dc5c889a4813b1ec43ab8707050644fc45a82c3014a22ca048c01d012a03ec3d88781000e0014048807b040635841bd844e81230014042801d012a03ec3d88099063e1eec399875701d641bc1018f6b052e024408b8088812306dc0e881cf068e00bc4dc93e1136d020e83589b080cf03ec3dd8733216248bc0fd401d803a260a02bc645037e32649d48d3b0106038463d8f350bde02cc07e8300803b007432280050a2618c44708f61015e015c04882750ba6173c2c0812f03ed015e3188513000a007405c8095013a015c4708a9f00a23d8407d840d08120fdc03380e90b9e172c1ee8c8b1a0d019e3dd87330b6206e414b8067099a13b40db83472589019e6d787ae80af1914057805111c2448c13b827100ae10342e985bf0b020f740338b40823f091c11240b9800a040400e409d803a020632280c10009007604a80fb0f6e001c002898901020e1c040809501f61ec43c0838904061e4c4c485ab000a13dc00385db06f62d0c076801c8103025400380fb0f621e044c485db06f60014013c40d04ea122200ec01101f61ebc76987b10c0a4e5c09c88e4800b020400e800501f61ec40038513004e16bc1208315131200d47b0891b013e027436d812d07fa057c52a8c6c804f020400e800501f61ec4383802713120a3411d40278a26007400280fb0f621c1c08f895f006a43fc013936d25961b6c1b14027803a001401a81251426009c0088085020e03ec3d78761032a25fa013c0070c620ff40be82fb17860d4422093cf0696009c16085ef08fe4ea464880b918f6412a092c01d0a26001401a811f21fe03ec3d893c70a4a19ec50a411f92b600743228513000a03ec3d887570e0e001c34c836300c6233409286db146502060408011003a001400380fb0f621e0483d85ab0e0e144c302939721fe0d8c00e8005000e03ec3d887810bb60dec9b3831d015e122489384051e3e3d3c152841f0bfa089c09b8b168103007400280fb0f6213dc2d587930e0e144c040836309121ddc2e481ca81df12f400840c7a686390c0a984cd0946024e886801080d318642ad402388823dd46b6868f03d60dec98080690a4d007600e851302621c1c04a800701f61ebc0948023012603bc08f85ab111a031c51d411f8126008c094809501f61ebc00381310f261e0430286dd023e28ec41b8a0f146618542ed907b160e0dec1c083850a71047e01181310126181409486dd005e025400380fb0f5e047c077c60507da28bc5088a4b136e1b7430a81a4812704c404a8007062a04a43c987811312176c1bd840507ce35644bb402381de31bc04981291306144c09f89ab0816008a09fc5130b561da43ba8845072228ea094c129135604a44c185130b06025407d81310e0e0ad434c80a51fc504a66378128823f001c08f4129826204a404a800712364aec08387570a26057c0088b0b136e047e193811e8253025448d92bb000e144c4af85af0aa631bc094815f098a0042098c7b101f60252035c3272162146408f401d8a26007407d87bb064201ac098809f111904c62d585af0a26027c3ba88d101ca28ea035c321003a03ec3d78ed30f6204c4035820901da181436e90ab00222aec9cb82b5119e0804996406b8642007407d87b10f02001c03585db013e2622035c321003a03ec3d887930c0a0dec09f898901da00449cb88e300d6232209fc0fb0f6218147878011027e4e5c472413f81f61ebc76987b10c0a00449cb813991c61b8c4744131803a03ec3d78ed30f6242ac3838781000e181483d85290a6217741bd82c513123c3c008939711c6095c472412d800e0db41644125849a13245bf411f92564af4850401f803e11ba08bc64526963e9c0cd401f863a073c00f81cf0c8e0c7408b835c803f09cc00f819a822f026408b405385fa)))) (q (q (ReplayFast.packedGroup 6 0x1b6c00480c3003701dc04a400981d6075c18e819900a64d6c89380091b2602bc0d680131eb641642fe822327b202dc2e7400983ae0c740cc81ad1f163c5c213841f00c63d6c00485cb00360d342028b4702d104a6003846a824b266c00b89988243054c0084107879e041a08fc3c1020d045e1e2810681db0f2c0834011897e004204ec4c3002102661fe801081070ffc008408187f20042039c4470021016e224801080a3191c008400d80b60032015c983013a02040c88ae30002010c0158645041e03f4041832723820144008402b8002020c040832703222b8c021802b0dba1f4c4c1809d0c3e0e7c95e865a805700040418081064e00ac2d880fd022e191c00889830132173c04e8bcd09da3efc7fb402b8002020c0c88ae301e6010c08f801113060204193802b041e040467c801901da07c411b8fff0b9201ca076c3270dba3d747af8e790fa6408c2ec865d09524cb2015c081064e010c07e802b1eba3d7c07687c4823f191c000808303222b8c0218081064e045c8b08f5e822f094407e820f022e00ba021c1250242010c028811e824300642d58120808700ac02181290031010e2d685ab0086036407941298c8a00ac09480f30b5e02240214129879a00aa08fc011023e0004092c0430b5e04860c880f2823f192c0408083064e328c04e41178086083c007410586521cbc1af834481fb01f407e848d020a0044220808508864fd41d84105898e025207fc01300f901e603c807a81fb0254264801e81f7260c4d58c851f6101a615a82b300d103264c181791355000600082a905fa01362e780ff0ba50006000804d00310006154831b0b9e000407e80b122f2109c28b80fb09da032207dc31b000203f405882a922f2173c213851703ba032607e82a90b9e45e4082832305fa03cc2e98563073216c407d80e10fae1874064865e820b0c6c00480ae81fb0aa42e780fb0b060b4417e80fb06360aa42e78583262a09640999243015d03ee2ba9376801f003c4d582111305003e0078096800b00149f940f3800a281203bc00500ed03b600281da81c7001419840d5800a0352070c0051411035e00293c2819f00145bd40c9800a3072063c00518ad03060028b9e817f001491540b9800a211a05ac005114d02ce0028bf0814b00145b5409f800a303a04ec00515a5025e0028bb6812b00144634091800a255a045c00511bd020e0028ab081030014550407d800a27fa03dc00514c101d60028a7480e30014526406b800a28f2034c00515f1019e0028b6080af001448a404f800a26ca025c00514cd010e0028a1e806300144b9402b800a23c2012c0051315008e00289c4804300144a4401f800a278a00ec005127900660028a0a802f159c083400b835e0cf2003c4410021001600580fb0f621c1c00380050032004c00b4019800a002c07d87b10e0e0064075801303c10066002800b01f61ec438390c50406004c0b34017930622fc09581e0800b001c0058005130a27e44608017135a03ec3d88707000a4db436d89dc802f001c00288c1130a002c07d87bb137e03944d640078016001400c8007137e001403389ac800f001400c8985002e002c003831d03ae014c4b680351406013c4d640198026005e00580fb0f621c1c002898313f2005c4de801912d626ac0b382b50406012c01780310149006600280d913f1005e00289f905fa005c4fe800513f2002c4c180fb0f621c1c4b589ab0d3200c4101804b005d005e00289f90016260c07d87b10e0e140c4d580b50d31002e0028017001600644c189f912d6265c4d5898d0656048438f87d524423a945a480e313f9006600980050031002e00b8005003a005c002800b13f10076009801999b200aa00bc01701ae140c1e48042802f00144df8025133100566b68010801f007c25b400580420064083801d012a03ec3d787610f621e4c3838781000e0014128806900d6192c1bf92590406082c00784f70bb60dec5a18017004635b40c291af002a03ac1f382c70bb20adc3de805b08f62192011c017001e025407d87b10f2601ac32584f7000a0074003925904061e042ed837b1686006408391fb04160dfc38382511212218488f8466802f003c04a80fb0f621e4c035864b09ee001400e800724b2080c3c085db06f62d0c00c810723f60814105837f00d2191c24f90ab0e0e1eec83580eb1ada03044db8057002e41ac0649342802f005c5c88674801f007404a80fb0f6200848558707000a003c059809501f61ec4383801d00e241ac0758005000e1e04855802100d6192c03486470f5e3b4c20580230c5a031c0608bba80e301a40028095000e03ec3d887810e0e42ac00e802100d6192c007871d0032041c289863110f222b45b48075170201c413740758882191c31680cf0e76008a007c00f136101ae010801d012a03ec3d890ab0e0e0014035807500f6003c5b4407b80f601d401088c480f7007403a806b00d2008404a80fb0f621c1c003800504a200545b48897054e1a645f78205049e02fc4dc406b8032041c00e806b0b56474a035c021003a025407d87b10e0e020c04a80fb0f62008400e870700d61a644d8406b81d601ac0108005040601ec462406b812a03ec3d887570032041c8b880690c8e008400e87070f76001c00285130aa60ce403e806b01d641ac3ca407d96be039403cc0c1136d) (ReplayFast.packedGroup 6 0x202202dc003136d016600188b480af000c19a4055800625e2029c0031385013e00189bc809b000c4e0404b8c760002024c00312c1011e2458000808b000c4d040278a42009a01cc003137100de00080db130a16ac4bf8435041e256c4bb8ef1064e34cc13e401f8002113401784c91a3e22c2003c001243200040038045003e124c01c80a7081e055472391f7102e3aec01b820c808b000c01c8423084a0cec76040398002036c00f81330761007e00080db00023ad40038499190a3ad40038251003e3adc0228e890d22391c09d81411d3e3ab401c8ff10d290116128901b1c8e4134617401f803e3a2400082751bd21f2200fc00104a24a9c15580590d22391a003c0010cf23afc00f80071c8d007e0008643003e0ed40538e94800f045c7b28eba800b00040038469071a0dac0b193ab0009010e90e8000806b124c00040319eca0dd2012c02513b500ae1718000804b0004012849900062ad44db4025932600047f489da8013000406d89dc8007000418480010056030c017804708fe000c00489db086a020a001c001005649ac0018035008e11fc45d89d7134e043401d800b801e27a2004c009000600d401583e48007000418e80311a4601140b081cf011e0d8400082870612011c0018f6f001600940a340318002348c2bf8030806b040c0004031800217b4a08402da54e0002012c00106921f243a6814f004a014488784de8057059400040278a3e452a012c1ab010e0182011c5730001007e0008573076d007633c8000803315fc000400f81b6000607f800f00020094493400f804a008a000c0250002003c04f86c91355003e0078094800300944c18025135600740128001064e025a000c00f004a03f407980010c3e027a000c6070002007c0a993850e4a1f6c326865b0b5613340098018804b0004042848d0886006e4c784e8801f00940008085001e006c48d80268037003c11f8000801f006c01580010032003c07989ab282e01d2015c01b0047007404b40218c3e196c26684cf0125007e00080070c0e024c04e84cd013219fc2d58018803b000436d807c803731bc00040138132001600380ee8003006c002831d0046007c009801b003a00141818069005e2b2400080210d6a3c64162820301ae086c27980be80470144057401b8036007c00980210159007e4c1801380260014000801d042e035c004801f063a075c05784f1027a331200fc00519b2004c0028001003a085c06b8009003e3314062804c803f004c0848055027a21f200ec025000a0004010807d0026002406b8063000200c46718035052e013c06680188023182421a861f0d49001600289830046001400e8011005e00847d88ac91eba408c117872f056a028403a401d800a26aa008c005135600840118005005e004419383408023004401680228023276c002c01f004a008c00287050e0e3b4c397804f064e4c4c85881b7052e13b499985ce800b008c027800515920084193801d01fa1b7408986e10c9a1cbc811875d2686054c00880f5008600aa008c461017a10cc2eb929d00210076193801301e60ad40ba906b0d320824015864d098a014410787db03a200742ea811080571ccc98990b105361bfc0dd401d8c9a114c12a85e0800b008c00f8005234e001407f80f300764aec010802f01f500161bd801d003e00ac002404380ae01cc15a80a08057007c00e801301e600ec012801301ae03cc07e802b01aa03d40a5839318f100ae0108454800b260c048807501fa0084002920123fe0b64079820314e649c200ec0fd15920084015804300ce02ec00e402d804203f40158f07005603f4010802c808700ac07e8021009e014c016c0f5064e031c0fc402180fa00b401080f30b5e010c03d80490232012a024c0f30b5600642d7864b0172012c47a80f3007641543ad873d0c3e112c0244043804203cc2d580190c8a02bc7b0805b005a16bc00088e1018e038407480430c3a16c415a807100d601e406081bd0cb101ae01d806a80e311fc59c84f080d71a6c021405b805a008407985ab0032192c02d88e101c2112c0748067014a13d430e85b10076046482a872b0a8d016e01080f30b5e01aa024cf1b020e134c08a402d804203cc2d580190b5e00b4025804925763364045806b01c61b2404c86fd18cd0126016802101e616bc03a402d809e012404f804913b6012401080f30b5600640168101012100b60248001004203cc02185ab003200b414180e10e5e15d42de826d012d0126000802101e616ac00c864511c202bc07080c70086012405989b901ea36ec0db86d880930084079801f005b0ad421a82e526d9008601080190b5a00b4021804901b2142c29680a900e201ac29e80e104060712024c01313b6004c0168021003216b40218075013e0c3405580b50122025c4d581b3064e1b24085805b024100b601080190b5a000400980748043004c4ed802d00260f34021804924e2140c06780a500420d64086809906f6350429d40cf8086192c21a80050107117c7bb81e0805b4f9c02180d9009e0254016801e80e71a6404182ca805b140c8ad936d06b21c1404c90230b4e08dc1238ccd02a601cc04e805b005902fe59280bf1dc902de159862106dd02b607e8f07019d020e02b80f500cd01ce0398083013901de05880a7015a0bd2031c0fd08a9014e07e8f068013)) (q (ReplayFast.packedGroup 6 0xdc21a8039252a00a4290845300bd00de0bb803300b24aec02740358a464a543da804e800b13d401a8149000900d600686250566182c3544005801a10dc21a800512ce00dc94a401789ea00c400b803b023600d4006803912ce00cc94a8437006f00a403780f5007900d631280310566029a019c00d0d664b22018c0310046261c02a8031009618740068977258606dc27889828063002c007804712fa261401d897f0232187c01a803320aa1d5476985cb0b6200c432c4035801625f44c1897f086a187c023811900aa003c4c2803b12b616bc9128ef1006a0144264898703c622bc01b8988808f00644c18073161900d627a8017001a149c3bf85468067002c4be84c50992014404488ae80530ca47dc80d30e0a3b4c38891a521ee003420d826900522d342dd4031a5ba0152010c1e50119002e03c809100420214019807b13d600c4007800a806301ec0238030801700e44d58b211306302c310800b0136385c961918f0fb60394032403380424ecc4f34021804200d403d8097006100869d989ab00ae1134019803500ba019c03b815702b2133c0108eaf0fa61c1c0b381e1007e03e203bc4cf1d55019e9d98153019203ac347847108d6020c22283d301620ec202ed3b3012604a40a980eb019100ce0f484cd0c3e196c3e9870703c203ac02e40138026008c6994013801a28040338621001a16c403b8251104a261c02682b3065200cc5038ac10b6e02846a98f0d013e004c4d7872f0e5a2e148558475031500ce4c38511135e0134194882900fa0c4446180e50ebe02544ef803308fe2ad44fd4095806a294203bc00d00ce00b64c3804d12de47ac01689fa80db2ccc0158b2a80cf00344cd80158056265a006cd33003214fc2d9800b00f226741db824300ed002e006800b00a900360058d3300962ad44c1400b801602742a0800d00da192c00a8099086614fc01c806706f641cc3c4870f1f7203ac01a846a80cf10ec219846900ce025200ac64b09ea0acc305861d119644e453e87050ec60dec7dc80eb08b6016c00a8471007211fc3a0406d801a027400584f50566182c30e853f00da195416a80a322721d8c23e8038814710cc01c8005014901b600682b30c3a01b438987d305be00e405184750cb5028e006800b00da1f4c30e82b30e2600e427a860b11961acc3828fb9058a03ac05185250d69028e79d80df099e1aac02e805a80db002c006861d0566182c27a91390e0e3ee40758099007210ec02ec0350251003604e805d00da002c27a82b30c1616e430e83290142354c009809f0e5e44e423a800c813b002c159860b01460ca4786809d01a602dc38987150e0e1cc48f483430a42043c03240a78076005c27a8119086a08f43258a7c8147002c051801709ea0acc305861d0a7e00e42a4878d227210cc052c43b0129028e2d8807c800b00e421d843500b6019c002409980b610d401c406d80160acc30591eb0b5e082438587051e321d4c38888cb05ae36b4219837b0a82005c78686b508a2016c0338468801701b4007800b0c3a16e404c80a51e3247a4103805d0a8608840518d530566182c3b98fb9050206a2052c61d0b72002c02e85430442028c6a983290566182c39887d5068a0d0c87b80a50d6a097c16287050d4a11d40688228814b0acc30580a51f721c14352847509420a42052c1830525028e159860b0e2619f438391390fb647a47dc80cb21ee081c0e4827b0dda10f421f84d481330ca4159860b06f23c3405b87130e2a1c1c39891e90686097c36e8183103e0a4a005c00b00db003c031400b80160ca4159860b0b721874007881f01423c346a985430026133c23a89f9227201c408287a901d604a40364013831240da006c2b300720ca42dc861d013200342a082dd102a0282006c0390c3a0ca404c84f50566182c2d985b9013a017411080a11aa6028c43890370686082c266872f0e0e44e416380cb001a27b421c843f0026275a051c5b9007218741948099013a01740c440a18e2a1cc404fc1890685027627a82b30652187416e87170ede152204cc4f5056647ac0a487050a82476204bc09701cd001e0ad800680f301e4003404b8096001a04bc135000d01ee00381430039019627a8065040a082c03d820906520acc310860b0312017417083790e261c5c89c876f05361524339852100be114c25084ca80f70acc310860b083646943e987d50e0e44e438a8fb91aa60a040b9406589ea0ca415986210c164a5c87b8f1d1de60814104820b00c900f627a8329056618841058209040a182c01e903721ee3c7477980658fa61c1c7dc828127a100f63ee84f5065201941a18345007a16ac7ca84170525019615986210c161cbc39891390e2a354c23a88ba807b0ca415986210c1622cc91791a50fa61c1c8558337094e01940658fb8803701c400d402d80e200f2003c02d000e01d4270406d81ea0092021c5af014500ce01d842a800f0074021807b000e0ecc2e7400780f6010c003806d023a025c01980ed1c89025e75e811f1c9102563358a6501dd021e03480868007000c58940019e420002048c0030bc9023e00181268117000c09140879e660002041c465000101f6798800080f7190c0004079860e000203ac49b000101ce24a800080e31264000406b8c7a0002034c6290001019e247800080c7000c4df40618006) (q (ReplayFast.packedGroup 4 0x2e00589da802f002c01740158016277a008c00300d9003600688c100f2002c0068025006203d42648003000a004400a8b2b270e1c343ae845f086a302a00ac00b000600140068025002200540158b32802b00c407a82b305ee1a6c1bd84050102006a008c47f003a308403c8ab516650036002800d00f2002c00180250062230c4cd80f50051003600e807100160094005802f003a11fc0f180310076003400888c501ea009c03f4011801600ec017801d08fe00c42d5807f162a3bc2006c00b005e30dc01888c50d360acc03c899c801301e400a400580c6000c002804d0062002c01181e300d201ac23f805b00a601642d584c901ea0b62002c0630062002403d81e300a6018402284f7056a001407580411b6a0122002c00b00b600141634009809a000e008800300620024007800d00f22662006c00f103e018c0068251234a4a543e98707270e3ee4460803f01e201bc1bb84370065004600580030062182c30e800d001e018c4b680791332023c92f929506e2097c0db8f5f005e01c4278400980160024001c00b00060092002c03900221c12001c031001a187400285130a7e01e400b81250076007c0a58c3712ba2674322808911620a0c3e98002803f01e400f401780f2006403a8b0d132d0016006801700ea13d40188005006a) (ReplayFast.packedGroup 3 0x1400380870006003c00389fb0562006400080130ba60a5c0459034800b003c0024007801e00540f18009000e006c00b8079140600c400880050c16000c15185ad12d9001e00a801d000e0032004c031001600ec00a801d08fe0034004806f08ba1d6426281e3003606842d589fc803700ac00a4009801600ec00a801d08fe00c4004801b0085002600a801d003600540f18005001200c4305800307560a8a00dc071002d002e00a801d00e2002a00ac003002a000c500807900260034002803b00f200c4001899b104a0acc0148621234a4a5406e802d01ee03c43e9806f0042131421b84f90659)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34914 : (runProg 6 (evenMask 217) (s34914,get4 s34914 0) p34914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  intro h8 h15 h20 h23 h28 h30 h35 h48 h63 h64 h76 h84 h90 h93 h99 h102 h104 h107 h110 h120 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34914 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4124 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R Z5178 u20 20) u84 84),Z859,Z859⟩,⟨Z1923,Z5779,Z1923,Z1923⟩,⟨(R u121 Z2964 121),Z6586,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z247,(R Z4443 u48 48),Z247,Z247⟩,⟨(R Z1128 u118 118),Z5308,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2244,Z6026,Z2244,Z2244⟩,⟨Z3351,(R Z6936 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z477 76),Z4961,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1393,Z5435,Z1393,Z1393⟩,⟨(R u121 Z2535 121),Z6188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩,⟨⟨Z663,(R (R (R Z5080 u20 20) u84 84) u90 90),Z663,Z663⟩,⟨Z1720,(R Z5577 u93 93),Z1720,Z1720⟩,⟨(R Z2716 u84 84),Z6380,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4167 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,Z5210,Z932,Z932⟩,⟨(R u71 Z2019 71),(R Z5838 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6672,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4651 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R (R Z5338 u90 90) u93 93),Z1210,Z1210⟩,⟨Z2296,(R Z6062 u28 28),Z2296,Z2296⟩,⟨Z3390,Z7293,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z573 76),Z4985,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5474 u48 48) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2573,Z6232,Z2573,Z2573⟩,Z3594⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1756 102),(R Z5617 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2766 u118 118),Z6428,(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4227 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u23 23),Z5237,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2115 121),Z5958,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3120 u128 128),Z6733,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4915 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R Z5374 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u110 110),Z6112,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3456,(R (R Z7760 u28 28) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5022 u48 48) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1614,(R Z5515 u93 93),Z1614,Z1614⟩,⟨Z2620,(R Z6276 u104 104),Z2620,Z2620⟩,Z3665⟩,⟨⟨(R u76 Z785 76),(R (R Z5122 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1831,(R Z5665 u48 48),Z1831,Z1831⟩,⟨(R u120 Z2855 120),(R Z6476 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4381 u93 93),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1098 u30 30),Z5275,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2161,(R Z5990 u28 28),Z2161,Z2161⟩,⟨Z3317,Z6895,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),(R Z4937 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R (R Z5401 u48 48) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2451 u127 127),Z6154,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3505⟩,⟨⟨(R Z625 u15 15),(R (R Z5060 u20 20) u84 84),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1658 u128 128),(R Z5549 u93 93),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2661,Z6328,Z2661,Z2661⟩,Z3716⟩,⟨⟨Z808,(R (R Z5153 u20 20) u84 84),Z808,Z808⟩,⟨Z1860,Z5696,Z1860,Z1860⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6538 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4137 u20 20) u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,(R (R Z5185 u20 20) u84 84),Z882,Z882⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z5792 u107 107),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6600,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4453,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u71 Z1165 71),(R Z5317 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2279,Z6034,Z2279,Z2279⟩,⟨Z3357,(R (R Z6996 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z491 u90 90),(R Z4969 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1439 76),Z5439,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2544 121),Z6198,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3566⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5084 u20 20) u84 84) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1735 u38 38),Z5590,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2726,Z6390,Z2726,Z2726⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4172 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z943 u23 23),Z5216,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u48 48),Z5858,(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48)⟩,⟨(R u121 Z3046 121),(R Z6682 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4687,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R Z5344 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2310,Z6070,Z2310,Z2310⟩,⟨Z3425,Z7364,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z578 76),(R Z4993 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u63 Z1560 63),Z5482,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2582,Z6240,Z2582,Z2582⟩,Z3610⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1792 99),(R Z5625 u48 48),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2771,Z6436,Z2771,Z2771⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4259 u90 90) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u93 93),Z5241,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2128 121),Z5966,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3189 62),(R Z6844 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4921 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R Z5380 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2367 62),Z6120,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3471⟩,⟨⟨(R u76 Z594 76),(R Z5027 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1634,(R (R Z5523 u93 93) u107 107),Z1634,Z1634⟩,⟨(R Z2637 u35 35),Z6292,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3689⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1835,(R (R Z5673 u48 48) u107 107),Z1835,Z1835⟩,⟨(R u120 Z2911 120),Z6492,(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4391 u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1104,(R Z5285 u48 48),Z1104,Z1104⟩,⟨(R Z2183 u110 110),Z5998,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3321,Z6899,Z3321,Z3321⟩⟩,⟨⟨Z436,(R (R Z4943 u90 90) u107 107),Z436,Z436⟩,⟨Z1372,(R Z5419 u93 93),Z1372,Z1372⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6164,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3521⟩,⟨⟨Z638,(R (R Z5065 u20 20) u84 84),Z638,Z638⟩,⟨(R u1 Z1678 1),(R (R Z5555 u93 93) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2674,Z6342,Z2674,Z2674⟩,Z3737⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R (R Z5754 u48 48) u107 107),Z1885,Z1885⟩,⟨(R u121 Z2952 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4143 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z5195 u90 90),Z897,Z897⟩,⟨(R u7 Z1981 7),(R Z5802 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6620,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4567,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1172 71),(R Z5321 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2283 76),Z6042,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3375,Z7026,Z3375,Z3375⟩⟩,⟨⟨(R Z517 u12 12),(R Z4974 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1464,Z5449,Z1464,Z1464⟩,⟨(R u121 Z2551 121),Z6212,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3572⟩,⟨⟨Z686,(R (R Z5090 u20 20) u84 84),Z686,Z686⟩,⟨(R u102 Z1744 102),Z5596,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2738,Z6400,Z2738,Z2738⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4184 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5223 u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),Z5910,(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z3071,Z6698,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4906 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5350 u90 90),Z1235,Z1235⟩,⟨(R Z2319 u61 61),Z6086,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3443,(R Z7522 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z582 76),Z4998,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1585,(R Z5492 u48 48),Z1585,Z1585⟩,⟨Z2586,Z6248,Z2586,Z2586⟩,Z3616⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z5632 u48 48),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨Z2825,Z6446,Z2825,Z2825⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4283 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5251 u48 48),Z1076,Z1076⟩,⟨Z2141,Z5974,Z2141,Z2141⟩,⟨(R u126 Z3206 126),Z6886,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4925,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1353,(R (R Z5385 u90 90) u107 107),Z1353,Z1353⟩,⟨(R u63 Z2415 63),(R Z6130 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3488⟩,⟨⟨(R u76 Z598 76),Z5032,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1640,(R Z5528 u93 93),Z1640,Z1640⟩,⟨Z2646,Z6302,Z2646,Z2646⟩,Z3694⟩,⟨⟨(R u76 Z797 76),(R (R Z5133 u20 20) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u99 Z1846 99),(R Z5680 u48 48),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6514 u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4396 u48 48) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R Z5293 u48 48),Z1113,Z1113⟩,⟨(R Z2188 u110 110),(R Z6010 u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3325,Z6919,Z3325,Z3325⟩⟩,⟨⟨Z450,(R Z4950 u90 90),Z450,Z450⟩,⟨Z1377,(R (R Z5424 u48 48) u93 93),Z1377,Z1377⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6172,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3528⟩,⟨⟨(R Z650 u93 93),(R (R Z5069 u20 20) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5561 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2695,Z6356,Z2695,Z2695⟩,Z3747⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5165 u20 20) u48 48) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1895 u38 38),(R Z5759 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2956 121),(R Z6562 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4159 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z5201 u48 48) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5818 u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z6658,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4615 u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z5330 u90 90) u93 93),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u76 Z2287 76),Z6052,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3384,Z7068,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z522 76),Z4981,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5466 u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2564,Z6222,Z2564,Z2564⟩,Z3579⟩,⟨⟨(R Z701 u110 110),(R (R Z5096 u20 20) u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u102 Z1751 102),Z5611,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2744 u61 61),(R Z6410 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4199 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5229 u93 93),Z1032,Z1032⟩,⟨(R u57 Z2091 57),Z5942,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6713,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4911 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R (R Z5356 u48 48) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z6102,Z2336,Z2336⟩,⟨Z3451,(R (R Z7736 u28 28) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z586 76),Z5015,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5511 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2610,Z6258,Z2610,Z2610⟩,Z3633⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z5639,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u63 Z2842 63),(R Z6456 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4315 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5270 u48 48),Z1082,Z1082⟩,⟨Z2151,Z5982,Z2151,Z2151⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6890,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4930 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1360,(R Z5392 u90 90),Z1360,Z1360⟩,⟨Z2431,Z6146,Z2431,Z2431⟩,Z3498⟩,⟨⟨Z618,Z5043,Z618,Z618⟩,⟨(R Z1654 u128 128),(R (R Z5544 u48 48) u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u99 Z2655 99),(R Z6312 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3710⟩,⟨⟨(R u76 Z801 76),(R (R Z5149 u20 20) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u99 Z1853 99),(R Z5687 u48 48),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u57 Z2941 57),Z6524,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4408 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u118 118),Z5299,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2210 u35 35),Z6018,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3333,Z6929,Z3333,Z3333⟩⟩,⟨⟨(R Z462 u12 12),(R Z4957 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1389,(R Z5429 u93 93),Z1389,Z1389⟩,⟨(R u57 Z2515 57),Z6180,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3545⟩,⟨⟨Z654,(R (R (R Z5075 u20 20) u84 84) u90 90),Z654,Z654⟩,⟨(R u65 Z1703 65),(R (R Z5568 u48 48) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2703 120),Z6366,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3756⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5172 u20 20) u48 48) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1902 102),(R Z5769 u48 48),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2960 121),Z6572,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5179 u20 20) u84 84),Z864,Z864⟩,⟨(R u102 Z1957 102),Z5784,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨(R Z268 u8 8),Z4445,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u71 Z1158 71),(R (R Z5313 u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z6028,Z2245,Z2245⟩,⟨Z3352,Z6965,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z479 76),Z4962,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1426 76),(R Z5436 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2538 121),Z6192,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3551⟩,⟨⟨Z665,(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),Z665,Z665⟩,⟨Z1726,(R Z5579 u93 93),Z1726,Z1726⟩,⟨Z2719,(R Z6382 u104 104),Z2719,Z2719⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4168 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z938 u20 20) u23 23),Z5212,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5839 u48 48),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3032 57),(R Z6674 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4659 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R Z5340 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2299,(R Z6064 u28 28),Z2299,Z2299⟩,⟨Z3413,Z7294,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z574 76),Z4986,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,(R Z5475 u107 107),Z1553,Z1553⟩,⟨Z2576,Z6234,Z2576,Z2576⟩,Z3595⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1757 102),(R (R Z5618 u48 48) u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2767 u118 118),(R Z6430 u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4232,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u23 23),(R Z5238 u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2117 121),Z5960,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3123 u128 128),Z6764,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4916 u20 20) u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1296,(R (R Z5375 u48 48) u90 90),Z1296,Z1296⟩,⟨(R Z2346 u110 110),Z6114,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3458,(R (R Z7762 u28 28) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z591 76),(R Z5023 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5516 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2626,Z6278,Z2626,Z2626⟩,Z3666⟩,⟨⟨Z787,(R (R Z5123 u20 20) u84 84),Z787,Z787⟩,⟨Z1832,Z5666,Z1832,Z1832⟩,⟨(R u120 Z2857 120),Z6478,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4383 u93 93),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1100 u30 30),(R (R Z5278 u48 48) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2162,(R Z5992 u28 28),Z2162,Z2162⟩,⟨Z3318,(R Z6896 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4938 u90 90) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1366 u28 28),(R Z5406 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6158,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3506⟩,⟨⟨Z626,(R (R Z5061 u20 20) u84 84),Z626,Z626⟩,⟨Z1659,(R (R Z5551 u93 93) u107 107),Z1659,Z1659⟩,⟨Z2666,Z6334,Z2666,Z2666⟩,Z3718⟩,⟨⟨Z811,(R (R Z5155 u20 20) u84 84),Z811,Z811⟩,⟨Z1864,Z5700,Z1864,Z1864⟩,⟨(R u121 Z2949 121),(R Z6546 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4139 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,(R (R Z5188 u20 20) u84 84),Z884,Z884⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z5796 u48 48) u107 107),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6608,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u102 Z286 102),Z4505,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1167 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2280,Z6036,Z2280,Z2280⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩,⟨⟨Z493,(R Z4971 u93 93),Z493,Z493⟩,⟨(R (R Z1442 u84 84) u90 90),Z5444,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2547 121),Z6200,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3568⟩,⟨⟨Z679,(R (R (R Z5086 u20 20) u84 84) u90 90),Z679,Z679⟩,⟨(R u102 Z1739 102),(R Z5591 u48 48),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2729,Z6392,Z2729,Z2729⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4175 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z5218,Z958,Z958⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),Z5886,(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z3048 121),(R Z6688 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4715,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R (R Z5345 u48 48) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2313,Z6080,Z2313,Z2313⟩,⟨Z3427,Z7367,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z579 76),Z4994,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u63 Z1566 63),(R Z5488 u48 48),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2583,Z6242,Z2583,Z2583⟩,Z3613⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 Z1794 99),Z5626,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u62 Z2777 62),Z6438,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4263 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1073 u93 93),Z5243,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2131 u107 107),Z5968,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3191 62),(R Z6845 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4922,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5382 u90 90) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6122,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3472⟩,⟨⟨(R u76 Z595 76),(R Z5029 u48 48),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1635,(R Z5524 u93 93),Z1635,Z1635⟩,⟨(R u99 Z2642 99),Z6294,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3690⟩,⟨⟨Z794,(R (R Z5130 u20 20) u84 84),Z794,Z794⟩,⟨Z1836,(R Z5674 u107 107),Z1836,Z1836⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6500,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,Z3878⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4392 u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1105,Z5286,Z1105,Z1105⟩,⟨(R Z2185 u110 110),Z6000,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3322,Z6900,Z3322,Z3322⟩⟩,⟨⟨Z440,(R Z4944 u90 90),Z440,Z440⟩,⟨Z1373,(R Z5421 u93 93),Z1373,Z1373⟩,⟨(R (R Z2503 u110 110) u128 128),Z6166,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3522⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5066 u20 20) u48 48) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5557 u93 93) u107 107),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2680,Z6348,Z2680,Z2680⟩,Z3739⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1888,(R Z5755 u107 107),Z1888,Z1888⟩,⟨(R u121 Z2953 121),(R Z6554 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4151 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R Z5198 u90 90),Z909,Z909⟩,⟨(R u7 Z1986 7),(R Z5803 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6622,Z3018,Z3018⟩⟩,⟨⟨Z290,Z4583,Z290,Z290⟩,⟨(R u71 Z1174 71),(R Z5322 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2284 76),Z6044,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3376,Z7054,Z3376,Z3376⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z4975 u93 93),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5452,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,(R Z6214 u104 104),Z2560,Z2560⟩,Z3574⟩,⟨⟨Z689,(R (R Z5092 u20 20) u84 84),Z689,Z689⟩,⟨Z1746,(R Z5608 u107 107),Z1746,Z1746⟩,⟨(R Z2740 u61 61),Z6402,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4191 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5225 u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2083,Z5918,Z2083,Z2083⟩,⟨(R Z3092 u64 64),Z6700,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5353 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2320 u61 61),Z6090,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3445,(R Z7525 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z583 76),Z5000,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1600 u93 93),Z5494,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2602,Z6252,Z2602,Z2602⟩,Z3619⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5633 u48 48),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u63 Z2836 63),Z6448,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4289 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5252,Z1077,Z1077⟩,⟨Z2143,Z5976,Z2143,Z2143⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z6887,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4927,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1355,(R (R Z5388 u90 90) u107 107),Z1355,Z1355⟩,⟨(R u63 Z2418 63),Z6134,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3489⟩,⟨⟨Z599,(R Z5036 u48 48),Z599,Z599⟩,⟨Z1643,(R Z5530 u93 93),Z1643,Z1643⟩,⟨(R u99 Z2647 99),Z6304,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3696⟩,⟨⟨Z798,(R (R Z5134 u20 20) u84 84),Z798,Z798⟩,⟨(R u99 Z1847 99),Z5681,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6516 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5294 u48 48),Z1114,Z1114⟩,⟨Z2196,(R Z6012 u104 104),Z2196,Z2196⟩,⟨Z3326,(R Z6922 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z458,(R Z4952 u93 93),Z458,Z458⟩,⟨Z1381,(R Z5425 u93 93),Z1381,Z1381⟩,⟨Z2507,Z6174,Z2507,Z2507⟩,Z3530⟩,⟨⟨(R Z651 u93 93),(R (R Z5071 u20 20) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5562 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u120 Z2697 120),Z6360,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3749⟩,⟨⟨(R u65 Z845 65),(R (R Z5166 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R Z5761 u48 48),Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R Z6564 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4093 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4161 u20 20) u48 48) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5202 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z5819 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6660,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z294,(R Z4623 u48 48),Z294,Z294⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R Z5332 u90 90) u93 93),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R u76 Z2288 76),Z6054,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3385,Z7069,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z525 76),(R Z4982 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1541 126),Z5467,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2566,Z6224,Z2566,Z2566⟩,Z3589⟩,⟨⟨(R Z702 u110 110),(R (R Z5097 u20 20) u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1752,Z5612,Z1752,Z1752⟩,⟨(R Z2745 u61 61),(R Z6412 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4203,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,(R Z5231 u93 93),Z1041,Z1041⟩,⟨(R u57 Z2095 57),Z5950,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3117,Z6715,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1253 57),(R Z5357 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2339,Z6104,Z2339,Z2339⟩,⟨Z3452,(R (R Z7743 u28 28) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z587 76),Z5016,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1604 u127 127),(R (R Z5512 u93 93) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2611 u118 118),Z6260,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3635⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R Z5119 u20 20) u84 84),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1818,Z5643,Z1818,Z1818⟩,⟨(R (R Z2848 u23 23) u56 56),Z6460,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1083,Z5271,Z1083,Z1083⟩,⟨Z2154,Z5984,Z2154,Z2154⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6891 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4931,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1362 u28 28),(R Z5395 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6148,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3500⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1655 u128 128),(R Z5545 u93 93),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u99 Z2656 99),Z6314,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3712⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5150 u20 20) u48 48) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u99 Z1854 99),(R Z5688 u48 48),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u57 Z2945 57),Z6532,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),Z5301,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2213 u35 35),Z6020,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3337,Z6931,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z467 76),Z4958,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1390,Z5431,Z1390,Z1390⟩,⟨(R u57 Z2518 57),Z6182,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩,⟨⟨Z656,(R (R (R Z5076 u20 20) u84 84) u90 90),Z656,Z656⟩,⟨Z1712,(R (R Z5570 u48 48) u93 93),Z1712,Z1712⟩,⟨(R u120 Z2704 120),Z6368,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3757⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5173 u20 20) u48 48) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1903 102),(R Z5772 u48 48),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2961 121),Z6578,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4131 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R (R Z5181 u20 20) u84 84),Z873,Z873⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R Z5789 u48 48) u107 107),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6592,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4448,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u71 Z1161 71),(R Z5314 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2250,Z6030,Z2250,Z2250⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z481 76),(R Z4966 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1427,Z5437,Z1427,Z1427⟩,⟨(R u121 Z2541 121),(R Z6194 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3563⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1732,Z5588,Z1732,Z1732⟩,⟨Z2723,(R Z6384 u104 104),Z2723,Z2723⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4169 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5213 u107 107),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5841 u48 48),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3033 57),(R Z6678 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4667 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R Z5342 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2304,Z6066,Z2304,Z2304⟩,⟨Z3422,(R Z7297 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z575 76),Z4987,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1554,(R Z5479 u107 107),Z1554,Z1554⟩,⟨Z2579,Z6236,Z2579,Z2579⟩,Z3596⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,(R Z5619 u107 107),Z1758,Z1758⟩,⟨(R Z2769 u118 118),(R Z6432 u104 104),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4237,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1053,Z5239,Z1053,Z1053⟩,⟨(R u121 Z2119 121),Z5962,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4917 u20 20) u84 84),Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5376 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z6116,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,(R Z7764 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z592 76),(R Z5024 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5517 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2631,Z6284,Z2631,Z2631⟩,Z3668⟩,⟨⟨Z788,(R (R Z5125 u20 20) u84 84),Z788,Z788⟩,⟨Z1833,Z5668,Z1833,Z1833⟩,⟨(R u120 Z2858 120),Z6484,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4385 u93 93) u107 107),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1101 u30 30),(R Z5279 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2164,Z5994,Z2164,Z2164⟩,⟨Z3319,Z6897,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R Z4939 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R Z5413 u90 90),Z1369,Z1369⟩,⟨(R (R Z2453 u107 107) u127 127),Z6160,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3517⟩,⟨⟨Z629,(R (R Z5063 u20 20) u84 84),Z629,Z629⟩,⟨(R u1 Z1666 1),(R (R (R Z5552 u48 48) u93 93) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,Z6336,Z2668,Z2668⟩,Z3733⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1870 u104 104),Z5703,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2950 121),(R Z6548 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4140 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R Z5193 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R Z5798 u48 48) u107 107),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6610 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,Z4507,Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z5319 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2281 76),Z6038,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3372,Z7023,Z3372,Z3372⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z4972 u48 48) u93 93),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1458,(R Z5445 u107 107),Z1458,Z1458⟩,⟨(R u121 Z2548 121),Z6202,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3569⟩,⟨⟨Z680,(R (R (R Z5088 u20 20) u84 84) u93 93),Z680,Z680⟩,⟨Z1740,Z5592,Z1740,Z1740⟩,⟨Z2732,Z6394,Z2732,Z2732⟩,Z3786⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4176 u20 20) u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z961,Z5220,Z961,Z961⟩,⟨(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),Z5898,(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3059 121),Z6690,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4904 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R Z5346 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2316 u61 61),(R Z6082 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3428,(R (R Z7448 u28 28) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z580 76),(R Z4995 u48 48),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5489 u48 48),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2584,Z6244,Z2584,Z2584⟩,Z3614⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1797 99),Z5627,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u62 Z2781 62),Z6440,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4275 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u93 93),Z5245,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2136,Z5970,Z2136,Z2136⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6884,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4923 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1341,Z1341⟩,⟨Z2401,Z6124,Z2401,Z2401⟩,Z3473⟩,⟨⟨(R u76 Z596 76),Z5030,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1637,(R (R Z5525 u48 48) u93 93),Z1637,Z1637⟩,⟨Z2643,Z6296,Z2643,Z2643⟩,Z3691⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5131 u20 20) u48 48) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1837,(R Z5676 u107 107),Z1837,Z1837⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6510,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4393 u48 48) u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1108,Z5288,Z1108,Z1108⟩,⟨Z2186,Z6006,Z2186,Z2186⟩,⟨Z3323,Z6911,Z3323,Z3323⟩⟩,⟨⟨Z446,(R (R Z4945 u48 48) u90 90),Z446,Z446⟩,⟨Z1375,(R (R Z5422 u93 93) u107 107),Z1375,Z1375⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6168,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3524⟩,⟨⟨Z647,(R (R Z5067 u20 20) u84 84),Z647,Z647⟩,⟨(R u65 Z1692 65),(R (R Z5559 u48 48) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2693 120),Z6352,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3741⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1893 u38 38),(R Z5756 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2954 121),(R Z6558 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4153 u20 20) u84 84) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5199 u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z5812 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6654 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4595 u48 48) u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1175 71),(R (R Z5327 u90 90) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2285,Z6046,Z2285,Z2285⟩,⟨Z3378,Z7055,Z3378,Z3378⟩⟩,⟨⟨(R Z519 u15 15),(R Z4977 u93 93),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5464 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2561,(R Z6216 u104 104),Z2561,Z2561⟩,Z3575⟩,⟨⟨Z692,(R (R Z5094 u20 20) u84 84),Z692,Z692⟩,⟨(R u102 Z1749 102),Z5609,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2741 u61 61),Z6404,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4195,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u67 67),(R Z5227 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 Z2086 57),Z5922,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6704,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4908 u20 20) u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5354 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2321 u61 61),Z6092,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,(R (R Z7526 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z584 76),(R Z5012 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5495,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2607 u118 118),(R Z6254 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3620⟩,⟨⟨Z754,(R (R Z5115 u20 20) u84 84),Z754,Z754⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z5634 u48 48),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨Z2837,Z6452,Z2837,Z2837⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4291 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5256,Z1079,Z1079⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨(R u63 Z3231 63),Z6888,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4928 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,(R (R Z5390 u48 48) u90 90),Z1358,Z1358⟩,⟨(R (R Z2423 u15 15) u48 48),Z6136,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3491⟩,⟨⟨Z606,(R Z5037 u48 48),Z606,Z606⟩,⟨Z1646,(R (R Z5542 u93 93) u107 107),Z1646,Z1646⟩,⟨(R u99 Z2649 99),Z6308,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3707⟩,⟨⟨Z799,(R (R Z5136 u20 20) u84 84),Z799,Z799⟩,⟨(R u99 Z1848 99),Z5683,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u57 Z2939 57),Z6518,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4405 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R Z5296 u48 48),Z1116,Z1116⟩,⟨Z2202,Z6014,Z2202,Z2202⟩,⟨Z3327,Z6923,Z3327,Z3327⟩⟩,⟨⟨Z459,Z4953,Z459,Z459⟩,⟨Z1384,(R Z5426 u93 93),Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z6176,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩,⟨⟨Z652,(R (R (R Z5073 u20 20) u84 84) u90 90),Z652,Z652⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5566 u48 48) u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u120 Z2698 120),(R Z6362 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3753⟩,⟨⟨(R u65 Z847 65),(R (R Z5168 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1899 102),Z5762,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2958 121),(R Z6566 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4095 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4163 u20 20) u48 48) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5203 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5821 u48 48),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6664,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4624 u48 48),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z5333 u48 48) u90 90) u93 93),(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,⟨(R Z2289 u107 107),Z6056,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3386,(R Z7072 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z531,Z4983,Z531,Z531⟩,⟨(R u126 Z1542 126),Z5468,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2567,Z6226,Z2567,Z2567⟩,Z3591⟩,⟨⟨(R Z703 u110 110),(R (R Z5098 u20 20) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1753,Z5613,Z1753,Z1753⟩,⟨Z2761,Z6416,Z2761,Z2761⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4219 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u23 23),(R Z5233 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u57 Z2097 57),Z5954,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3118 u128 128),Z6716,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4913 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1254 57),(R Z5361 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2342 u110 110),Z6106,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3454,(R Z7744 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z588 76),Z5019,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5513 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2612 u118 118),Z6262,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3656⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u48 48),(R (R (R Z5120 u20 20) u48 48) u84 84),(R (R (R Z782 u8 8) u15 15) u48 48),(R (R (R Z782 u8 8) u15 15) u48 48)⟩,⟨Z1829,Z5645,Z1829,Z1829⟩,⟨(R u120 Z2852 120),Z6464,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5272,Z1088,Z1088⟩,⟨Z2157,Z5986,Z2157,Z2157⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6892,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4933,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R (R Z5397 u48 48) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u107 107),(R Z6150 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3501⟩,⟨⟨(R Z621 u15 15),(R (R Z5058 u20 20) u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1656 u128 128),(R Z5546 u93 93),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u99 Z2658 99),Z6316,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3713⟩,⟨⟨(R u76 Z803 76),(R (R Z5151 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1858,(R Z5689 u48 48),Z1858,Z1858⟩,⟨(R u57 Z2946 57),(R Z6534 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4049 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4431,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u118 118),Z5303,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2215 u35 35),Z6022,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3339,Z6932,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z470 76),(R Z4959 u48 48),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1391,Z5433,Z1391,Z1391⟩,⟨(R u57 Z2521 57),Z6184,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3547⟩,⟨⟨Z657,(R (R (R Z5078 u20 20) u84 84) u90 90),Z657,Z657⟩,⟨Z1714,(R Z5573 u93 93),Z1714,Z1714⟩,⟨Z2706,Z6370,Z2706,Z2706⟩,Z3763⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5174 u20 20) u48 48) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1905 102),Z5774,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2962 121),Z6580,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4121 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z881,(R (R Z5183 u20 20) u84 84),Z881,Z881⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5790 u107 107),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6596,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4452,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u71 Z1163 71),(R Z5315 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,Z6032,Z2256,Z2256⟩,⟨Z3355,(R Z6995 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z484,(R Z4967 u93 93),Z484,Z484⟩,⟨(R u76 Z1430 76),Z5438,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2542 121),(R Z6196 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3564⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1734 u38 38),(R Z5589 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2725,Z6386,Z2725,Z2725⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4171 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5215 u48 48),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u71 Z2023 71),(R Z5848 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),(R Z6680 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4668 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5343 u90 90) u107 107),Z1222,Z1222⟩,⟨Z2308,Z6068,Z2308,Z2308⟩,⟨Z3424,(R Z7356 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z577 76),Z4992,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 Z1557 63),(R Z5481 u48 48),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2581,Z6238,Z2581,Z2581⟩,Z3609⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,(R Z5621 u107 107),Z1762,Z1762⟩,⟨(R Z2770 u118 118),Z6434,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4245,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1056,(R Z5240 u48 48),Z1056,Z1056⟩,⟨(R u121 Z2126 121),Z5964,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6843 u28 28) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4919 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5377 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z6118,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3470⟩,⟨⟨(R u76 Z593 76),(R Z5025 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5522 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u35 35),Z6288,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3670⟩,⟨⟨(R u76 Z790 76),(R (R Z5128 u20 20) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1834,Z5670,Z1834,Z1834⟩,⟨(R Z2877 u127 127),Z6488,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3876⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4387 u93 93) u107 107),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1103,(R Z5283 u107 107),Z1103,Z1103⟩,⟨Z2177,Z5996,Z2177,Z2177⟩,⟨Z3320,Z6898,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z431 65),(R Z4942 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,(R Z5418 u93 93),Z1370,Z1370⟩,⟨Z2487,Z6162,Z2487,Z2487⟩,Z3519⟩,⟨⟨Z632,(R (R (R Z5064 u20 20) u84 84) u107 107),Z632,Z632⟩,⟨(R u1 Z1677 1),(R (R Z5553 u93 93) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2669,Z6340,Z2669,Z2669⟩,Z3735⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5753 u107 107),Z1871,Z1871⟩,⟨(R u121 Z2951 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4141 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R (R Z5194 u90 90) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1977,(R (R Z5800 u48 48) u107 107),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6614,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4555 u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1171 71),(R (R Z5320 u48 48) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2282,Z6040,Z2282,Z2282⟩,⟨Z3373,Z7024,Z3373,Z3373⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z4973 u93 93),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1461,(R Z5447 u48 48),Z1461,Z1461⟩,⟨(R u121 Z2550 121),Z6210,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3570⟩,⟨⟨Z683,(R (R Z5089 u20 20) u84 84),Z683,Z683⟩,⟨(R u102 Z1743 102),Z5594,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2735,Z6398,Z2735,Z2735⟩,Z3787⟩⟩,⟨⟨⟨Z35,(R (R Z4183 u20 20) u84 84),Z35,Z35⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5222 u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),Z5902,(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6694,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R Z5347 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2318 u61 61),(R Z6084 u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3430,Z7458,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z581 76),Z4996,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1584,(R Z5490 u48 48),Z1584,Z1584⟩,⟨Z2585,Z6246,Z2585,Z2585⟩,Z3615⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1803 99),Z5628,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u62 Z2790 62),Z6444,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4280 u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1075 u93 93),Z5250,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2140,Z5972,Z2140,Z2140⟩,⟨(R u126 Z3199 126),Z6885,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4924,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1352,(R (R Z5384 u90 90) u107 107),Z1352,Z1352⟩,⟨(R u63 Z2413 63),Z6126,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3475⟩,⟨⟨(R u76 Z597 76),Z5031,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1638,(R Z5526 u93 93),Z1638,Z1638⟩,⟨(R u99 Z2645 99),Z6300,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3692⟩,⟨⟨(R u76 Z796 76),(R (R Z5132 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1839 u35 35),(R Z5678 u107 107),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6512,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,Z3880⟩⟩,⟨⟨⟨Z194,(R (R Z4395 u48 48) u93 93),Z194,Z194⟩,⟨Z1110,(R Z5292 u48 48),Z1110,Z1110⟩,⟨(R Z2187 u110 110),Z6008,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3324,Z6918,Z3324,Z3324⟩⟩,⟨⟨Z447,(R Z4947 u90 90),Z447,Z447⟩,⟨Z1376,(R Z5423 u93 93),Z1376,Z1376⟩,⟨(R (R Z2505 u104 104) u128 128),Z6170,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3525⟩,⟨⟨(R Z649 u93 93),(R (R Z5068 u20 20) u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1694 65),(R Z5560 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2694,Z6354,Z2694,Z2694⟩,Z3742⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1894 u38 38),(R Z5757 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2955 121),(R Z6560 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5200 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z5817 u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6656 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4605 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1182,(R (R Z5328 u90 90) u93 93),Z1182,Z1182⟩,⟨(R u76 Z2286 76),Z6050,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3382,(R Z7058 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z520 76),Z4979,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5465,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2563,Z6218,Z2563,Z2563⟩,Z3577⟩,⟨⟨Z695,(R (R (R Z5095 u20 20) u48 48) u84 84),Z695,Z695⟩,⟨(R u102 Z1750 102),(R Z5610 u48 48),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2743 u61 61),Z6408,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4197 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5228 u48 48) u93 93),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z5930,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6708,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4909 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),(R Z5355 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2332,Z6100,Z2332,Z2332⟩,⟨Z3447,(R (R Z7692 u28 28) u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z585 76),(R Z5014 u48 48),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5509 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2608 u118 118),(R Z6256 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3632⟩,⟨⟨Z758,(R (R Z5117 u20 20) u84 84),Z758,Z758⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5636 u48 48),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u63 Z2839 63),(R Z6454 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4307 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1080,Z5269,Z1080,Z1080⟩,⟨Z2147,Z5980,Z2147,Z2147⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6889,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4929,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,(R Z5391 u90 90),Z1359,Z1359⟩,⟨Z2429,Z6138,Z2429,Z2429⟩,Z3495⟩,⟨⟨Z609,(R Z5040 u48 48),Z609,Z609⟩,⟨Z1649,(R Z5543 u93 93),Z1649,Z1649⟩,⟨(R u99 Z2651 99),(R Z6310 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3708⟩,⟨⟨Z800,(R (R (R Z5148 u20 20) u84 84) u107 107),Z800,Z800⟩,⟨(R u99 Z1852 99),Z5685,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u57 Z2940 57),Z6520,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4407 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,Z5298,Z1119,Z1119⟩,⟨Z2208,Z6016,Z2208,Z2208⟩,⟨Z3331,Z6926,Z3331,Z3331⟩⟩,⟨⟨Z460,Z4956,Z460,Z460⟩,⟨Z1388,(R Z5427 u93 93),Z1388,Z1388⟩,⟨(R u57 Z2512 57),Z6178,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3534⟩,⟨⟨Z653,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z653,Z653⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5567 u48 48) u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2700,(R Z6364 u28 28),Z2700,Z2700⟩,Z3754⟩,⟨⟨(R u65 Z849 65),(R (R Z5170 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1900 102),(R Z5768 u48 48),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2959 121),(R Z6568 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4165 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5206 u90 90),Z917,Z917⟩,⟨(R u71 Z2018 71),Z5824,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6668,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),Z4643,(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R Z5334 u90 90) u93 93),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,⟨Z3388,(R (R Z7132 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4984 u48 48),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u126 Z1546 126),Z5469,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2572,Z6230,Z2572,Z2572⟩,Z3593⟩,⟨⟨(R Z704 u110 110),(R (R Z5100 u20 20) u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u102 Z1755 102),Z5615,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2764,Z6426,Z2764,Z2764⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4221,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u23 23),Z5235,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u57 Z2100 57),Z5956,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3119 u128 128),Z6732,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4914 u20 20) u48 48) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R (R Z5373 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),Z6108,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3455,(R (R Z7759 u28 28) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z589 76),(R Z5021 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1606,(R (R Z5514 u48 48) u93 93),Z1606,Z1606⟩,⟨Z2613,Z6272,Z2613,Z2613⟩,Z3663⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R Z5121 u20 20) u84 84),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1830,Z5664,Z1830,Z1830⟩,⟨(R u120 Z2854 120),Z6472,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4375 u93 93),Z141,Z141⟩,⟨Z1089,Z5273,Z1089,Z1089⟩,⟨Z2159,Z5988,Z2159,Z2159⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6893,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4935,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R Z5398 u48 48) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6152 u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3503⟩,⟨⟨(R Z623 u15 15),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1657 u128 128),(R Z5547 u93 93),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u99 Z2659 99),Z6318,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3715⟩,⟨⟨Z804,(R (R Z5152 u20 20) u84 84),Z804,Z804⟩,⟨Z1859,(R Z5691 u48 48),Z1859,Z1859⟩,⟨(R u57 Z2947 57),(R Z6536 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4435 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u118 118),Z5305,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2242,Z6024,Z2242,Z2242⟩,⟨Z3341,Z6933,Z3341,Z3341⟩⟩,⟨⟨Z473,Z4960,Z473,Z473⟩,⟨Z1392,(R Z5434 u107 107),Z1392,Z1392⟩,⟨(R u57 Z2522 57),Z6186,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3548⟩,⟨⟨Z659,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z659,Z659⟩,⟨Z1715,(R Z5575 u93 93),Z1715,Z1715⟩,⟨(R u120 Z2709 120),Z6378,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3775⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5176 u20 20) u48 48) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z5775,Z1914,Z1914⟩,⟨(R u121 Z2963 121),(R Z6584 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34914 ok34914)
