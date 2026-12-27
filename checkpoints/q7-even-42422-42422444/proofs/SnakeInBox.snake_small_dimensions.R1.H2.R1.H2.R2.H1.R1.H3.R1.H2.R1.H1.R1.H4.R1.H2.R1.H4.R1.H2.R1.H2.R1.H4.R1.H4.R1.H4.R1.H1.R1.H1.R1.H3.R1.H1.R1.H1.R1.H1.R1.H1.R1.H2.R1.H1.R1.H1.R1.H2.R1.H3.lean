import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026922976333217803) (lf 1071961177267748926) (lf 57349)) (node (lf 15369281669) (lf 9371981911925203976236) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 9371972926716181774420) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 6051207673089068548108) (lf 15906480301) (lf 15906480301))) (node (node (lf 13490069641) (lf 126455380754476) (lf 8781650087062056714310) (lf 13490069641)) (node (lf 1062946280693907596) (lf 1035926877456089140) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 129756131000460) (lf 138001058463756) (lf 129756131000460) (lf 129756131000460)) (node (lf 8523800679) (lf 8781650055176219508748) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 13691076684) (lf 10134659219) (lf 10134659219)) (node (lf 29140413874196) (lf 1144046255204073526) (lf 29140413874196) (lf 29140413874196)) (node (lf 531476438982475846) (lf 1130507971483648042) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 3227927) (lf 6125057710773940551712) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 7379508371979579588652) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272048) (lf 9372026958916594040896) (lf 106115624272048) (lf 106115624272048)) (node (lf 6913040483) (lf 7305631303900850290696) (lf 6913040483) (lf 6913040483)) (node (lf 3162479) (lf 792724800862027814) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335429) (lf 1035937874518523976) (lf 999917876880851032) (lf 1335429)) (node (lf 12416589991) (lf 9371783757939645825076) (lf 12416589991) (lf 12416589991)) (node (lf 57730333810761) (lf 8855473103149164445786) (lf 57730333810761) (lf 57730333810761)) (node (lf 110621361578709332299202606) (lf 7453223273088327909388) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 112710479093893) (lf 139650057355316) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 900825483422728246) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1130534358286712852) (lf 16040714439) (lf 16040714439)) (node (lf 2056411) (lf 8781442893991406600212) (lf 2056411) (lf 2056411))) (node (node (lf 99516339626131) (lf 125359358771296) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515701) (lf 8855392020763685584954) (lf 1515701) (lf 1515701)) (node (lf 6308978762) (lf 138001461477438) (lf 6308978762) (lf 6308978762)) (node (lf 3227943) (lf 765699902952259616) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884652048) (lf 1035922479140749356) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 8855419050058031251528) (lf 14161633475) (lf 14161633475)) (node (lf 55531914428452) (lf 792708306576998408) (lf 55531914428452) (lf 55531914428452)) (node (lf 12886007872) (lf 891803992664358950) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 4630618117) (lf 123154362876000) (lf 8191264200311683235902) (lf 4630618117)) (node (lf 58827831894059) (lf 900818888634728500) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 9371981942711529554020) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913489) (lf 7010555458514021908492) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81605370723245044590002182) (lf 116560715481146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 1144024264971190326) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 696403) (lf 1130494776672829472) (lf 696403) (lf 696403)) (node (lf 9408965512754617893054) (lf 909808495569223700) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86871553228934) (lf 7527046286976412385308) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211759) (lf 7822320312737077985344) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701855) (lf 138001997692998) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277119) (lf 891800694129475616) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 900814490588217388) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 954875278302806092) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 882780299124572168) (lf 131407143526599) (lf 131407143526599)) (node (lf 17046757502) (lf 882798990822244394) (lf 17046757502) (lf 17046757502)))) (node (node (node (lf 73735) (lf 123155772080156) (lf 972885277557784644) (lf 73735)) (node (lf 26941055082509) (lf 9371900851529957670964) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 138001058430984) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 7305793435686459179020) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 131954281152576) (lf 5435957261) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 119853881704502) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 46734747664404) (lf 1130514568150859812) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195149) (lf 891813891356016662) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 7822338307344378200092) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 8265123235300205346880) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1144036915530023070) (lf 7453115184498247565320) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3342667) (lf 7231979450987862016036) (lf 3342667) (lf 3342667))) (node (node (lf 55528894275619) (lf 8265123224305089069100) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 8855473095452583051340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227529) (lf 5534689831825006821388) (lf 62129454227529) (lf 62129454227529)) (node (lf 1080958476085461003) (lf 855780693203468336) (lf 1080958476085461003) (lf 1080958476085461003))))) (node (node (node (node (lf 548869) (lf 900825487650652224) (lf 107764488405060) (lf 548869)) (node (lf 56628540203047) (lf 900818886352879668) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 1080980466318524500) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574827) (lf 675616915288408076) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 614411) (lf 12080037940) (lf 999910174930747466) (lf 614411)) (node (lf 3288719403) (lf 1144013269855191092) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 137998105378828) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 720657309608706068) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237139) (lf 123159530176596) (lf 1237139) (lf 1237139)) (node (lf 101167217918116) (lf 8265006138411358617658) (lf 101167217918116) (lf 101167217918116)) (node (lf 5973385289) (lf 138000118448170) (lf 5973385289) (lf 5973385289)) (node (lf 3178785) (lf 738678305187987488) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 8264952087519248678956) (lf 12819112095) (lf 12819112095)) (node (lf 106115221553312) (lf 8855355999663247949896) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504023779) (lf 6493992579054663139336) (lf 15504023779) (lf 15504023779)) (node (lf 3342703) (lf 909828290939273254) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597575) (lf 981896878013235276) (lf 7305793463174249873470) (lf 1597575)) (node (lf 11879620745) (lf 8043645206227906461748) (lf 11879620745) (lf 11879620745)) (node (lf 3837319128084159971396) (lf 9372026973210245202010) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 132507192058031) (lf 7453232280287582666764) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891648401540) (lf 13690830902) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452267) (lf 1008911876090232886) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192783) (lf 1130496975025029142) (lf 62128917192783) (lf 62128917192783)) (node (lf 2089087) (lf 999900282278887444) (lf 2089087) (lf 2089087))) (node (node (lf 117108525670533) (lf 139653010145376) (lf 117108525670533) (lf 117108525670533)) (node (lf 4161232946) (lf 8855419042361449857082) (lf 4161232946) (lf 4161232946)) (node (lf 14967070931) (lf 16845832296) (lf 14967070931) (lf 14967070931)) (node (lf 3162411) (lf 792721502327144480) (lf 3162411) (lf 3162411))) (node (node (lf 123705863954589) (lf 8043618180232095678508) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505150531) (lf 1026930673317609544) (lf 55530505150531) (lf 55530505150531)) (node (lf 129757741859012) (lf 891813890416492552) (lf 129757741859012) (lf 129757741859012)) (node (lf 14228185172) (lf 8781650069469870669862) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 9463472261) (lf 1080989262411497483) (lf 1071961172301447230) (lf 9463472261)) (node (lf 102816082665643) (lf 8043699249423435006004) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385855918090) (lf 1080990361923174502) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129789796432) (lf 792710507210866700) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1695889) (lf 126456320278586) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 1026932871938015286) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 1130507970812559392) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 1071938082557263892) (lf 3252619) (lf 3252619))) (node (node (lf 12550660253) (lf 774704904928591900) (lf 12550660253) (lf 12550660253)) (node (lf 69823216705591) (lf 8855337980866691924032) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 138002266128458) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195205) (lf 828753601907441700) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 8043699245025388494892) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 8486484170782192386124) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726941351) (lf 891787498379329544) (lf 135805726941351) (lf 135805726941351)) (node (lf 837764092583575563) (lf 909820588586516522) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 1122439) (lf 131951865233436) (lf 999906876395864132) (lf 1122439)) (node (lf 26391299260428) (lf 981883681927544884) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633099844) (lf 1130514566271811592) (lf 43985633099844) (lf 43985633099844)) (node (lf 2056439) (lf 7453376395475658784780) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 119860189937736) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 1035951066443415606) (lf 3557187603) (lf 3557187603)) (node (lf 117112149942421) (lf 1130496976098770982) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326221) (lf 7305766419586253045782) (lf 3326221) (lf 3326221))) (node (node (lf 1946320908) (lf 8412670146501176623132) (lf 1946320908) (lf 1946320908)) (node (lf 1144019871287591070) (lf 9371927879724791709760) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332689952801) (lf 7231790284410349322248) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260753) (lf 882795692287361060) (lf 3260753) (lf 3260753))) (node (node (lf 10773132750418740527108) (lf 9371927868729675431980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6912811079) (lf 8265123246295321624660) (lf 6912811079) (lf 6912811079)) (node (lf 1621357445551800392) (lf 6272559594774731063308) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 837768490630152203) (lf 882802290967740464) (lf 837768490630152203) (lf 837768490630152203))))) (node (node (node (node (lf 286731) (lf 981890280943468608) (lf 108864000032838) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1008905279020384308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 8486511200076538052698) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856897071) (lf 7231844329804901122060) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 80999653353768227677749252) (lf 112162266251316) (lf 122052770775120) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 918836583665713206) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1130494775867523092) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 738671708118220820) (lf 17114783975) (lf 17114783975))) (node (node (lf 1728659) (lf 131955623329876) (lf 1728659) (lf 1728659)) (node (lf 34638307680279) (lf 9371810782835944980538) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622493385) (lf 138001058758704) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293473) (lf 7231871362397781671968) (lf 3293473) (lf 3293473))) (node (node (lf 1826975) (lf 8855247897879028072492) (lf 1826975) (lf 1826975)) (node (lf 5033746499) (lf 8412670170690432434248) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 747672310303211528) (lf 15504007331) (lf 15504007331)) (node (lf 1105931) (lf 101166210678822) (lf 1105931) (lf 1105931)))) (node (node (node (lf 873787397950718084) (lf 1080976068271767563) (lf 8781532989073698357310) (lf 873787397950718084)) (node (lf 101166882275492) (lf 864790091615698996) (lf 101166882275492) (lf 101166882275492)) (node (lf 119310502109321) (lf 1035951066711900256) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773452463) (lf 7010528436916257636364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253969) (lf 15301640246) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 1080969471201902646) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 1130511268676403222) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826907979838) (lf 855765300040679444) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 954848892909928580) (lf 139653278580836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325107) (lf 9371954898024021098554) (lf 12819325107) (lf 12819325107)) (node (lf 1826911) (lf 138001460625470) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 101165808025632) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454621) (lf 8043645201829859950636) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 8855473093253559795784) (lf 55531042086981) (lf 55531042086981)) (node (lf 129757741613220) (lf 1071957875511640072) (lf 129757741613220) (lf 129757741613220)) (node (lf 15033491552) (lf 101166478917674) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 999903577860980798) (lf 10000375941)) (node (lf 95669055742114) (lf 918833287144243252) (lf 95669055742114) (lf 95669055742114)) (node (lf 120410282221763) (lf 1130480481410842632) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192107185) (lf 101164465651724) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433759) (lf 109964048269376) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 1026937269984591926) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 1130525562998865952) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935))) (node (node (lf 14698373277) (lf 8043591149838238384156) (lf 14698373277) (lf 14698373277)) (node (lf 96114251522628260181950494) (lf 8486421113790339317824) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862815) (lf 138004682096720) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162439) (lf 7453250307880231714852) (lf 3162439) (lf 3162439))) (node (node (lf 11476983971) (lf 9371864818334892130348) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 8486511192379956658252) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 8781541966586139164680) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 918828887084204043) (lf 999892582744703018) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1122313) (lf 102266124582956) (lf 972886377069412422) (lf 1122313)) (node (lf 130303739125925) (lf 8486511179185817124916) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 1130534357481406472) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056419) (lf 8781541968785162420236) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 13422641224) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 1035953265466703926) (lf 12148170915) (lf 12148170915)) (node (lf 972894631594852500) (lf 1130512369261789222) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260687) (lf 7305793441184017317910) (lf 3260687) (lf 3260687))) (node (node (lf 10537312397) (lf 1008892085552283676) (lf 10537312397) (lf 10537312397)) (node (lf 4362584112) (lf 1026926275271098432) (lf 4362584112) (lf 4362584112)) (node (lf 53332622835744) (lf 8191020976244990836744) (lf 53332622835744) (lf 53332622835744)) (node (lf 3277145) (lf 8191246171619522560036) (lf 3277145) (lf 3277145))) (node (node (lf 15369281699) (lf 8855446056262632734764) (lf 15369281699) (lf 15369281699)) (node (lf 127007486189767) (lf 8855419056655101018196) (lf 127007486189767) (lf 127007486189767)) (node (lf 60480320978986) (lf 7231790286609372577804) (lf 60480320978986) (lf 60480320978986)) (node (lf 102258474139659) (lf 96764003221552) (lf 102258474139659) (lf 102258474139659))))) (node (node (node (node (lf 548899) (lf 1144019866924613643) (lf 118759604551760) (lf 548899)) (node (lf 1035923583015338118) (lf 1144013269854765108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 8486529214475047567450) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 720652913172807692) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81000834017453136196747268) (lf 125356405981236) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449468967) (lf 1026922976333217846) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 1130507970007253012) (lf 13893198023) (lf 13893198023)) (node (lf 16510550200) (lf 765693305882492948) (lf 16510550200) (lf 16510550200))) (node (node (lf 46732801187861) (lf 126458467762266) (lf 46732801187861) (lf 46732801187861)) (node (lf 531458844581576742) (lf 7822338323837052616762) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 123159866671304) (lf 138000521101360) (lf 123159866671304) (lf 123159866671304)) (node (lf 3309861) (lf 747685506053357600) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 918828887084285996) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 9371900862525073948744) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 765686710423339016) (lf 55531981545509) (lf 55531981545509)) (node (lf 12080701492) (lf 882796791798988838) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 2483101701) (lf 1026940568519524363) (lf 891817186803892286) (lf 2483101701)) (node (lf 101166882259080) (lf 7822320306140008218676) (lf 101166882259080) (lf 101166882259080)) (node (lf 118760746287240) (lf 1144037459111002208) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144046262788145326) (lf 765688907835981836) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 385035) (lf 17046683702) (lf 385035) (lf 385035)) (node (lf 62125695672337) (lf 1008916274136809526) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461298487312) (lf 1130525562327777302) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1148555360443678942) (lf 882786897804951572) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 954862087519248516) (lf 16107044970) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564735) (lf 1035930175990972474) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 1130514570298343492) (lf 6510338127) (lf 6510338127)) (node (lf 3309873) (lf 882793493264105504) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880453079196) (lf 7527172396562072010796) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112713432342723) (lf 9372026963314640552008) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273252903) (lf 8191210127429340741640) (lf 57731273252903) (lf 57731273252903)) (node (lf 15435874315) (lf 8191210146121038413866) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 13221666949) (lf 109961632350236) (lf 891820483728162884) (lf 13221666949)) (node (lf 1417261) (lf 8412670159695316156468) (lf 1417261) (lf 1417261)) (node (lf 119860593524939) (lf 1130493675550572552) (lf 119860593524939) (lf 119860593524939)) (node (lf 16175186096) (lf 7453340366678639755276) (lf 16175186096) (lf 16175186096))) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 1144030862041055286) (lf 12953460881) (lf 12953460881)) (node (lf 48933972254741) (lf 1130500274499485732) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 828753600967917590) (lf 3260681) (lf 3260681))) (node (node (lf 119857371906194) (lf 1026906483658768412) (lf 119857371906194) (lf 119857371906194)) (node (lf 140200686117039) (lf 8486457142587358347328) (lf 140200686117039) (lf 140200686117039)) (node (lf 1008928926708908190) (lf 5460866824533992112136) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342663) (lf 7010555471708161441828) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 8486457131592242069548) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 8486529206778466173004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870067985174806694) (lf 8191327221019652587528) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 981879282806915083) (lf 7231979457584931782704) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 1188989884648439812) (lf 116559775957036) (lf 8191327255104513048646) (lf 1188989884648439812)) (node (lf 130304007577741) (lf 8486529193584326639668) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756131049668) (lf 1130493675819008012) (lf 129756131049668) (lf 129756131049668)) (node (lf 1859763) (lf 8781559983183671934988) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 119860458373196) (lf 11879587985) (lf 11879587985)) (node (lf 837768498751226002) (lf 1080990361923141686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6376071191) (lf 137999850209318) (lf 6376071191) (lf 6376071191)) (node (lf 3195157) (lf 891795196571336726) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 1035913683316555804) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 8855473088855513284672) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101313184) (lf 7305586267904576503816) (lf 15101313184) (lf 15101313184)) (node (lf 3178857) (lf 90166933454884) (lf 3178857) (lf 3178857))) (node (node (lf 11611185285) (lf 8855464070661142249516) (lf 11611185285) (lf 11611185285)) (node (lf 1035937878814244998) (lf 8855446078252865290324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177933) (lf 7969660049559096819724) (lf 16175177933) (lf 16175177933)) (node (lf 126452897726518) (lf 891817192172601406) (lf 126452897726518) (lf 126452897726518)))))) (node (node (node (node (node (lf 90117) (lf 102261695397899) (lf 891820490707484740) (lf 90117)) (node (lf 125906229436549) (lf 1080958476085968940) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 1035944469642133588) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080994217999302828) (lf 6272568601973985820684) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 900799099506311300) (lf 11543593004) (lf 1071965570348154950) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 8855473082258443518004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 1130507969470382092) (lf 1695823) (lf 1695823)) (node (lf 1040503) (lf 7010438369321756573716) (lf 1040503) (lf 1040503))) (node (node (lf 1220755) (lf 131955086458956) (lf 1220755) (lf 1220755)) (node (lf 3557064724) (lf 7379562422871689527354) (lf 3557064724) (lf 3557064724)) (node (lf 531476438982475798) (lf 1130511270018580522) (lf 531476438982475798) (lf 531476438982475798)) (node (lf 3277079) (lf 6272631663363885400096) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 7527082324569524437036) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272032) (lf 8043699260418551283784) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181475939) (lf 720650712538939400) (lf 7181475939) (lf 7181475939)) (node (lf 3244399) (lf 855785095410728998) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597573) (lf 1080973870792310856) (lf 122058139566174) (lf 1597573)) (node (lf 11879637129) (lf 7379562419573154644020) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852041) (lf 9371981937213971415130) (lf 48933703852041) (lf 48933703852041)) (node (lf 110621361574202983892762670) (lf 738667311682322444) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112711552966797) (lf 12482723894) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 918839882200645686) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1130491477466808342) (lf 16040845519) (lf 16040845519)) (node (lf 2056379) (lf 882806691967041556) (lf 2056379) (lf 2056379))) (node (node (lf 117108525670547) (lf 126458870415456) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581241) (lf 9371900854828492554298) (lf 1581241) (lf 1581241)) (node (lf 6107578442) (lf 138001998348358) (lf 6107578442) (lf 6107578442)) (node (lf 3260711) (lf 7231916398394055458848) (lf 3260711) (lf 3260711))) (node (node (lf 87046201075363972919820304) (lf 94565113970732) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 1008916274808094792) (lf 15235375299) (lf 15235375299)) (node (lf 57181383196708) (lf 792708308187611144) (lf 57181383196708) (lf 57181383196708)) (node (lf 13422878792) (lf 91266445082662) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 2483200005) (lf 1144037459110920199) (lf 909831585313407038) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 8855337974269622157364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 1080989262411546724) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856913457) (lf 7305703363693911605260) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187975) (lf 119859250413626) (lf 1187975) (lf 1187975)) (node (lf 11216124835161333678096) (lf 954875276826345526) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107603027) (lf 1130496975696117792) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 972858889278717972) (lf 3162371) (lf 3162371))) (node (node (lf 86871553228934) (lf 7822194192156302082076) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211743) (lf 8043681241621995257920) (lf 35738356211743) (lf 35738356211743)) (node (lf 6376087631) (lf 1130534361642156102) (lf 6376087631) (lf 6376087631)) (node (lf 3309887) (lf 8781541979780278698016) (lf 3309887) (lf 3309887))) (node (node (lf 2617548835) (lf 8855337969871575646252) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 8855392030659290234956) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 7969876220142187741192) (lf 131407143526567) (lf 131407143526567)) (node (lf 17046683659) (lf 882798992432857130) (lf 17046683659) (lf 17046683659)))) (node (node (node (lf 188423) (lf 125354795368476) (lf 999906875724660804) (lf 188423)) (node (lf 26391299309604) (lf 8265123228703135580212) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535388921869) (lf 1130507969201946632) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 7453367388276404027404) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 139650862661696) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 1080983764853276726) (lf 1466419) (lf 1466419)) (node (lf 48384216432660) (lf 1130525563267301412) (lf 48384216432660) (lf 48384216432660)) (node (lf 3244301) (lf 101165136740374) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 8043699236229295472668) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287689390) (lf 8486484164185122619456) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1843297) (lf 630578719991365640) (lf 1843297) (lf 1843297)) (node (lf 3178833) (lf 855774094523088932) (lf 3178833) (lf 3178833))) (node (node (lf 55528894341157) (lf 8486484153190006341676) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 9371981929517390020684) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1621357445551800420) (lf 5903624713299868942348) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 1144008871808172039) (lf 8781505959779352690736) (lf 1144008871808172039) (lf 1144008871808172039))))) (node (node (node (node (lf 155655) (lf 900825483422728203) (lf 1071964475802632260) (lf 155655)) (node (lf 10846928735012479320070) (lf 918833285130797108) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 1144030862041235540) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856929871) (lf 8781325796003048243212) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1155085) (lf 102266661453876) (lf 999917870841004112) (lf 1155085)) (node (lf 3288719399) (lf 9372026952319524274228) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1130534357749841932) (lf 7449747535) (lf 7449747535)) (node (lf 974903) (lf 720657311219318804) (lf 974903) (lf 974903))) (node (node (lf 12013723795) (lf 125358553464916) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918100) (lf 8412580091001303466042) (lf 101167217918100) (lf 101167217918100)) (node (lf 6510288969) (lf 1130525563669954602) (lf 6510288969) (lf 6510288969)) (node (lf 3211553) (lf 738678306798600224) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 8412526040109193527340) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 9371864833728054919240) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 8191093033839028895752) (lf 15369789635) (lf 15369789635)) (node (lf 3252619) (lf 101166210482214) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 1026932874287022156) (lf 882809985938522174) (lf 1335443)) (node (lf 12416491657) (lf 8265006135112823734324) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125765) (lf 8486529217773582450784) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203907735759) (lf 8191102043237306908684) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 918828892453732493) (lf 14227767350) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226791) (lf 1026926274868150326) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 1130500273559961622) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438225983) (lf 101165002719252) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136348821) (lf 126459138850916) (lf 117110136348821) (lf 117110136348821)) (node (lf 4161232938) (lf 9371927876426256826426) (lf 4161232938) (lf 4161232938)) (node (lf 14967070923) (lf 138004682702958) (lf 14967070923) (lf 14967070923)) (node (lf 3195179) (lf 891813892027105312) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454623) (lf 9371783753541599313964) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412161093) (lf 8855464086054305038408) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757741858980) (lf 101164197216264) (lf 129757741858980) (lf 129757741858980)) (node (lf 14227767307) (lf 7010555475006696325162) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 10000343173) (lf 1144039658134208523) (lf 8191327250706466537534) (lf 10000343173)) (node (lf 102815948431523) (lf 8265060178308352278580) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 1144040757645885542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129789796400) (lf 882806691430170636) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1302663) (lf 12483117114) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 1144026463994478646) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 1130512368859136032) (lf 14295916739) (lf 14295916739)) (node (lf 3285391) (lf 6125039690877872898070) (lf 3285391) (lf 3285391))) (node (node (lf 14698143901) (lf 9371720694350722990108) (lf 14698143901) (lf 14698143901)) (node (lf 69823216672815) (lf 9371846814931498893376) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862875) (lf 1130534361910591562) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227973) (lf 747687705076613156) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 8412634126500250615852) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 981896876067078220) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 7969885227341442498568) (lf 131407143297191) (lf 131407143297191)) (node (lf 864785690750451723) (lf 8191264189316566958122) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1237127) (lf 139648446742556) (lf 1071964470836527172) (lf 1237127)) (node (lf 97318390292645) (lf 8855419039062914973748) (lf 97318390292645) (lf 97318390292645)) (node (lf 43985633099788) (lf 137997836746760) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023651) (lf 891789697402585100) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 123158724870216) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 123152416636982) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 1130500274633703462) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 7969849206241004863510) (lf 3162383) (lf 3162383))) (node (node (lf 17594132365324) (lf 954848890023739420) (lf 17594132365324) (lf 17594132365324)) (node (lf 1144019321196232862) (lf 8486511185782886891584) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332287299617) (lf 7305577260705321746440) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293521) (lf 8191237164420267802660) (lf 3293521) (lf 3293521))) (node (node (lf 10773348923200854310916) (lf 8412724198492798189612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 8412697198885266473044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621357445551784008) (lf 6493920523659648335884) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 900818890580885556) (lf 891809488611885104) (lf 900818890580885556) (lf 900818890580885556))))) (node (node (node (node (lf 548875) (lf 1008911876090232843) (lf 1071965575314260038) (lf 548875)) (node (lf 11745419427) (lf 1026919677798301748) (lf 11745419427) (lf 11745419427)) (node (lf 57729259986953) (lf 1008926170412744794) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574767) (lf 7305631306099873546252) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000833945388945089052676) (lf 116560312827956) (lf 1071978764487606352) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 954865381221548086) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1130496974890811412) (lf 6375989319) (lf 6375989319)) (node (lf 16577667257) (lf 828753600833699860) (lf 16577667257) (lf 16577667257))) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 7527172404258653405242) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272277) (lf 1130507971886301232) (lf 15101272277) (lf 15101272277)) (node (lf 3326241) (lf 7305658338692754096160) (lf 3326241) (lf 3326241))) (node (node (lf 12819095703) (lf 837764092583657516) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8486457146985404858440) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 747672311913824264) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 10470088732) (lf 1071957877524906022) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1089541) (lf 1144026463994478603) (lf 891817185193279550) (lf 1089541)) (node (lf 96768164659336) (lf 8855301945472603127860) (lf 96768164659336) (lf 96768164659336)) (node (lf 118760746303684) (lf 8855473106447699329120) (lf 118760746303684) (lf 118760746303684)) (node (lf 1144046262788341966) (lf 7231889365801174908940) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 385041) (lf 15435874358) (lf 385041) (lf 385041)) (node (lf 35737416622125) (lf 918844280247222326) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843385361) (lf 1130512368188047382) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826371108926) (lf 8781505944386189901844) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 954862087519248530) (lf 15435907174) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819325099) (lf 8486529196882861523002) (lf 12819325099) (lf 12819325099)) (node (lf 6510338139) (lf 1130525565012131902) (lf 6510338139) (lf 6510338139)) (node (lf 3211569) (lf 855771895499833376) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454609) (lf 864785693569187884) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926090784102505085681668) (lf 9371981927318366765128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 7231979435594699227144) (lf 1892455) (lf 1892455)) (node (lf 15033171979) (lf 7231979454286396899370) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 11074117765) (lf 10469425180) (lf 8781650082664010203198) (lf 11074117765)) (node (lf 102266259734699) (lf 9371864822732938641460) (lf 102266259734699) (lf 102266259734699)) (node (lf 120410416439491) (lf 1130484879457419272) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175186156) (lf 101164465848332) (lf 16175186156) (lf 16175186156))) (node (node (lf 1695903) (lf 112163071557696) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 1035944469373550646) (lf 11879686289) (lf 11879686289)) (node (lf 981901281160872082) (lf 137999447556128) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178761) (lf 7231862349700968775702) (lf 3178761) (lf 3178761))) (node (node (lf 14698373279) (lf 8412526031313100505116) (lf 14698373279) (lf 14698373279)) (node (lf 106115691405487) (lf 8043735284817523802176) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202699612367) (lf 138003608305758) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211591) (lf 765702101975515172) (lf 3211591) (lf 3211591))) (node (node (lf 12013854883) (lf 8043735273822407524396) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1008918473831350348) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071983720075411622) (lf 972852292208951304) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 954857684640038923) (lf 101166881570864) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1188959098322862084) (lf 105564659515436) (lf 999907975236288582) (lf 1188959098322862084)) (node (lf 130303739125901) (lf 1008905279691817012) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1130484879725854732) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 909804095912099852) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 131954818023496) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 125351439925302) (lf 12148170899) (lf 12148170899)) (node (lf 117112082825364) (lf 1130514568285077542) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293455) (lf 882787995705966614) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 8486529180390187106332) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362584096) (lf 8855464081656258527296) (lf 4362584096) (lf 4362584096)) (node (lf 53332220182560) (lf 666607518621007880) (lf 53332220182560) (lf 53332220182560)) (node (lf 3162463) (lf 891802893152731172) (lf 3162463) (lf 3162463))) (node (node (lf 125905692565667) (lf 9371954890327439704108) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 9371927890719907987540) (lf 127007486173379) (lf 127007486173379)) (node (lf 60480320782378) (lf 7305577262904345001996) (lf 60480320782378) (lf 60480320782378)) (node (lf 105557411676171) (lf 8781623053369664536624) (lf 105557411676171) (lf 105557411676171))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918844284206678088) (lf 122058139484240) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 7379535397975390371892) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745221) (lf 1026940568922259546) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438291535) (lf 6272631652368769122316) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 1035930175722176566) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1130512368053829652) (lf 14966972619) (lf 14966972619)) (node (lf 16510550200) (lf 7010555462912068419604) (lf 16510550200) (lf 16510550200))) (node (node (lf 46732801122309) (lf 14630600794) (lf 46732801122309) (lf 46732801122309)) (node (lf 531458844581576726) (lf 8412634134196832010298) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1794139) (lf 1130525564072607792) (lf 1794139) (lf 1794139)) (node (lf 3326245) (lf 7231889376796291186720) (lf 3326245) (lf 3326245))) (node (node (lf 53330676293661) (lf 954857684640120876) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 8412697192288196706376) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7231916385199915925512) (lf 57731139018789) (lf 57731139018789)) (node (lf 12080021515) (lf 882796793409601574) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 4630585349) (lf 1080983766396960858) (lf 8781541996272953114686) (lf 4630585349)) (node (lf 1400875) (lf 8043681235024925491252) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9372026976508780085344) (lf 1663051) (lf 1663051)) (node (lf 9372026984762097385646) (lf 8191120057635816423436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 647179) (lf 105565599039546) (lf 647179) (lf 647179)) (node (lf 62126769446929) (lf 1026930672914726966) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298454544) (lf 137998776467478) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1148555360443678910) (lf 891794095449096212) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3691175955) (lf 17046683754) (lf 3691175955) (lf 3691175955)) (node (lf 35738356244535) (lf 8855473085556978401338) (lf 35738356244535) (lf 35738356244535)) (node (lf 8523620447) (lf 1130514570432561222) (lf 8523620447) (lf 8523620447)) (node (lf 3326257) (lf 882793494874718240) (lf 3326257) (lf 3326257))) (node (node (lf 8265006124671624773776) (lf 7822320301741961707564) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111478853827) (lf 8043735291414593568844) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808365607) (lf 855758702970912776) (lf 61029808365607) (lf 61029808365607)) (node (lf 868363) (lf 855777394668585002) (lf 868363) (lf 868363)))) (node (node (node (lf 13221798021) (lf 112160655638556) (lf 8191246189211708604484) (lf 13221798021)) (node (lf 26941055131685) (lf 8486457135990288580660) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860459299010) (lf 1130494775062216712) (lf 119860459299010) (lf 119860459299010)) (node (lf 16175169712) (lf 855760900383555596) (lf 16175169712) (lf 16175169712))) (node (node (lf 1140957193) (lf 125357211287616) (lf 1140957193) (lf 1140957193)) (node (lf 16174817457) (lf 1008926169741606966) (lf 16174817457) (lf 16174817457)) (node (lf 48384216547396) (lf 138001058660388) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293449) (lf 747680006884605974) (lf 3293449) (lf 3293449))) (node (node (lf 119859250970780) (lf 85769020948508) (lf 119859250970780) (lf 119859250970780)) (node (lf 140200686117023) (lf 954868681233039424) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621479582) (lf 6051162634893771505672) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162443) (lf 7305703376888051138596) (lf 3162443) (lf 3162443))) (node (node (lf 8338730055520019054755) (lf 954857686116761644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 1026932872340865100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243941) (lf 972852293282758664) (lf 62129454243941) (lf 62129454243941)) (node (lf 1008900880973791243) (lf 7305766433879904206896) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 1188989885118226438) (lf 119858310889516) (lf 972886378143219782) (lf 1188989885118226438)) (node (lf 130303739076749) (lf 1026919678201331764) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713499443340) (lf 1130494775330652172) (lf 112713499443340) (lf 112713499443340)) (node (lf 1728691) (lf 999876089399083020) (lf 1728691) (lf 1728691))) (node (node (lf 792721505079361672) (lf 123158993305676) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1482805) (lf 1144040757645852726) (lf 1482805) (lf 1482805)) (node (lf 5973270551) (lf 1130534359494672422) (lf 5973270551) (lf 5973270551)) (node (lf 3227925) (lf 999881586957221910) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 9371981903129110954012) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 9371981922920320254016) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709958062240) (lf 675614716265152520) (lf 123709958062240) (lf 123709958062240)) (node (lf 3228009) (lf 999889284209819684) (lf 3228009) (lf 3228009))) (node (node (lf 15369347237) (lf 9371972904725949218860) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177416278150) (lf 9371954912317672259668) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175177901) (lf 8191020978444014092300) (lf 16175177901) (lf 16175177901)) (node (lf 139646432886795) (lf 104465953325118) (lf 139646432886795) (lf 139646432886795)))))) (node (node (node (node (node (lf 155653) (lf 1080966172666970123) (lf 909834889216999492) (lf 155653)) (node (lf 8412526040113556504708) (lf 1144008871808679980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 8855473099850629562452) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 6493929530858903093260) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 131952938975276) (lf 111057654382666) (lf 106507)) (node (lf 1062946280693858444) (lf 9371981916323250487348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465227) (lf 1130514566540247052) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 675621313334919188) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 139651667968076) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 7822284280641524072506) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1130512369530224682) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 7231862355198526914592) (lf 3293463) (lf 3293463))) (node (node (lf 1319071) (lf 7822230229749414133804) (lf 1319071) (lf 1319071)) (node (lf 106115624206496) (lf 8265060189303468556360) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778806339) (lf 720650714149552136) (lf 6778806339) (lf 6778806339)) (node (lf 3285391) (lf 882806693175001126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 1144024265575612488) (lf 1071978769453793374) (lf 1204359)) (node (lf 12416508041) (lf 7527136372163099492404) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 1080983764853407834) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735783) (lf 828753600296828940) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 774704907479523460) (lf 12885426230) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745452199) (lf 954868679756480566) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998051014) (lf 1130493676490096662) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056429) (lf 891813891221798932) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283283) (lf 15033253984) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 8265123232001670463546) (lf 1531963) (lf 1531963)) (node (lf 51683154083914) (lf 138002266783818) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309863) (lf 7305703374689027883040) (lf 3309863) (lf 3309863))) (node (node (lf 10625756967207516225552) (lf 1144008871808253996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 9371954905720602493000) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497681093) (lf 855785093397463048) (lf 130307497681093) (lf 130307497681093)) (node (lf 13690830855) (lf 8191327237512327004198) (lf 13690830855) (lf 13690830855)))) (node (node (node (lf 4630683653) (lf 1144037459110920203) (lf 999903577189777470) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 9371846808334429126708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1144039658134257764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856716849) (lf 7453277316283856453644) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302673) (lf 123157785346106) (lf 1302673) (lf 1302673)) (node (lf 11216124835161333661712) (lf 981896874993221686) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704933443) (lf 1130500274231050272) (lf 5704933443) (lf 5704933443)) (node (lf 3187075) (lf 999880487445594132) (lf 3187075) (lf 3187075))) (node (node (lf 10134634630) (lf 8412490002516081475612) (lf 10134634630) (lf 10134634630)) (node (lf 69823350956087) (lf 8412616123096857378880) (lf 69823350956087) (lf 69823350956087)) (node (lf 8523604059) (lf 138002265931850) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 909815092638990368) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 9371846803936382615596) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 9371900864724097204300) (lf 117111747322053) (lf 117111747322053)) (node (lf 127008828350631) (lf 8191237149027105013768) (lf 127008828350631) (lf 127008828350631)) (node (lf 810742499986800684) (lf 891806190077001770) (lf 810742499986800684) (lf 810742499986800684)))) (node (node (node (lf 319495) (lf 126454307012636) (lf 107759119499332) (lf 319495)) (node (lf 26391299309580) (lf 8412697181293080428596) (lf 26391299309580) (lf 26391299309580)) (node (lf 42336231399437) (lf 1130511267736879112) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 882782498147827724) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 112163608428616) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 1144034160575987766) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 137999715991588) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260685) (lf 999900282413105174) (lf 3260685) (lf 3260685))) (node (node (lf 2147721236) (lf 918820093004709916) (lf 2147721236) (lf 2147721236)) (node (lf 1144019871287689374) (lf 981890278997311552) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 53332690018385) (lf 5534689829625983565832) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211601) (lf 855774096133701668) (lf 3211601) (lf 3211601))) (node (node (lf 55528357404677) (lf 981879283881033772) (lf 55528357404677) (lf 55528357404677)) (node (lf 1630279) (lf 1080976068272013388) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 6051198665889813790732) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1144008871808172043) (lf 7305793455477668479024) (lf 1144008871808172043) (lf 1144008871808172043))))) (node (node (node (node (lf 286727) (lf 918839882200645643) (lf 108863999836230) (lf 286727)) (node (lf 10847144907794593103878) (lf 954862082686631988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 9372026969911710318676) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929839) (lf 6125039685380314759180) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 42333143932933) (lf 105565196386356) (lf 118754235842640) (lf 42333143932933)) (node (lf 4228259887) (lf 864793387331960886) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1130485979774369812) (lf 5302214727) (lf 5302214727)) (node (lf 2089207) (lf 6272631656766815633428) (lf 2089207) (lf 2089207))) (node (node (lf 14161207443) (lf 126458065109076) (lf 14161207443) (lf 14161207443)) (node (lf 99517749035156) (lf 8486367067296275890234) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287332425) (lf 138000118644778) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244321) (lf 6272640670563140157472) (lf 3244321) (lf 3244321))) (node (node (lf 1302679) (lf 8486313016404165951532) (lf 1302679) (lf 1302679)) (node (lf 4765294659) (lf 8043735289215570313288) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 738665112659066888) (lf 15369789603) (lf 15369789603)) (node (lf 3187075) (lf 972878685722574886) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 1026932871938015243) (lf 8191237178713918963774) (lf 1597587)) (node (lf 12416589961) (lf 8412580087702768582708) (lf 12416589961) (lf 12416589961)) (node (lf 110514274869385) (lf 1026943867457142880) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735727) (lf 747674510937079820) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918828892453707908) (lf 14630469686) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452263) (lf 1035933474257109046) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 138001058545686) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826908110942) (lf 855765298430066708) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 117110136283269) (lf 15301689444) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959832618) (lf 8412724206189379584058) (lf 3959832618) (lf 3959832618)) (node (lf 14698569931) (lf 1130512370872401982) (lf 14698569931) (lf 14698569931)) (node (lf 3244331) (lf 101165807829024) (lf 3244331) (lf 3244331))) (node (node (lf 106113677893777) (lf 7379562415175108132908) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505183301) (lf 9371972920119112007752) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909249589412) (lf 999900281473581064) (lf 125909249589412) (lf 125909249589412)) (node (lf 14630838362) (lf 7305703380186586021930) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 11074084997) (lf 131948912394251) (lf 972881980096708670) (lf 11074084997)) (node (lf 102816082649251) (lf 8412634130898297126964) (lf 102816082649251) (lf 102816082649251)) (node (lf 113813212455107) (lf 9372026979807314968678) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129789599792) (lf 891813890684928012) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1433735) (lf 131953878499386) (lf 1433735) (lf 1433735)) (node (lf 16174686383) (lf 981901273039798326) (lf 16174686383) (lf 16174686383)) (node (lf 14295916691) (lf 1130514567882424352) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 720658409120333846) (lf 3293443) (lf 3293443))) (node (node (lf 12550643859) (lf 7527082315773431414812) (lf 12550643859) (lf 12550643859)) (node (lf 96114251527134608856825886) (lf 7822338327135587500096) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025195679) (lf 138003608223824) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260741) (lf 7010528450110397169700) (lf 3260741) (lf 3260741))) (node (node (lf 12013838499) (lf 8486421102795223040044) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 8855419052257054507084) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805189808295) (lf 8191246156226359771144) (lf 135805189808295) (lf 135805189808295)) (node (lf 900814492534374444) (lf 909820590197129258) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 1368199) (lf 98967589650476) (lf 909835981749305414) (lf 1368199)) (node (lf 97318390292621) (lf 9371927873127721943092) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336164282380) (lf 1130525561388253192) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023635) (lf 8191246158425383026700) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 125357748158536) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 1080987063388209206) (lf 3959840787) (lf 3959840787)) (node (lf 118761551708356) (lf 138001058676774) (lf 118761551708356) (lf 118761551708356)) (node (lf 3211535) (lf 8191210135125922136086) (lf 3211535) (lf 3211535))) (node (node (lf 10805813397) (lf 8486484144393913319452) (lf 10805813397) (lf 10805813397)) (node (lf 1581121) (lf 8855446067257749012544) (lf 1581121) (lf 1581121)) (node (lf 53332622901328) (lf 7453151213295266594824) (lf 53332622901328) (lf 53332622901328)) (node (lf 3342673) (lf 882795693897973796) (lf 3342673) (lf 3342673))) (node (node (lf 11611185315) (lf 8486511174787770613804) (lf 11611185315) (lf 11611185315)) (node (lf 113812943986883) (lf 8486484175180238897236) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076604459) (lf 828743704692031500) (lf 61030076604459) (lf 61030076604459)) (node (lf 954862086109429812) (lf 8191246178216592326704) (lf 954862086109429812) (lf 954862086109429812))))) (node (node (node (node (lf 286739) (lf 1026926274868150283) (lf 111063023091786) (lf 286739)) (node (lf 15503515811) (lf 1035926877187260468) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852101) (lf 8855446081551400173658) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324327) (lf 7453205258689818394636) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017446539126980612) (lf 119858847760436) (lf 130849266532432) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 981886979388424246) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1130500273425743892) (lf 7449731143) (lf 7449731143)) (node (lf 2015448) (lf 747678907372978196) (lf 2015448) (lf 2015448))) (node (node (lf 29139004465171) (lf 123159932829786) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307581975) (lf 8855337977568157040698) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 1130512369932877872) (lf 14564368585) (lf 14564368585)) (node (lf 3195173) (lf 747685504442744864) (lf 3195173) (lf 3195173))) (node (node (lf 14966579351) (lf 864785690750533676) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 954873079279550536) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 6494019600652427411464) (lf 1876069) (lf 1876069)) (node (lf 11543830572) (lf 855775195645329446) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 872488965) (lf 1008922871206674443) (lf 7969885257028256448574) (lf 872488965)) (node (lf 101166211170440) (lf 9371810779537410097204) (lf 101166211170440) (lf 101166211170440)) (node (lf 110514207752328) (lf 9371981940512506298464) (lf 110514207752328) (lf 110514207752328)) (node (lf 1144046262788341934) (lf 7305676342096147333132) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 647185) (lf 868406) (lf 647185) (lf 647185)) (node (lf 62125695688749) (lf 954873077803057206) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 1130514567211335702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140204310388959) (lf 7453367392674450538516) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 954862087049461892) (lf 131956831289446) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824107) (lf 8855464078357723643962) (lf 12550824107) (lf 12550824107)) (node (lf 69825498701915) (lf 138001460822078) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 7305793446681575456800) (lf 3244337) (lf 3244337))) (node (node (lf 864779649745649808) (lf 8855301941074556616748) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926681079912863791333380) (lf 1080973869248757832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 7305766411889671651336) (lf 61029942616135) (lf 61029942616135)) (node (lf 15301927012) (lf 7453340383171314171946) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 1071961172301643838) (lf 13221601413)) (node (lf 102266125508770) (lf 8043735278220454035508) (lf 102266125508770) (lf 102266125508770)) (node (lf 981897982156300482) (lf 1130485978969063432) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507124990128) (lf 7231979437793722482700) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695919) (lf 116561118134336) (lf 1695919) (lf 1695919)) (node (lf 16174686381) (lf 116555346772022) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 1130534359092019232) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 738672807629848598) (lf 3211529) (lf 3211529))) (node (node (lf 14698373267) (lf 810733701947621404) (lf 14698373267) (lf 14698373267)) (node (lf 106115691405471) (lf 8265096213702441074752) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202699612319) (lf 1130534363252768862) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227975) (lf 8191120070829955956772) (lf 3227975) (lf 3227975))) (node (node (lf 15235080355) (lf 8265096202707324796972) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 8855446073854818779212) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108012517094375590) (lf 999873890375827464) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 981879282806915079) (lf 101166881767472) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 9740205138888510980100) (lf 109962706092076) (lf 108858631127110) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 8855446060660679245876) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 1130485979237498892) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056371) (lf 8191264172823892541452) (lf 2056371) (lf 2056371))) (node (node (lf 10805715081) (lf 139651399532616) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 1080989262411497526) (lf 12550824099) (lf 12550824099)) (node (lf 118761551593620) (lf 137999850012710) (lf 118761551593620) (lf 118761551593620)) (node (lf 3326223) (lf 882787997316579350) (lf 3326223) (lf 3326223))) (node (node (lf 87971467526284) (lf 1026906484061798428) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738289045536) (lf 9371972915721065496640) (lf 35738289045536) (lf 35738289045536)) (node (lf 123710025179297) (lf 8781316786604770230280) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244383) (lf 8191264186018032074788) (lf 3244383) (lf 3244383))) (node (node (lf 125906229436579) (lf 8486529189186280128556) (lf 125906229436579) (lf 125906229436579)) (node (lf 927851487757353094) (lf 8486511196778003169364) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 58830449360938) (lf 7453151215494289850380) (lf 58830449360938) (lf 58830449360938)) (node (lf 109960223064118) (lf 999895881279586352) (lf 109960223064118) (lf 109960223064118))))) (node (node (node (node (lf 1106053) (lf 1026930675263766600) (lf 12348883024) (lf 1106053)) (node (lf 12416508069) (lf 8043618184630142189620) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 9371972930014716657754) (lf 48933166948361) (lf 48933166948361)) (node (lf 110620845065368920025317422) (lf 7010501415318493364236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112710479126669) (lf 12080463924) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 102261695397942) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1130514567077117972) (lf 16040714443) (lf 16040714443)) (node (lf 1769656) (lf 7453277320681902964756) (lf 1769656) (lf 1769656))) (node (node (lf 10182836931262867980292) (lf 131956025983066) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526453) (lf 8855355991966666555450) (lf 12953526453) (lf 12953526453)) (node (lf 51683154083914) (lf 138000521297968) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162407) (lf 7305676353091263610912) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293649) (lf 981879282806997036) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161600707) (lf 8486484168583169130568) (lf 14161600707) (lf 14161600707)) (node (lf 57181383442500) (lf 7305703361494888349704) (lf 57181383442500) (lf 57181383442500)) (node (lf 1105974) (lf 891803991053746214) (lf 1105974) (lf 1105974)))) (node (node (node (lf 1409392645) (lf 1080983764853276683) (lf 909831583702794302) (lf 1409392645)) (node (lf 32438747504683) (lf 8412616116499787612212) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979623499) (lf 1035953265735155812) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144045712428351662) (lf 765688909446594572) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 385055) (lf 109963645616186) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 109958276907062) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461164236816) (lf 1130534358420930582) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1148555360443547838) (lf 891794097059708948) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3691241495) (lf 139654083887216) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244511) (lf 9371981919621785370682) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510338079) (lf 138001997496390) (lf 6510338079) (lf 6510338079)) (node (lf 3162431) (lf 7453376406470775062560) (lf 3162431) (lf 3162431))) (node (node (lf 1008911880453079184) (lf 8043681230626878980140) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907571876035) (lf 8265096220299510841420) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 8781505937789120135176) (lf 61029808136231) (lf 61029808136231)) (node (lf 16107044875) (lf 8781505956480817807402) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 7231862348606289805445) (lf 116558702215196) (lf 891820485338775620) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 954862084163272756) (lf 26941055131661) (lf 26941055131661)) (node (lf 119860593516738) (lf 1130496974085505032) (lf 119860593516738) (lf 119860593516738)) (node (lf 974947) (lf 8191210129628363997196) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 126456722931776) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 1026940568519524406) (lf 16174686353) (lf 16174686353)) (node (lf 48384216547348) (lf 1130507971080994852) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326217) (lf 747680008495218710) (lf 3326217) (lf 3326217))) (node (node (lf 119859250954386) (lf 864776897476165660) (lf 119859250954386) (lf 119859250954386)) (node (lf 140200551866543) (lf 8855392024062220468288) (lf 140200551866543) (lf 140200551866543)) (node (lf 9371954918371161129118) (lf 6272523563778688778248) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195211) (lf 8191147092427720228900) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 8855392013067104190508) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9371972922318135263308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 8781623031379431981064) (lf 57731273498697) (lf 57731273498697)) (node (lf 1026915279751708683) (lf 7453340386469849055280) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 9731907717) (lf 123156845821996) (lf 8781623065464292442182) (lf 9731907717)) (node (lf 792728653582860428) (lf 8855464075059188760628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129756131049612) (lf 1130496974353940492) (lf 129756131049612) (lf 129756131049612)) (node (lf 1126035161941164210) (lf 76972793921548) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1204243) (lf 125358016593996) (lf 1204243) (lf 1204243)) (node (lf 3557179428) (lf 131948912394294) (lf 3557179428) (lf 3557179428)) (node (lf 6376022039) (lf 1130500274902138922) (lf 6376022039) (lf 6376022039)) (node (lf 3277077) (lf 82470352060438) (lf 3277077) (lf 3277077))) (node (node (lf 6375612447) (lf 1080949679992946716) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1080969471202246720) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101264032) (lf 675614717875765256) (lf 15101264032) (lf 15101264032)) (node (lf 3309929) (lf 828755801064947750) (lf 3309929) (lf 3309929))) (node (node (lf 12148056197) (lf 1035922479409578028) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177349128326) (lf 8486529211176512684116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 666609717644263436) (lf 15906676941) (lf 15906676941)) (node (lf 864793387331960843) (lf 999903583229689918) (lf 864793387331960843) (lf 864793387331960843)))))) (node (node (node (node (node (lf 286725) (lf 1144016568389681163) (lf 107764488208452) (lf 286725)) (node (lf 1368103) (lf 9372026947921477763116) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9371981933915436531796) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 7453160222693544607756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 352267) (lf 139649520484396) (lf 8781623067663315697738) (lf 352267)) (node (lf 1433647) (lf 1080962874132480052) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 137998105182220) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 675621314945531924) (lf 974951) (lf 974951))) (node (node (lf 14161191059) (lf 119860995244116) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 8043645209526441345082) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 1130514568553513002) (lf 6510288981) (lf 6510288981)) (node (lf 3326231) (lf 7305649331493499338784) (lf 3326231) (lf 3326231))) (node (node (lf 10805829783) (lf 8043591158634331406380) (lf 10805829783) (lf 10805829783)) (node (lf 869299194036617376) (lf 918844282260521032) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181492323) (lf 6272631650169745866760) (lf 7181492323) (lf 7181492323)) (node (lf 3309935) (lf 891813892429758502) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335431) (lf 954875280248963148) (lf 130854232637544) (lf 1335431)) (node (lf 12416589989) (lf 7822284277342989189172) (lf 12416589989) (lf 12416589989)) (node (lf 57730333745161) (lf 1144034160576118874) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058063) (lf 7010510422517748121612) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 918820095555379332) (lf 13422362678) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226795) (lf 981890277923356726) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434569) (lf 1130494776001740822) (lf 62127843434569) (lf 62127843434569)) (node (lf 2048236) (lf 101165002522644) (lf 2048236) (lf 2048236))) (node (node (lf 99516339626117) (lf 131956428636256) (lf 99516339626117) (lf 99516339626117)) (node (lf 34088820293674) (lf 8486484160886587736122) (lf 34088820293674) (lf 34088820293674)) (node (lf 122610245066955) (lf 138003608961118) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 792721500716531744) (lf 3326247) (lf 3326247))) (node (node (lf 106113677910173) (lf 7084387488397454164012) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 8486529204579442917448) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 882806691161735176) (lf 130307497435301) (lf 130307497435301)) (node (lf 13691314252) (lf 999890383721447462) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 4630814725) (lf 125351439925259) (lf 104460584615998) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 7822338320538517733428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 9372026978707803340900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454063665) (lf 792710505600253964) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433745) (lf 125356808634426) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 1008918473160097846) (lf 11879702701) (lf 11879702701)) (node (lf 745555) (lf 138001058627616) (lf 745555) (lf 745555)) (node (lf 3195139) (lf 81370840432660) (lf 3195139) (lf 3195139))) (node (node (lf 10604437638) (lf 8486276978811053899804) (lf 10604437638) (lf 10604437638)) (node (lf 69823350956063) (lf 900825485704495168) (lf 69823350956063) (lf 69823350956063)) (node (lf 8523604047) (lf 1130525565817438282) (lf 8523604047) (lf 8523604047)) (node (lf 3178821) (lf 87967910199328) (lf 3178821) (lf 3178821))) (node (node (lf 2886000675) (lf 7822338316140471222316) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 8265123241897275113548) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941383) (lf 882780300735184904) (lf 135805726941383) (lf 135805726941383)) (node (lf 94567060127788) (lf 891806191687614506) (lf 94567060127788) (lf 94567060127788)))) (node (node (node (lf 581639) (lf 10469851164) (lf 972885278631592004) (lf 581639)) (node (lf 24741830492172) (lf 8486484157588052852788) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535388872717) (lf 1130512367248523272) (lf 44535388872717) (lf 44535388872717)) (node (lf 64877763379250) (lf 882782499758440460) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 5435957257) (lf 116561655005256) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 1026943867054456886) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 1130534359360454692) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293453) (lf 101165136936982) (lf 3293453) (lf 3293453))) (node (node (lf 2147721228) (lf 8043735265026314502172) (lf 2147721228) (lf 2147721228)) (node (lf 9371810785588751483038) (lf 8855419045659984740416) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690018337) (lf 7010429355525432049672) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244369) (lf 7305793448880598712356) (lf 3244369) (lf 3244369))) (node (node (lf 55528894275589) (lf 8855419034664868462636) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630151028807) (lf 1144026463994724428) (lf 56630151028807) (lf 56630151028807)) (node (lf 1621353597059760200) (lf 6124985642184786214924) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 98959670804491) (lf 882802289357127728) (lf 98959670804491) (lf 98959670804491))))) (node (node (node (node (lf 155659) (lf 981890277923356679) (lf 999907981276201030) (lf 155659)) (node (lf 10847144912193109417990) (lf 981883680853508148) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745223) (lf 8412724223781565628506) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574823) (lf 6272613637970259607564) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42334217805837) (lf 109963242962996) (lf 1071975465952673872) (lf 42334217805837)) (node (lf 7449485359) (lf 900822184887795766) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1130491477332590612) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 6493992585651732906004) (lf 2023655) (lf 2023655))) (node (node (lf 1466515) (lf 14227947604) (lf 1466515) (lf 1466515)) (node (lf 101167217803412) (lf 864793390150582330) (lf 101167217803412) (lf 101167217803412)) (node (lf 1549291054346960968) (lf 1130534359763107882) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3277089) (lf 828753601639006240) (lf 3277089) (lf 3277089))) (node (node (lf 1564831) (lf 810742498040643628) (lf 1564831) (lf 1564831)) (node (lf 5033730115) (lf 8265096218100487585864) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 828753600028393480) (lf 15504007363) (lf 15504007363)) (node (lf 3219847) (lf 999900283486847014) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 112157300195339) (lf 882809987549134910) (lf 1597603)) (node (lf 828759099600830600) (lf 8486367063997741006900) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119310502125705) (lf 9371972933313251541088) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203773452495) (lf 828755799320117260) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 139275) (lf 15033172022) (lf 139275) (lf 139275)) (node (lf 16040583343) (lf 105560230330422) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 1130507970141470742) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826908110910) (lf 8191210134026410508308) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 810733704834072708) (lf 131956697071716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015911276715) (lf 8855446063959214129210) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967331868874) (lf 1130514569895690302) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309867) (lf 999900283084193824) (lf 3309867) (lf 3309867))) (node (node (lf 123705863938193) (lf 7822284272944942678060) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 1035937872572366920) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062975421309026468) (lf 101164197412872) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 14630469643) (lf 792726999885283370) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 13221568645) (lf 94568469331996) (lf 8781623061066245931070) (lf 13221568645)) (node (lf 837765199746654370) (lf 8486421107193269551156) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 120410416455883) (lf 1144046255204073578) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129386946608) (lf 909828289194442764) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1695879) (lf 139650460008506) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 1008922871206674486) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 137999447359520) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 6272631657866327261206) (lf 3318163) (lf 3318163))) (node (node (lf 14698127507) (lf 7822230220953321111580) (lf 14698127507) (lf 14698127507)) (node (lf 96114251527134608588390430) (lf 8043699256020504772672) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862863) (lf 16845176912) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342661) (lf 7305676355290286866468) (lf 3342661) (lf 3342661))) (node (node (lf 15235063971) (lf 918828889097732140) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 9371927886321861476428) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846534) (lf 891787499989942280) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 900814488306286603) (lf 93465468338218) (lf 900814488306286603) (lf 900814488306286603)))) (node (node (node (lf 1630343) (lf 11543167020) (lf 909835983359918150) (lf 1630343)) (node (lf 95119232770189) (lf 8412724202890844700724) (lf 95119232770189) (lf 95119232770189)) (node (lf 43985633050636) (lf 137997836943368) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023603) (lf 891789699013197836) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 126457259802696) (lf 9731940489) (lf 9731940489)) (node (lf 12550840499) (lf 1144037459110920246) (lf 12550840499) (lf 12550840499)) (node (lf 118761551708308) (lf 1130507971215212582) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244303) (lf 855766399552307222) (lf 3244303) (lf 3244303))) (node (node (lf 10805813389) (lf 8486511165991677591580) (lf 10805813389) (lf 10805813389)) (node (lf 35738356162593) (lf 9371954901322555981888) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332622901280) (lf 666607517010395144) (lf 53332622901280) (lf 53332622901280)) (node (lf 3227993) (lf 891802891542118436) (lf 3227993) (lf 3227993))) (node (node (lf 12148056227) (lf 1008900881645305900) (lf 12148056227) (lf 12148056227)) (node (lf 127007083520195) (lf 981901274113589332) (lf 127007083520195) (lf 127007083520195)) (node (lf 60480320979018) (lf 7010429357724455305228) (lf 60480320979018) (lf 60480320979018)) (node (lf 981883683873701940) (lf 891809490222497840) (lf 981883683873701940) (lf 981883683873701940))))) (node (node (node (node (lf 548883) (lf 105560230330375) (lf 1071967774337515594) (lf 548883)) (node (lf 15503581351) (lf 1080962874132054068) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 9371954915616207143002) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 720652911562194956) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017453136398098442) (lf 123157382692916) (lf 1071978764487688286) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 1008908577555300406) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 138001058529300) (lf 7449862223) (lf 7449862223)) (node (lf 2015416) (lf 6494019607249497178132) (lf 2015416) (lf 2015416))) (node (node (lf 46732801122323) (lf 125358956118106) (lf 46732801122323) (lf 46732801122323)) (node (lf 65425170161687) (lf 9371846811632964010042) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101272265) (lf 1130514568956166192) (lf 15101272265) (lf 15101272265)) (node (lf 3227941) (lf 8191102054232423186464) (lf 3227941) (lf 3227941))) (node (node (lf 14966841503) (lf 900814488306368556) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 8855392028460266979400) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264581) (lf 7453250292487068925960) (lf 57731139264581) (lf 57731139264581)) (node (lf 11543085067) (lf 7305793449980110340134) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1409359877) (lf 1026937269984591883) (lf 8191246185913173721150) (lf 1409359877)) (node (lf 101166882275464) (lf 7527172400960118521908) (lf 101166882275464) (lf 101166882275464)) (node (lf 118760746303624) (lf 1080987063388291168) (lf 118760746303624) (lf 118760746303624)) (node (lf 1080995317645164718) (lf 7453250294686092181516) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253963) (lf 16107044918) (lf 253963) (lf 253963)) (node (lf 62126769446957) (lf 981894675969933366) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901283135817486237712) (lf 137998776270870) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773386943) (lf 882786896194338836) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7822230220957683957892) (lf 139653412798566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004372998078634) (lf 9371972912422530613306) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690034719) (lf 1130534361105285182) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260721) (lf 7453367399271520305184) (lf 3260721) (lf 3260721))) (node (node (lf 1008894837821505680) (lf 9371810775139363586092) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681115941660810297348) (lf 1144024264971468872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616103) (lf 855758701360300040) (lf 61029942616103) (lf 61029942616103)) (node (lf 15436144742) (lf 7969849217236121141290) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 7453376426261984362564) (lf 11074183301)) (node (lf 102266259726498) (lf 8265096207105371308084) (lf 102266259726498) (lf 102266259726498)) (node (lf 113263389532354) (lf 1130491476527284232) (lf 113263389532354) (lf 113263389532354)) (node (lf 132507124990128) (lf 7305766414088694906892) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 927837191354318982) (lf 119859653066816) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132504104607917) (lf 1080980466318344246) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734814781461) (lf 1130496975964553252) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 6494001593950499291158) (lf 3227913) (lf 3227913))) (node (node (lf 102265185861778) (lf 954848888547098652) (lf 102265185861778) (lf 102265185861778)) (node (lf 140200686117051) (lf 8412670166292385923136) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621479630) (lf 138004682096744) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293511) (lf 765702103586127908) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 8412670155297269645356) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 9371954907919625748556) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720617126) (lf 74773770665992) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 981879285827190828) (lf 1071957878195994672) (lf 981879285827190828) (lf 981879285827190828)))) (node (node (node (lf 9740205138888510980100) (lf 112161729380396) (lf 1071965570347958342) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 9371954894725486215220) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 1130491476795719692) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 909804097522712588) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 116561923440716) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 1144039658134208566) (lf 12550824083) (lf 12550824083)) (node (lf 6376071239) (lf 1130525563401519142) (lf 6376071239) (lf 6376071239)) (node (lf 3178773) (lf 891795194960723990) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 9371972895929856196636) (lf 1302559) (lf 1302559)) (node (lf 4362469408) (lf 1035933474525855808) (lf 4362469408) (lf 4362469408)) (node (lf 15101313240) (lf 7231799291609604079624) (lf 15101313240) (lf 15101313240)) (node (lf 3318163) (lf 999889283538616356) (lf 3318163) (lf 3318163))) (node (node (lf 12148121765) (lf 1026915280154820652) (lf 12148121765) (lf 12148121765)) (node (lf 8486430125394151096454) (lf 1008922871877861460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177957) (lf 666609716033650700) (lf 16175177957) (lf 16175177957)) (node (lf 119855827861558) (lf 882809992917844030) (lf 119855827861558) (lf 119855827861558))))) (node (node (node (node (lf 1204357) (lf 1026930672914726923) (lf 130854232637520) (lf 1204357)) (node (lf 11208532105) (lf 8486340042399976734772) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 1035947768177016922) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332567638062) (lf 7305649320498383061004) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 95118293049477) (lf 131953475846196) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 1144016568389681206) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 137998642053140) (lf 14966972615) (lf 14966972615)) (node (lf 2089211) (lf 792714903646765076) (lf 2089211) (lf 2089211))) (node (node (lf 10182981046450943836164) (lf 139652607492186) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526453) (lf 8412670162993851039802) (lf 12953526453) (lf 12953526453)) (node (lf 6308978770) (lf 1130534360165761072) (lf 6308978770) (lf 6308978770)) (node (lf 3211559) (lf 7453250305681208459296) (lf 3211559) (lf 3211559))) (node (node (lf 10625612834976808796176) (lf 1008900880973873196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 981894677043822664) (lf 15235342531) (lf 15235342531)) (node (lf 57181383442468) (lf 7453277314084833198088) (lf 57181383442468) (lf 57181383442468)) (node (lf 12482723851) (lf 8191246172719034187814) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 2483134469) (lf 1026943867054456843) (lf 7969903271426765963326) (lf 2483134469)) (node (lf 58827831877675) (lf 8486403092794760036404) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174300739) (lf 8855473108646722584676) (lf 58829174300739) (lf 58829174300739)) (node (lf 1974385) (lf 8781415867995595816972) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 112162668904506) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 1080973869248479286) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1130493677161185312) (lf 1728595) (lf 1728595)) (node (lf 1148555359906676926) (lf 909808493958610964) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10256632915856606773254) (lf 6641602571436743295004) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956091) (lf 1144016568390074426) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701903) (lf 1130525565549002822) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244351) (lf 891800692518862880) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880453062800) (lf 8412616112101741101100) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 117111747289283) (lf 8486457149184428113996) (lf 117111747289283) (lf 117111747289283)) (node (lf 4353927054535982596166) (lf 7305793433487435923464) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 17046683655) (lf 7453367404769078444074) (lf 17046683655) (lf 17046683655)))) (node (node (node (lf 1105927) (lf 119857237147676) (lf 909834883848290372) (lf 1105927)) (node (lf 24741897609229) (lf 8855392017465150701620) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1130500272620437512) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 855760901994168332) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 12885770304) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 1035947767908483126) (lf 132504104607889) (lf 132504104607889)) (node (lf 396363501956268052) (lf 1130512369127571492) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3178765) (lf 6494019608349008805910) (lf 3178765) (lf 3178765))) (node (node (lf 119859250970770) (lf 900805694495195164) (lf 119859250970770) (lf 119859250970770)) (node (lf 140200551866527) (lf 9371900858127027437632) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144037465621381278) (lf 6493884492663606050824) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244363) (lf 792723701350400036) (lf 3244363) (lf 3244363))) (node (node (lf 29140078338083) (lf 9371900847131911159852) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670170696942895236) (lf 1035940071595622476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 999873891047030792) (lf 62129454243913) (lf 62129454243913)) (node (lf 94565113888779) (lf 855780691592855600) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 13490004101) (lf 125355869110316) (lf 999907975907491910) (lf 13490004101)) (node (lf 1062946280693907620) (lf 9371972909123995729972) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062962225558880396) (lf 1130500272888872972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 999876090070286348) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 126457528238156) (lf 1543675923) (lf 1543675923)) (node (lf 3557179412) (lf 139646433312822) (lf 3557179412) (lf 3557179412)) (node (lf 6375923735) (lf 138001058709546) (lf 6375923735) (lf 6375923735)) (node (lf 3162391) (lf 8191327228716233981974) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 1144000075715657756) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 1144019866924957760) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 7231844327605877866504) (lf 1859683) (lf 1859683)) (node (lf 3342697) (lf 828759099599880230) (lf 3342697) (lf 3342697))) (node (node (lf 15369412773) (lf 8855473077860397006892) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 1026937270387376212) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 8781316788803793485836) (lf 15906676909) (lf 15906676909)) (node (lf 918836583665713163) (lf 104465953521726) (lf 918836583665713163) (lf 918836583665713163)))))))
set_option maxRecDepth 524288 in
private def p39697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34628cac6a30d3e46528d6c18f235a46146758241237a46d48d951bb8d4646ea8dec6a3010e33f48ddd121054e46de0158256a36746ac14c80650d461a7c06086ef0d921c841b582a719fa071c8d951af8d461a7c8d78362a36b46dc8d8d143198946b612091ab230a33ac14c80650d461a8434f828118fe451c0428cfd06c646c48da91ad01820dac06a91b7198a4524655818122d2346c8dcc1b10ab946de0bc9149195546d60e3829900ca1bbc3648721236708342db8d1ca3631a8c34f836318fe037466291af86f634428d6c08502ee062406080dd198946ae3508491092a345668b90e91a2946a6350869f0ac1469e32286431a9d281e34f89ff140e280a8d2c18906d5281e30a8a06a347021c12e80df001946868748d3ea33f1c0409f519d80e6001409f519b81220af48ccc6e1232f1e3c399519587120d8a8c9d18f0181462e8c580c0a3231e2c3804b798d3e2e045be861516f1463e380918d8f161bba8c5c6f12313435c09f47398d9e1ce28c3c00907d5003614786a1057a44e4398800d00c6019c3628ca919661ca487482450bda32d28c2c2ab22c1460e0c7836aa303336c12d8cfea2ff1e3437f517b80c600e4071917980e645760609133a2661b4a365c6a303a2095a120c2411a3e1a8c34f915d06c5090636582410d4a1a8c158827f22830a9c8bc513185160194351869f224e44e2365c6cb02ee45ec120826f1a1e021c13a8d1f0512065c6aa912b032632f4031818919aa03a406086eb0d8a1cc412c82bd0d461a7c893c36d06c51b2e351869f0d960aac1b546cb8d9605848938d2b226233541bd81b4a26345ec12082751a3e09bc6878cfb00ca0a2404382590d461a7c8a0836306da44c23f1c7e30e39450e0b791688d97450c365917f18e11b2e8bd824104de343c8ac82ab19f609d468f8289010e1a8c34f836306da1b2a8bfc22b1a5545f63c6871ca2f7063c120828105421a8c34f915d06cd45e612b802b22bd0a0635286a305020a141539174a2ef0a148bac1cb04ad45ce24d8560a2e31e343a8516f81821bac36287630a6612d2120c2411a5545b638481a0a2d7067c06091330e1145a635186a102b5459e1b582a10711459636286d300e5458e351869f03120dec1b34241848245860c79158a2bf063c89042418482451c68780870d461a7c063828705560a8467d8d1f04b609746738c8b00a602940b0836306da0dec66a86cb045631c28adc10102811b2e074914100ca067c384870d0e1e1b1436486cb0dd61b5c39b80c100f60b0c2538d50a29f082c8a2c7030f0a1c8a897c13f00e626a637f87e38f1a1b4a3eac78f0df10906351869f031e0d8c351869f06d60db48a38d0f0d421a8c3f189a913ca09043ea9145010e44ba3f1d145228e343c04386a30d3e453c3f189ab140a09040c7914b06da456c897c0d50542347c8978cd506f634aa8add1471a1e453c8ad915d86f234aa8adc36d228e343c351869f1356281412087e3228a021c68f9159032e06246aa8cd5225603a489c51478d46451a8a7c08722960db48a791450d461a7c1b5828705560a8467d8d1f00ca44c68988d50a2b31a8c8abc69f06d5455638281c70416454e3678724a2a3160c2f7514f832e15146aa514d8e4a030436786f2a2971a8c34f8362a2931a8c350913aa28f0a9c1295145a282450e66a8d2b0d461a7c1bd8362a28305dc35186a102f244ec65e513f838e082a89ec5611aa944ee084815ea2730af489bc0c1226b1cc4899c78d0dd544c635080ed057a1cc436286eb018212142439128a25f1a8c350869f01d20af439887370d8a1b2c375870f018244ac6aa855d0ac6068c0b0815aa25b0144052512b8d42124c24791299a8643a46a551278d461a7c0629125818e0daa891c6810d5d448635186a102bd0d9624f856086c70d940688362a23f189435d511d878a13b288dc1d303aa19f288cc68d222f0c8c34b51158a2a1a52889c0810869444626084dca21f1a1c1f48500a21b065c1b3910b81aa157a884c1cf0061441e34286b0a20b066c1b951038c1e0fa483b51018d3e1a3435d50ff8222043c33e50fd836215f216fd0fd0cf90b3e16f82cf01ad43f6015802d0b2543ee0ec82a904a143e6153824ea1ef0a9412850f58bfa0f4423c50f38d0a0d1418c50f18a1243be26084daa1db007c01683daa1d7127c862455b8736156a874c49907361172873c31d061143968728dd30816372a872d0db1bae103c6e450e3857e1c743c68730a1c3031406485588e7b1e3439e50df8d3e1a9a86ec0c901a606da86dc4210812373a1fac06f07e9436603480f50105435e3c28702a1ab0bbc18450d3819e00c20e7c1cd039e19f2868c06f09320fd2867c49b08b943363468556a19701bc34a868f07f94326329865b0546431e25180d6a18b062c2ac469b8d1e1a6a861c0f5030e06da860c0f500d210c404147738f1a1dca0dfc101026106e60df80c5037142fe28b869ca17b1a3434c4b3f8d3e1a8c59f50bb81f20b8285cc4b50ea242de3c68762a16b0a8c31d455b893211522abc55b01a6155a859c20303ea00c2858c43d0a3942be1548252a15b074412750ab8c021a9a854c43d0a45429e2e5909aa14b04440ac50a38996133401850a18c161834060509f856e193a84ec2eb06760c9a84dc1d1054a086284cc533098e1472131c2b704c5) (ReplayFast.packedGroup 6 0xcec1a48b7e955f1a7c57f833f155d26ce8f082b11a6a0dc433882270d4a16ac19182210cd21a7c4d98b7105aa0b1c5be85db23b62dda8f0d1cd0d3e47841688a0523c6268a8f0d1cd0d3e47845578b7f23c70d2469051e1a39a1a7c690833f06762bfa8edc5d10baa128431c51d9868a2a7211ec23d239b1a8c46551318d0614ec35846f9891e124c24491311a5d1bde351825504a600ac0689120847b08f445a83490d3e24ea176c185228508f6194832b05da0bac173823d0df2458412c8c6323b2320c8a48caf01de47140b78cc902f246e464c8063027e1bfc381878d0f0a1bdc39191cd227e010c677821f19b9476612f825d19ba08a468946f9a2c2476466481852286320c06d86f8a3b3038c37c5149831a452237cd1cb00c2096403986d30daa1e343c7871d0df244fc67791cd1906097c12e8cdd0436344a8e6c6a10d4646e464c811d02c2056c0ae80c5003e02928dcc6a10d4646e28e5c6a10d4600d401b8c83193246e6081817102b945868b091a7855e0a8400651a585d60d2419451a385ce0ca28cac6710cd21a7c2ea863ca2b30ac434f86a5001a0abc8ac80d32313196c31c43138926123c189518581de47128a3c10322bd05060358193028145061bd80f50369186e8c480650de21c8c060861b042133d63c6872898f333d463c8c7c9a731a8468390e91a0934763c587209a0704fc6544cf981ca037c6284cf584c2097466b4ce58e1a30fe3c586d696f301948f346c58bda33ca189ccf321d233c2140c6a10d3e0a02006c6a30d3e00341b1428189fe158467b400d850246145bc8cf3048234748d686c51a7233a404386a121d233c424a86690ce217648ec8ca706261a94351836d06f633040bc800d0caa33e411f86430b6a2cea362c6a121d233c424a8ca700c6476414786a30d3e46541b18189234a0db406a82a723ca33a404380c10dd633d436286450e620b0a364c0ed01810a061898b79048234748c286a50ce219a414086550ba21b248f88d488d93077435186a121d2476c36491cb03ee469c59d8a83140f0b9c17e46c98d4243a48ed8d39126a190c59c823f1a190a061898b791a3a461412086a50ce219a432a85d1050233846728d390c8616dc13f8cd7239a472a140c6710d4a16ac11982810d9234e413f8a070c86181c686825b2395281e503825b04c2341463e8d0d0b7a03bc0248c3f0152166c2398d029a731a8c350869f23451b260e18065051e1a948ef8d490d9208348e586430e3a09fc36282a70e62469415f80e919990a0603486a121d2352436486430b6e281c61f82810b3603bc0248d39085a020a364c25904b6451c68343138d461a7c1b18b79235a1a8c350869f06261b2465a91a319511b261898b79230a090435186a10d3e19c433486c921d217648a08ce923470a9c12b802f08ba452e069836aa2831a848749141054e34142de8932a2831a8487486a30d3e0dac069819708ba00bc12b8d0519a713fc68546c98d464504683431396f20c4c6928313232a469406a86a108ba00b48af4313810e2de48d68d1d230a090435286a10ce219a41bd86550ba2334c8f591b90d9205e46a480e9062643a424a8d40a2631a84893d0e91a79334e3508cf319f243a43218cf10b6a3122644c0e901ca315a5bccd1d230a09048f191a323c217b45bc80e922960dec3644b79848247842f691ef2346478c24880891a3a0a3c8c2831302ee05e4669825d0d920dec35286710cd219542e88b79056e31242db914319112de634f8b7716f2183c5bf4cd3838e1a8c34f82450e521b14398912705791b2635286710cd219542e891b919a50c4e032828f0d461a7c89880c104b61bac37786c50d921cc439091af227e0c4c1b1836d063a0b0c30782fd151147861208d1d23c647848a391850d4a19c433486550ba234348f8c6430b6e24d28f0d1ef2346478c03282410922022468e828f0d4a096414091e104fe08ac6868c5d0c86039489b817702f2450c66151efa3c609048d68d1d230a1a8c8f79141195147be2f691eaa3db1cac8cbd197057d47ae35286710cd219542e88cbb2373190c2db8c48a34746b46569195234a03540c486a30d3e0d8c8d181810d421a7c8dc8d26a34746b48ca91a5054e1a8c34f836306da062412084911a3a33fc8d19143190131e612d8c78a3d3012c86c51e7806e01ca8f2c6a10d3e060467b91b9a37245a28f1c241230a34748f08ce90bda1a9432a8cf90c8624e28f0c6a322814696351869f2349477e67985bd1a7547763c786e0a26f44dc15f51db8b7a16dc6a051d981da33d28ebc053014947560438065038e46bc122871f23a71e3c395518da31a1c828e8c1b10711473e03291aea353127c8d451cd8d4646d462451cb8d3e27f45008609140d4726375878d0dbd471e06f8261057d471602480a496731a8c34f8b3d0c122ce28e1c491092a34ea3acc7590da3030436886f48d9f1c7439286c50d9e1b4c3ab9186a3831bbc06051bf81821bac37786c50d921b4c3aa9187a30e01da8dec78b0ea946ee39287770ead46ce0e08256a35f071c10651ad832646ae03581469a3b46b468e8c5f01c646bc6624d1da30a09048d991bb1a2233ac67e81c723560a6403286a50d4619c4334822b0caa174468e827f0b6e083439086c90f06346432089ff0c3a46d611f8b3aa36746b40c48cc501d6)) (q (ReplayFast.packedGroup 6 0xdbc1614cb181a6034435086710cd21a7c35290e92312173a657cb3f01a6034406580610d4232bc6588cd70392087410c8d250b6643a422e8d291a460e2c20983ea99af1a8467090e909fe337a665d1e319fe087466b4cb1967e063c6578ccb23c632c4695c4ff1a71332e3508d2f21d2465a658c087195e2cfc0c281770d420a4c8bd8ccd21d213fc6654cafa3c62cfc11e8185031e05dc0448caf0bda3404661829b19fe08748bd8cd6995f2cfc6578cb109fe339c2e58cdf043a348a673cce7043a34aa658c0d301a2032c34f82190c7a07246734caf8112478c59f8185031e05dc06980d10d3e32c431e808923c613fc2e58d2d199632bc6824cb19a6e33546878caf852645ea59fc6d7047a06140c8818f229205dc0308ca7194632bc65c91e301c6484465480870526030437586ef0f1a1e2c3698755196232d42f68b3f197932c606980d10196018435090e908ba32cc017838b072a086465885b3080e0faa59fc0d301a2018434f863d0b9616cc6598cbb0826461a37fc56909751b5e0c28191031e45240bb80d100c22cfc36b8ca3195e32e4071829724221bfc90980c10dde1e2c39080d10d4644fc10591b319511bfe8a4818f0dae32bc14b81851946038c59f823d00c20e14655836f0fe62c4236bc18500e21bfc36b80e31912331236bcb3f02ee1b5c90cc297225d483e06886a3227e082c8d98cc2a25f01848ce87770e4a082c00a8007225d1bfe59f819102ee034403086a30dae0a5c90786ff233a1ddc392913f041646cc685519d80c21b6c382919ca41f1b5c14b8b3f030a05dc068806101c6036c63b91b92406323c66180ff227e451409f46ff8dae0a5c59f817701a60344030869f0dfe1e1437887230416083c00885b3018218f4850c49722551bfe36b8297167e08f40c2817701a60344030869f0dfe48542a287fb241e0b5431c8b0119aa181c850918da31a083a907c69f0d462a7c37b89a5047e330a37fc70f0e061b5c59f818501a60344350869f15ca485c3558aa7241a0b6c31c8cd48daf2cfc0c78185032205dc03086a10d3e1a8c8e58cc91a66038c03986d30dae1b643c6878b0f0a1bfc3869215027e2b9407e853b241d485e350869f0d462b9419f8a94a42b1c3c381817700c21a84351813f01fa14cc907c15d02c206823a0c7850e8148360bb80610d421a8c09f819f01fa483a59fd20d047a06140c7914900c21a7c3518ca3195e038c14b9215070a482c1b78b110ffa0d2440c4b11a2920614651818f195e0dbc0c88cb9242205dc068869f0d46030489c86eb04b21e3437b873119520b0c11f863f167e2c4290ad149242a31d401a8191197248440c78caf052e061465180e302ee0184068921322f145968b286eaa42b45240c88cb92422063c6578297030a328c071817700c2034490980c10dd61e3436991b923ce3232909c087010a32a49018c74a4231a842478493196a43a4659520d830a063c06880610d421a8c18a91cb1992038c03986d30daa1e343c786eb0dc2483405c828b0522344c68086f72406095c12c8c8300560244907c16102b948360c781851992038c0c88d3302ee018435084ff1a5a43a46978089091e0302905cd13062a32aa904c69f0d460a848c1472f8eee1cba903c101240947e60e591f8a40b01ac0ca81428e971e2c3a552038d4609b412951c9a3920302900c6ed018142de06084bb216e1baa8ffc2a30ca547f607180db19820bb463d51fb81fe452465351f98d4609ac12a51f799ca067a8fac06101b6024403a91f3987e1b8a8f8c4c70a66147a121c087048547be890810302e947ae19f8370a3cb0a7412b51e38d4647628c8c06101c605e40cf813f23221c328f0c76d0e8a1ba28edc72f0eee1b9a8ebc0f304ea475a368c6d10ed947660e882a504ad475644e9133921e04644334b778eee1b3259fd1490d3e034c0c8863919721aac65e4b0f881a2bfe060913300e926ce00f804902ea05724d1c6f301811ca68a48cae8d970b9c17f423d8d421a7c351823d134645848a489b31a2632bc0318729199203a40bc8b0f01a2034c0c88d3315fe340412b86cb005e33bc22e828b1a5e022424791370c7e18e459f4aff81d21a7c043828915fe34dc31c863d0c7e16cc89b91d5092633bc2e58d2c95ff125c57f4b0fa29226cc6578729199205e40318d130d421a8c0af815b005600b4081817516ee340458791d91a6e2bfc241849108ba34ba57fc289010e03a457f51d9995e2dfc8e6c4a3094234cc8cbc4ff1a592dfe34f86a523112c3e6898d010512021c07486a10d3e035422e8d2f161e0ab467791d5038e16cc12286330e5618fc8cb4b0f9a263404144808701d22c3c69b4b77a29232bc0bc80e900c61a8435186f704ae028c06a82870552116469b8d2f01122c3e2488aff961e44da394c9b31a261a84351818502be056c8a1802b020605846418c99010a037c01e80910dc21b7c3c7878d0e661ca457f8257050e0aa415f8b3f9a6e2c3e3228d3095ff320c0428d131a020a2412281c7038a33bc66e821d1a412abe68986a10d460db41c2818502be056c8a1802b020605846418c99010a037c01e80910dc21e3c39982bd050e0a2412b8d0093672abc4d9832307012abe1b686a3155e476459f49b38d462abc58749a3847a45848e6869f13662abc1688a050692268a557c69f155e) (q (ReplayFast.packedGroup 6 0x140af802b04ae337c07e802d22d2058420680e7090608f40309237094a116c22f916f0eaa464404380c10dd61e3436f8763096e12d42b18569164a08fc04b922b0c0e322e66a9143191548ae350869f0a76308a8b7d23707ca19a433885d919be018434f8d551a1633dc65c80870b7a071c30dc3150c362bea3aaccdf081a039c0308755239a021c8b751cd9a1e16f4674475587ca19a433885d919be039c0308d37010e1d5269bc69f1a1e33a465486ab062a2bea3aac0c10dd61bbc3c6878b0ec61d5469b4d53800a1a8435182a3239a0a8c00286a10d4649149208d532455490625192370942120c66782a300c23414043829301821bac3c686d32485354e251849d2482354c8f184a3246e120c0678ccf0546001435086a32292057c01582190b661d6414991909aa7128c24e9241094648dc24182a3000a1a84351914902be00ac12b8d53052648fe14b8ce89aa7333c6a98758a39b45a40af8025020648fc8e68728a48b45a40af8025020648fe91f80d6999f001407180db01ce333c8a18c86a487001403086a10d46057c08191e7193549066a39149232548fe07980f902e948f68b886d2a36f001435086a3236e3402915d22b2477452427f8cb69a0b001435086a3236e341291cc0050d421a8c68391b7a36e057a91bc17f0306452465c475980c202243ac9212a46b15846994b0798f62c1a691c6a11a4548ce69e90e91a891b163628cfa9a2b1a8468a52318d421a7c32286ab1851462634f86a52311346e68d84ff195548be32d8634a45b35442508d3ca457128c6a64b2b877210d2225c39108952c96350869f0d462cac29d8b24a31b46340605229852244fa3aec78f0eb9489e14e80d680ef018406086eb0f1a1b4c03b80071995489607c81b69aa7354c2dc8cf709fe329a911c6a108b91b5e01a846301261b843c787650dad4886036829f01ad487e20c84b499cf0ab467351fb80c247ea6a1c49f0946350a8efc40d1a8944ae8ef912aa3130ab48c4521d8946354236bc6a10d3e103436b84b4a25f0c54897521b851a0a5c6755203853a480a8cfc68b0ccd34de20686a1242a0e2c299919f08b509061208d36a43300d404a5217987e1cb218bc0e5091a0c5a909c48500c20e44909521580c2484e20683eaa423039406d8c7ea41b1d8c25b51fd81e6196a8fdc5b31995465e8cb8d54a38713fc6a646f58dea03028dfc4851aa146ce66f91b2a2531a8489451b39a020a5469b43518d560d428d0c40d00e9467e22f84b4a32f13fc65e519389fe32d2225c5ed089546466698ca899bf0a4c66f51878ad242da8b2cc3f0ecd339e34f8ce69aa7354c27f8cba862f104c03091be86230c5c1888666a29b470c6a1848d1a9526de12d8d00934f1bac0604995934e26dc1a48994a26b349c1468d00a257071c6654c9181a21a8c0e081c7192134fe89a82c29a5734ac14c829b19dd34ae67d82971a6d348e8d08d46999745341064caf862a4862648c257198531ee350869f0d46485c19d834516552c1e350869f0d462a9c5b48349160d04ee030813a967f30fc39a475181c601ee030807a8daf158c2ab413b807201ca002c17701a6034435086a3031e06440c286d7167e04ec00291fd19de33dc6608cb1199633a437b825704b200ac017815d08ba058467980890ea20dbc90b8ceb242a480c3c28c7b0dca02423a8ccb123fa067c8c8870f23f61e1464886e52372024463d4005967e034c068869f23c61d446688caf0009334604380891a5500163a891e302762cfc0c2818f02ee01846688d011986038c69f80c10dde348c3c58005233d34fe8f180d301a21a7c14d8d0f0c7a172c27f8d049a4706148f18cc301c6338a668ccd102762cfc0c7817700c2348c00291cb027e0a4c8c94d2980c245e2693c2930512344a691c751167e063c0bb80d301a2018434f8cd119c6030414982951a6e18f42e5919699c701848b24c7798ee46e46474cd1830a038c0738cce8ea3478c09d8b3f030a06440c7817700c234cc6688d0b01c6021c149875101821bac377878d0f161c24380920d06de349c1108d1a8ea306443508d231a8e43a469f84871a9904ee59f86d7030a06440c7817701a60184350875119ee34cc66891e301c6342c6938087052608746718039038a45ec03986d30f1a1b0c6918d4708ba0e2c09d801a9a47034c068869f091a124469f8d5519cf172c31e47518dae06140c7817701a6034403086a10d461d448fe8cef19820c4c6588ccb19d21bdc12b8259005600bc0ae845d02c233cc0448ce70f1e1b840488c7b240633ac1b7828d2271339e376870b01820d040cf4ccb8dae32c4189818f19de47f40bb8061010e0a4c8bc4cb1806a00dc63d91b919210c4e35083128ea3034c068869f0ea232be24b8489092644ac31e85cb1a791d460c2818f00c232bc3a8878d0da632c401c8ccb19ce3322665ccb1007232bc3a8878d0da6478c0c280611996330c673c0e300e5337e14d8d0e999732bc3aa878b0dde06140bb806100e2021c1498d230182038c6448221198932c665787550f161bbc0c2818f02ee0184658821d1996337465f80870526337a658ccaf0eaa1e2c37791e3030a063c0bb8cff1962021c6918cdc9963478c67f823d01a60344065869f0d4a072410c821b196234942f6918919cd348e0308293198e337e07180c099af) (ReplayFast.packedGroup 6 0xb422e861b09360d968e18cb68627001424e82819aae488a137c23d062609bc8f1914919aa0c4c13791e30d421a8c002815f02060b246678cdf00c21a7c1408c9d1a0e00dc0438ce30182120c85085611a8d0a06189826f23c61a84351800502be040c1648ccf19be018434f808905020304241848f092244f2140c23d23c60184375878d0da60a042f691e719250a06375878d0da601848f38ca084df0a0400286a10d3e4524137817f246e0d94659426f85920c4c6958ccf229234641898d2b059212941378491237d09be37b80890d421a8c002815f01fa333c8a4806101821bac377878d0f161b4c3808d4b0bb209bc658807284df022403080c10dde1e2c39086eb0f1a1cc436f8259047a0afc89c860718f6332c107843d000e070c18a8095194a09bc63a45d980c232ac5928cea894b1a84351800502be03f48a48cc30e050a0618982c9047a0a048f19149199e176466a86a10d4600140af810319be0f948a680610eaa12946838c9d010e00dc06086eb0f1a1b4c8ef8074894b1a84002869f0ac2337c030808901821bac3c687090da608f435086a3000a057c081916902c2343425286d70bda322c3acc36f033d1d568a4823d1a921b1466985ed232d1b163628cbc8bb3345c67e85ed1a3d0a061898281246e341430d8d0c85030b241898d2b0d421a8c002815f01fa00ac8a48ccf0d3e1d642b083131a560b248a48ccf0d421a8c002815f005603f43ac828106260b246959149153e333c1f2914d0eaa346c37b82590bb12a7e0448d488bb30f9433486710bb201846a19139226e16f459c833b23191d568a48ccf0d421a8c002815f005603f43ac83e5229a018464d87551a6e021c89547598d46035412b8d0286270b243ac91890eb234143ac80050d421a7c2b082c90eb2333c5bf82a92436018454f8ce9196233dc043831322f12a7e1648759153e45240028ccf0d421a8c0af802516fe0aa4016921b1a4e34ec1fe8d09038e021c03085b323f646bc247872519721ddc18a919c9a7744bc6594d27a25e32a254fc759059246243ac91491a0a0b24667921b153e0aa464d8d1999e634268978cb49a0b0014350869f0ac248da667c00501c603948d8921099370e442468089243600148a4806101821bac37686ef0f1a1e3c3c586d30d8e1c8464d8ccf05030a046534ccf8d421a8c002815f020603f48a48061038e006c01b8c8d062a44fa64dc6a10d4600140af810319262de46744a9f87ca46523acc2c9000a018435086a301aa120c25184a1199e48dc0af802b0206095c67d87591a76326c044803722f11d6616486a301aa1a84002815f0056095c67d8103094648dc54f85b30eb133ee693913519f91d663ac8d4f1a12351468c8087062d2a7e34f86a5245d129666780611926342401b91a0859308f400280610d421a8c6a982c90e5209040af91cb005a129404382950bda34bc874845d1a5a120c24d8ccf1a6234cc206818115fd129616491b7053a3402164c005094a0b2414f8d048593129400286a10d460b2422e802d02bd0b266a68d531a56129400286a10d3e34142b082c88e07018465e8d0f19f605fc18a91551a950b2614e86a10d4600140af80fd229208f4030869f246e34dc6618d391a4633cc65a81c70d560c5454f813f047e1c0c4d2878505921c8c58086070421330e35086a3000a057c07e9149047a018404484910bda33a46548315027e1c0c3c286f10182038c06d8cc3228631f269bd2370d421a8c002815f01fa45240308d0f1aaa352c04390a10e061e143788d370181353625280050d421a7c2b084a5000a1a846a6845d1aaf00b48904d4d9aa6129411e80052292341414e87551a8617b46a4d1931a8d350e8a491969a6f038c06d8c8a9a0b1a843519244894b08f435084a51a0a478c69b922d1a1217b49194d3781aa033c6a986a10d4600140af802b043219c433483e50b9d34162528d0d246e03546a980050d421a8c6958d052292057c01580fd04ae449c6678d029a1b035411e80050d421a8c90e849b1a8a057c2f6802b04ae3422682c4a5247635323aac6690ce20f942ec8d0b239a34da252c0d5019e354c00286a10ce219a435187551a0a350c0af802b0206086425290e90b9d12962d991e319be48dc0738483047a018425283f11a1a021c06086eb0de61e343bb86d30f0e355c2f68d231a921aac32086209aaf039c0308ca11aae00dc21280749a1b1a94329869f1a1e342c68686ab0c8210945dc4d438eaa341491b8d531a5645ba682c0d5047a00146a191a9093634142f68d3aa2df039c24180d5000a018435086a32292057c01580fd04ae340c21d90e91a7233c46598087062a462a681c483047a0184681808701821bbc3c587011a9617b46798b251969352e0308cbd164a33ea681c48301aa018491c8ce91952022418a80c1231e340a3acc40d01ce120c06a80610eb248e464e8087006e2bfa3aac6691aa6186c06786a10d4600140af802b0ce20f9406a85cf0431186e35180d50d4200140af802b04ae03f48a4823d0eaa126c30d8cd582fe32f465a86c58bda32a230dccdf01ce120c11e80610c36473404380c10dde1e2c38086c500c216f465e8b25862a04fa30dc3e50cd219c42ec80e709060354030869f0eb2352c6799239196a071c043861a8eab452433483e50ce2176435180d50d42)))) (q (q (ReplayFast.packedGroup 6 0x2a8c90d8c9d088609040688177087e34443708cc722ea1a8c074836f2272030454686ef047e1e2c649870118c11b8635291b908f910fe8a48ca3195603a45884241a29208f464e89b300d21a8433a86710d4a1a8c8b4815f0056040c0ba830b01de028c10285a9078e020a04cc3652292001404c8c691a5e345c65a82250456486c0318cf319c20c540e1820b0e4a1ddc3738241030a450c8b48c8502c20c4e04280df04c200fc048424186ca02640028c69044a33cc1158ce1038634bc90d9149196a018c18a820b0e3a1e343988d17047a1a8c1c28ccd01d20dbc54682bd047e096437b8d06813308f48a486a10d4a1a8c04486ed00d208941158c59048206148a180f522d2057c142816102da007c37b8083062610fc04c8c790dc20db40d88aaf01121a8434f817f0dd644e4241848f0882157467b831513391bae07680df190d1b8633481bd0bb3145c34a409986261a941428c5901121a846758c9518fe336467e920b0086097c0e1820b133a1c9421e87770dce026221fcc59194e32ac65d8ca518ea323463c81c301be00f404886e30dc208363c5878f0e2e1c8439981eb041a176c15f4241a2923164044869f08861ca46778cc91a2634d466e8179051603a40e1843f2242034406981911a661be466585b30b6e18f4120443f83860a2c044823d01fa040c64c80430bb2332c106843f16ed176604485b70b72090469684a1136e34c2221c385229231643768089047a486c5838441088610f4378817f18a2034406286eb198a330465f83151922483c39287770de61b3406080df18ee03fc2ec46eb82fe486c8a48c59153e46e440b80e906de030489c86eb04b21e348e2870902c2067a54fcc83153e314c1b78c792271314e63f8cd919fa097c01f861a98a3452462c921b0de21a84351815f01fa040c6288cc1197e323c18a81c30086082c5bbc01b16ee1c92628c6a10d46057c081916902c205fc90d914918b2205c074836f22d5205e62c8ceb192a336490581c3229e3182378d149194632ac652817b01d20dbc89c825904b61bdc65446ed800a318c62f86c9051a0e1437846c9811206148b4816d02c2450c8a4800518be315467c8c5118a60a34031817f007a205c04886e10f1e1bb43648c6a902f001412c825d0dee3172362d1e300ce205c6598c7b0d891bc60449149000a317c6448c5518ae018c0bf836f0de20644636848f01821bac3c68709034a14cc58346f1800a452462a806301121a8434f916902c2067c38787850de20304241848f0ac231b2630c0ff027d0d9600283650442088c6304755805a0f822ecc04300350d9600283650bb2452411e818522861d54658c6690d2d1d561bf822d0ea9328635191e49937326c5834aa3954632b262dc00518c11d5658380050d4a316c6348c55062a10f423e875486cb00142ec9149047a0d9411683831962480c352847d1941327664e8b0699630d941168cb09367012c35086a3136532c61c183131a4a2c1c8a48c59047a1a940448441087a33fc656817f15461d5423e91b919da44fc39287770de61c14060813f01fe323c0758c9e99432c1c6928c9d887a32b45518754993710f43aa4aa3862a33b23aac755154531660318065194d0d9611e9149000a1a8434f86a318b631a462b8c5500ca0a5c044817b062a0d9463884910bda317437b91f924060a7412b825918b2314401580dd007e186c890843d03222b943558c6c86cb022403280050d460a8c6358365090a0304377878b0e42326c10881c1038e095c62e4c9b8546001434f85b30c7a128463785b918cd322e0c380d6990703a406e8c7e98f7128467349b7838603b4242828b00ca1a7c3648ccb0dd616cc3c686330c7a1cc431f82a9136e0afa5bfc6850ccd2ce6154863c8eab1a7c3aa833f15952c9606086451a7d2c3e032820c953f1a94351917704a52a7637880c08d9312143644a9180ca0c548c647558d421a8c54e8a95087a2a42381c4c721611bf626086668c37472404a45d998c608b469044a5859a035a1b2c00518ae03ac635431386260a4c1488cee862748fc680426f8f0a1bf2002c26f234e1a8c002915704dd0b26150836a84df001403086a10d460b241378d130e5245240af8ccf005600b41898d2f21d2117422d8d2d01aa120c24e849b08be46dc12b91b3048234cc043818106ca0302189c26f0e520b2466791cb047a02241898cef23c6340467d85ed0482129469481811a66128c8c444a5890612346738d2c8627022413787290d421a8c002815f020632648b481610592333c8e58b790daa1e3c370831302f2332469891431906118c0494313859209bc68986a10d4600140af81031932333c5bc86d30f1a1bac145808900c21a7c0608483091e48d2137c2c9000a1a8434f826f0626478c67d85d9094a1a84874843b000a018435286a30c3644a468a8d3901ca057c043802d08ba116c241849b08be030469e86571a461bac32292310f1a1d8c29984b88c371a8400280610d4645240af8ccf005a040c22e845b0906126c22f8d1b0c360d9406080871952334468543658dd61e343b18365081a1b5e32284b68c3701846878ca11aa2021c01b8b0e8bb312748c443138d4209bc002869f062612968b9923686270b2490d86a104de43a421d83131a2a33c407291491a750c4e13783130d420014351914902be) (q (ReplayFast.packedGroup 6 0x40c0ab41338272007c09951b18c121aba8d7c339226146a633b85a8a34f132427651a18a2646428cec4a30c75466e1cd83f6a32f143427143e38bee196a1ecc3d900460f8a8cac6710d4d464e34a866b0b55464626484ee8a4b1514292518f899213ca195c33f065546361728345063516be1e885aea30318242f9517b83620e0a8bbc2e305fd45d62c68030a2e714d4290516f8112426a8b6c2db071145ae09484f2a2d316342c58030a2b7132429751578112021c2f951558c5a18ac8a7d1430af1453631680d6a28706bc0d480d6a28306642bc513f856e099289ec11902d144d60ff8308a2570f2c276512985ce0cb2893c2a9223f072c12850d18112021486850e38112021c85350db85a20e02868c4af08d5431e0cd8166a18306641c150a78b0617d2850c49d0c6d426e26185229c8f0a9c19991829aaf01943ab91bd22a647040088b0e9aab022424887809aa703c406b4d51872610ac1fa4d4f80aa029a6a6c45908ba0e542404d4b81ce036c0728e469a930e442098d3e9a8f127c0c28d370a5206bc2ac4d458076039420f80749a87037c2328041012934fe1f5923d00e934f673c85bd1cd134ee02480a69a73063408481569a6f14a48524d338192031c31c4cdf8122337c0d04d31821e0bbc0ab4d2f86de05ec0394d2d82fe0c5409f4d2b820606140b681569a4f03840208467012934960ab815b022214ba641c25b038a320a691c1890379348628d85589a3f17042e3867c9a370e7c1ce867c9a331f8c5874d17862a03fc6289145027d345663583da9a2718ac35c4d118cd61a5a687c42f010534363698d0989121e02682c0350832119c681c07523e6024a64dc291038e021c03289a30e5e326a645c06b1915340606881b499ff16042d04cc781b6331a67ec295238133ee0cb836099f317e43534cf7831206d2679c35501ad33c60cb8cd699df04c409c8105061133ae2b584b499d3016c1ed4ce78b660fda671c143005a0fd2670c1a10126337e8ee870a99bb31ac1ef4cdb893e0ff266cc28b0b6e190c30e4cd7855e431a66ac49f07f5334e03d91650969333e211856b00f6333667281a099970e4c664c49f07e931c601a80db18e1331e01a86c8998b0b9c1934cc388ce024a660c0c7018a0d8265fc5b91ced32f62b581a099770e4c1fa4cb9805e0f72194c2eb065132de14585b70c86438c5874cb58f0245b2659c781241932b6157863a995700ac1024ca7824207bc0184ca589b2047a648cc9106c1328e1c983fc993b476c0484c9b848e0c941b04c998b660ff264bc27b0d4d32560e78204992730fc03a4c5f8b72317c8e74c91855e1ae2647c38d07d5323606a836099130abc643c4a101ad320e14491ed048932063b184b498ff1adc157836898f70ce41b94c79864a0db41b04c77987e01ea63ac39307bd31c604891db048931be0488c6d8dc630fc3644c6b87320e5c33e4c6980a609ec23b80a898cf0b9417e4c6583d21c5c3964c6381be00fc1308c5c98c30eac26d4c5fa3760faa62ec0852335186e042861a98b301946654c5780ca463218bc089062d1b3e03386ce98ab05e48bd4c5381ce487a37fc4890dfd269e1468cd688970224225478f810a47d23c6c17918c11e2e24392148f13021490c47878846436a03cc06100f101d60308074841701941054095810a0252122c08704890fae03383ea8123021404844478112111a108c0650421083e032820e827f018c09f444581121112224c0890891024e0428092812f021404b4785895e11a2123c087048d1dee3c5877a8edf1e2c3b747178f161c5a37dc78b0df51e063c689a68d871e34361477f8f1a1e023adc78d0eb51d163a287888efb1d143bf476d8e8a1db23a7c7450e9d1dde3bb87868ee31ddc3be47198eee1c623a4c7850ee11c3e3c2870e8d8f1e3c36347158f1e1d22366c78f0e29006e366801a8d8f1b1c00d46c38d86006a039c0e300c201ca628c06524512de60c4914096ef1a3c88a4b118d3e447a583c57521d52abe03690a6843301b410c46c18d3e1b0235fc69f0d7d1aee34f86ba8d731a7c35c46bd8d3e1af2297c6a10a5d0fde03783f6810701a4041414380d6050a19bc6a3066d0fe603783f887f701bc1fd423d887608f2551c68f0d292a7e1cd90d0951b013c86049b780da426a4d9c00518e1205e0028c6c8ec300146354743800a31a239fc00518cd1cae0028c648e53001462f4725800a3152390c00518c51c760028c6e8e031a2433346f98bfa1a9a039d1f700e51bce0c386f180d6456a377c101028b01ac0a246ed81ca2de2106c0650e5a083439546eb851a03a41b782bc828f01ac0c381468dc3180423c46c980c201ca362c18b0aea06da1fec06f07f9110e2ba84418316157a21fd0dd0abd0d963bb874284831c843c5873e847b482404c40c18e8a1d8204cc0991a4a030404c8d20818303040c2916902da450c0449149013208f41b283810d922c1c220843d0482478c67d8cad00c605fc21f821f18f2336c64b8c810086037c30d443f86ca02646884241a292026411e8365070203040c291430d4a2a8c23e8c9a8183026469083650132316c044823d07022c1c22080c123c6087c67d824119f63444663817f00c603a41b79181227109060449149194632ac378836f0d8903068a48099047a0d941c08b070882316c04486a318b2) (ReplayFast.packedGroup 6 0x1a9a98cc7b726024c0c989931787fe01a4014801d081610146e0876126354c0e98087b707fe01bc0348029003a1cfc6e49303082e4c6c6df5303a60201a40378dcea6031e4c3db93172606144c2038419074e01bc0358025003a4c048398ef70aea04d40988f3f060e0584071817926323dba98fc41320394c762129010a6071edc00283ff00de00a400e931d26364c0a98ec7b70f264c5c98e8575263e4c8c275806f264e41642099064a64f01bc2069325884a4172991c0e3000a0ffc037806b004a007409a8131060e05843539321264a103477893231ecd4c96071806b1de63da4991c17926314c86014801d07be17f41ed531f800a0ffc0378029003a4c6c79a840d1e714c7600283ff0052007498e840d2636418a98ec06f0052007482d931b89d60f7c37c83daa633333409d530f881a104c987507ba1ca376a838d0710846109483d5071a0e2109c83a47b780de01a43db93099ad63aec2128ebc8f6f1edc20693088f6f01a43db8d6ea62f158c3c95315880a3702989c0691bad4c462c485aa833b067462c530f88224232986c40720c94c2e0379074a613104c76345d78bae19ac2e953078196030c0de5305806a45e2981d00308264022980d00d080e401a97fc60101461202977c1c325a54b8e014801d0bf217dc1ee4efb819e00a477d4f9f8722111277fc1e30b453bee2fc84569a7f01bc0348da9081636ba3dbc06f00d235cc2058d6a8f4f00640038d3e8f2b01bc03580691afa102c6bc47939f3e1edc77d92ef25c60ffc77f8505019e032c06187b1037a1e8428c8559099212ac3d383210f321e74172856f03361e543c952fd85ca49f2977cf9f0a0a01bc03487a30a2a10d43d492e7874e43ba77fc3230f6f1a5c3478eff0f6e4b9c03692ef1f1d4bee2fb85a8a5f300ec03a83b525eb1c5436a52eb8d061ac2971c06f00d241e483f84251b9941e6206840b1bbd40862ff86a69f3f3e7c77d902125c601bc0348dd9081a41e2971ceff0d2940867d287a2841304ec36982090f013e7e7cf8fa580de01a421b4efb9df63bfc97186949f3f1ec428587a29dff033c06592ea9df7408419192e300da3bec7d2806b1dfe0334065879d062a4bd48254efb80d63e7c77d52f78e2a0eca7cfd021064613ec971806f019601b47cf80cd0f3a0c5481b92f5a5520da2976c6390bad408697192ed20414bce34092f18c1e1ab2810c06b00de408480784fb1dc94bbe2dc9022a5db033c065869925d71a342af52e9864606f27d4d2e91f4e3e7c2da8fa8a5d34ba483f85b721014ba62dc85bd212d4b9e037900ea5cb0d1488352e38a0a15b43d852e1803a009c2fe860104091e5617f82fd022613cc1e887b503c6472c3ca52df85ca13048cf52dda5ae0f7a96dc35707094b663db83e90f454b5e037806d25ab16242ea52d385163162367c6cf161d4b460e192cf85322c3a966c4b51927324c3b352cb809203bc04152c9890a118422283b30e961d7a963c4a107ed4b1606980c903794b0e1ca8454a58314a40af435185360d4295fc0630302268a95ec0f102de029295dc3a30cf94ae6295855a84230a4410852b789d610da95ac1d104a14ace0868142a56319f4957c49d0746115a956c89910c6046448552ab90de023c42952a98d1a1a52953c6a30d4d4a9631292a38d221ae2950c66306014a7e1d7929d8b06167226bc66109ae168294dc5890b514a662ee92978b02167294ac08f08dd4a4e179812506194a4629a851ca51f181c2c385eea51b0ef41e780308eab007c3aa528b868a0dca944c05501594a1e7be8f890bda3e4a942c1f704f94a0e0fb830ea503346403a527f8a6215c293ec6890b0e199a93dc5f908f92c463488b10a4f319fc19c86baa4ef0bac93ac349064d49ce3468696a4e31a3c34b526f895e15b2936c349239949ae1d8859ca4d30ec426d52678bee1a9a932c1e3140d498e21e9098a4c31444276525f85ca0bfa7acc6210eee268a720c25f04b6390270ece1d04ba3d6292ec5830b3d496e08982fea4b3131c8545257847e0cb26a4c48d1a91495629a851ea3e700d403a91f30f11494e26184dca4a30154054524f8c2a448a193c23f064d49360eb81d90cf9492e043828913454926044848f0f01491e14b818323814916079826d0151490e0c7833302ad490607c923f8312035a91ec4710d4d48ee07c818b01ad48e625083faa46f0a7413581cb049d48d60268082a467130c28f482b8b06168240ec05b19b9206e40e881b075e20aa40ec3b107562072918c46308c237c2750c2b706e13a7674e8ea10bda3a5a917c0f11bed48b612d8242990717b4641522b806a118c049522980ae04d290fc5cb043148762f68446a3f300fc8fc521b85420d8290cd165096d32960228ca4a42f17b430f5215854e035a908c10f02bd483e1c9805508ee02a42ff83e0a41b485c121520b838e090a904c05b00610d3e0e2825f04850906120834ea4070a240e2825b048947ee24a85b507d547e62318261012a47de8cc82bea3eb191416151ed831a46aa8cdc4992335479e0c78333054e0d8287cc33321f147962f891e3867208ec19b51df84f2476e07980a8a39b08fc3048fbca397028c0ba51c988c215b28e2c5df07d241d2860c3392181470e260850709b946fe2c0859ea3770b441c451b986420c2a8dbc3230d3946ce0fb83088273))) (q (ReplayFast.packedGroup 6 0x34622e9c0850112064487b87910ca20a7473b8e7904a216dc01381d90f72489c24f85d29c2b064411980690cb2203625182a901ad1f2e04480851cb2391470a838506de20343e5533da1ee0cb422f80a9004201240298251053a08ca8c0c79b065a117c868c49b0a561162424c5870be920e6196882f08be1f863f0860301120214043826708da17d4419c1dd074e15fc2d64831893e3542417c5ff0bf620b687188488f2f1e5c3dec5fb0f791f7e42685fb0fbd1f4e1d887d28fa31f443cd4815805e0862406c1e310291f7633783368fa31f443dd47db8a2215da3ecc1b10af11f4619687d10112021c87185f323024a3c2fa86050f7219843ee92a30fb214c4858883921a2152c41f47d9a54614c42ff90b10fb243442a587da8fff1a5c34a85d10b9e127c6a8821d0b591f763f285ff10951f4604480870be60224042808704ca1914235432d81120214043832d0bfe17dc2fe882f10621f442f99181251e17d430288330f72198c34886bb04ca0ce415b880d064e1ffa196d33d010a021c41686010bf21f74424884704ca0adc40a8089010e17cc8c0928f0bea181442587b90cc61a4435d832d06ae200299ed343267e180499e5343810e02149a0c1e304cd4cfe87187dea67b438c41747ff8ffe0d5c419533b8d061ab299cc68f222d4cde33686949a07036c68153338cf21752994c9a900e91e9e24e82a90c6d1b3e3d386ce8423071c1085323876220aa98ed1bf0b3e160c5ef53198a8a1c0a987c40d241543968728bb30c0e2eda872c60f0c122eba838d07121c91e1e8388dd70f0e376a838d30f20e14c5e5d983ad17c531be01a8c6ea58304449604cd780d203bc66b52e3884615ac25d4d3b81de34ea96ec04b037d4b660c88138a59f19f4635920d8b2200c28ebc38f08c2111287bc1d121ed31be06d8c6ea16f011c20b859b0769157624d852b0ab918d60e482188c6718cc06a86349f8b191c85b426d84da1ede02a80a48f2b0b9433344118b7a4b3a02fc06b00d2104402f87951af51c5e371871703d5017e02f841100d610342098efc8823017c3db8407081a104c20890649f3b05bc05347b788221eda69fc4c309b51046208856300be13fc3c94411882234fc02f83ff005200743d886930a264b7496c4e29807a4ca26b2c71f161d34362958158999b03a46d147ad84861cbc9254791810a022471446ed89a619f22a1c6df01250c1e38c81ea80bf3594037931d00be4c646b2405f860e359402f8ccc86ff060409f405f86fe033406580c300de01b402f8fc50f22475c1bd9307036a15d468684251f3a3fac839828b01ca1bb40c086d30f02150c1b081510f593436037806d00be3e8483a8fef20fe0a2c07386ed030234328ebcfc500de01b48eb8fa120ea3fbc81c828b01ce4c5a8ebc06f00da10947ce8feb20660a2c07293169f8b01bc0358fc4a0f70adc1bb437fa0f60dfc1ff806f23ae482e9918419083e41d28ebc0cd018600a400e92e305c218042ff83dc9fb705fc6574ccd9aca33340378f3f00de10947a04fc59dee109477c4ccd999a475c6b284251f8a0c1c0718037266e3f6a8ebc56326653f6e037806b1df133367e28d65060e01ac0378ef702f203fc071803707fe10443648ccd0daa158c3ea811f09aa14627e2cd65060e038c06580c300de01b40358025003a05840b193391f3a3bdc7358179014a055c12c83251fb6475c1368f6f1f8a04ec0e1829124193f6e01280cb02ae0c94035806f1dee01b47ce8feb1fb61bb489786d3206633d4921920b1f894ce618381611aca10940b1806f1cde030c00e80a7014a180483d4fdb80de0094145829705223f6c9218faca66f05e4666533582f2038c66653338ad21e4a6e5c1631b954c8604381c70d8d372e06e80929acb01a40378dc91aca1e1c6e54d659aca144c034806f0e7e0ffc3db93210d4d4ca60b18ce0a64b1a5498ac66d09dd4c4e1e892e9a35213ca6b2c06900de36a4034806f0196030c3c98dc926524ba46c047b780de01a43db8dbf1b92105c6e747b780d21edc6bb8dc68f6f10142009312860f3594183806f00d21edc6df8dcf00de01a4985c4171b9135de20593148e4b01ac03484ff0e491ede3db83071aca13fc03580691aee10146be4ccd999a1b226b2d325083e10646b2930aa64f098404a53259aca0c1c0379323a64a4162743c5f72535359620984070f6e0c1c03584ff1de90c1e69f841107fe00a4012801d1aca13ac99183df026a0c1c2d58671264d359603493330f6e01ac27f8d6508263a1a368c6d109714cce0378069261201bc034873f08220ffc9935331847e4272995c60f0b7d4c7e3078345224534fe034932b1a7e4c7c6d54d3fa656103469f532b80d201bc6d4931da63a4032994c5690f6141ee03780690e7e1a9a208c06f00d241ec3c3841126323722208c40f0822375a83dd07b26564c6283dc06f00d241ea981c60105c11ede98193290f6e4c3a997c1c718b14cb60f18302a657104c206908ca6531edc98c9302a63716dc96851cf8522473a98cc06f20e14c5e0bf912ea6071edc037806921ca373c037806921ca376c037806921ca10246eb47338d9a1cca980c5fb0d4d0f9e14581c304c2186c04a83e70dc6347458747b78f6e4c04981931707fe4c64200931aa64f4c8c353531b80d24c6c6e3932389d64c8298dc0690e3a) (q (ReplayFast.packedGroup 6 0x4a661f49080a523183c601524792fa04646044bb18c1218545d85241886a146290fc6090c2a30ca602c6090c2a30128fac11910d5475e3048615150546062619290a227151497250e38d1a344a856c49d20e30b5432c4787a0e21e1a7e5c11910ad3f260768cb28caf127432b4fbf81a206f27aac607180d3d4e1f485be9ea30cfc8984f1f875e43c2781c50911e13bee28b85769cf3072c2d54e778d421a9a73ac11909b939ce08c925e9cd314148774e458c1e448a720c18501ad38fe1ea84809c7707741814e3982320bfa71bc11910c138ce08c83029c5f07ec2d84e29875e20aa710c5e1253d38760cd8e1b896215ca0b2c19b02c9385635f86bd0d221e9a703c1192385372e34686bc826f040c09b41bb830a06ea6cbc2d50cb535de26e8d618cca0bfa69ec2a90c7134de260927c9a3306140db47eb875e1faa68bc0e72599337e06e8cde994f07f46534ccf81ce333a62ec0df18b9341607392e2998703747144cbf8d024caa63fc38f2591269e7208e1c909b0eb494c484b81da47d2424c065248d211e07181a0906f05fc68b482f807e4c9a416c0652641207e2098d768fcb038466147e185424902292c4c70a491f462fc865a8f97038468246ff81d61bfa3dec0e9134d112e246844a8f1f00d43c747bb890a475a2aec1910ab91e6e0c88d0c84db03cc1364791807a372a3c6c5db237d1e26156921e8e83065c63f473f80c61e32392c0db0f111c8e35086a302ba00b40ad80d308ba063c04c45f3819601a4037873f0d42033c34f87250ac2205a2e9c2ef066d0d460c892c0865b064469b4267854a42b2057c47504e602ba05bc5fb0bf202dc06480ab01520544011845a816f17ec2fc845908ae054401180ac815f099c41b80a8803b1f443cd832d08be1eec00e87e10bfe20b200ec5d3010a02242f980871c6e007473a879b0bf617dc87b8791015e0354128825303960ccc7108e5906a239e435f80b686a302240428627094239dc3dc85b91cd102de355884b03c61f92057c5d30be6007405780850ba6021c04485f31c6e17ec87b85f70f36031c128825303960ccc71082dd1c2902be04480851cea02140448e73015e39a42fd80871c6e1e6c05b8e21039602e612882a9053a196205bc06f010a021c0448e370bf643dc3c880b70f9639e473b86590b6e0a7491392d104a606340c78723064a381c72c8741062a0d42057c085010e022471b85fb21ee1e442fb879b015e004c05d80b701720f943de8e210396094410282a9009a34f46b08d570f151ef61f28791011202143de8d6100d21f2c69e85d70f711f2e2fb85fb010a02240438e370ca242bc154833301ae06143e547bd815e02ec05c8089010a103465f86ce8be71e6c3e887bb065a117c3de85f30fc11f3e22c845709920e5427945f38f361f443de85d3065a117c04280870bee17cc064826708ae00bc0118395073608147198e351c3638e420091130f9d17ce3cd87d10f7a174c196845f010a021c40f882f0be6127424c8e35010a021c71f8e39108e02bc0098003010a021c20680750da645c48fd8e3c8be71e6c196845f103e3bec3dd84590296035c16685f2905f20bc06a825104a600bc41cc15108b520be22c8457005e054412a481f905e1e6c2e987d1003a02140438e3b065a117c71c881f004620e422b481f8ba602140438e390f361f4400e87bd1c760cb422f881f1073127424c8e351072211e6ae8e2f107f08b432c4839815e000c206883900e9207e04280870bee116422b852d005e00b41ca82051c66386c71e812f0b3637a427992ac8f9f207c0f187ce907302bc05d8085010e1b743b684bb0dfe158c86e8e0e906f0084011825101aa115a417c79b0fa21ef487b87bb065a117c41b80d50552115c1cd882e906f43dc196845f04a200bc22b849d093220be04480870bae21243dc47d38b7a1b3a2e9c79b0fa200743dd832d08be174c41787e10fa603c42bc80f30f7620bc04480870bee20dc7e58fc91e3e15a4871883e906f031c87b825104a6072c68c48358cc2148a3e9c7bb105e0cb422f80a9009202ac0b080af000602dc0448085010e1f4c7e58d9702de3c7c36486d90e1e06842b4846a8fa7117c054802121ee094414e845f0152012402982328ba71e6c3e8801d0f760cb422f85d3019203bc22b802f00460e541d0839b105e099c056817109e61f843cd832d08be02b42fb82050fa5174e3dd832d08be1ef492880ab01520084011804900a6174c22b80d5093209443f087d3865a021c2fb88390fa63d547a9816f0af23c0c2b4883f076220d23e9c4350fa6207c1d588368fa7078c3e948398112021423647df8ba602a405680c902a211623cbc0872251174e0118051231e116a133c0c7019209440178456803b1f443cd8085010e007442687df0bee4d04423401d8f361f440428087107246042e9801d03ba099c3cb401d8112021c0c880851c6e17dc196882f08be3d442f980f323be3f347e49251003a01247df8d970832166c40f8435059a127c06b45f3810e022432c86050be5174e8c0879b0fa220e441790f70ba6031c128825303960b7468cc5f70112021468c8e21066638563e580f50465346607782328ba71e6c3e8882f21ee460441c85f7002202e40448085267a1e442e98e451c2a072c10282511cee013402d82a91ac2398c73c8d450b6e) (ReplayFast.packedGroup 6 0x1a5c34a883f2481254e22c849d12a5282e1b48336816f02dc04686a321c633e422c434f8bf2194a05bc08d21d24a9c2fd85f70bf2116422d80d3093a00bc016802307460e5410280b71df64b040a1834f1416296451289d914b6078c4414a5b9ed63d9c27f8ed2944b306c5ed8c3d17520eac5124a5994d229ec5408a4113b228962a283e920b5282e21d909b123d0d3e04692a7016e28942fc845b005a11641d1849d21d24b042fd85f701a610ec505834f213629bc60c4a0b94b6426c5054a258bf2116422d90e907461274960843b0bf217ec2fb85770a0a289452c434f864a05640b0834f274e426c47c434fa1360d3a52dd09b183929665298a7f14da293e1d88d3e816f023495385f908b6116424e8023005a034c06480b712a605640de813502e929365248a67109a28ea512ca6f149e2632509cacb25fa2f8a1a7c34f1391282e4f493a7179d27661d883af170d273e60d8bcb183e21345cf49cda7361ab24c1c9c5140221344e8495994fe294c542884d1489255e5378c1092ab29bc538494f8c2a1a04356494da15a11624a5c43b2131251e622932d1409250e0f1925c928347fc9c243758cde19e42e7408da54e17e40b5808d254e17e42fd815106ea25045e0896b13b6023c899816892830dd49538151011a25042fb89690bf6250c0f18956928b13fc6fd494186ea4a9c0a8808d0bee10ec4a2894703c625040f185f92775251e2fc93870bee17ec21d89df214e45444ec823b0c0a4b042eb8679040e266c19b82e50d0a4d5a4a2c94515a1250604793b486eb4a9c2fd85f902a202344c28a47129e298404785f714b229742fc8a47270e10ec8a886050c2a11b452d83a7075a4eca046d2a70bf202340b5c6a30d1a372c87186b908ae4abc1d083310cf9059e1ab87dc811b4a9c2fc85f70bf610ec0a8808d02ce25d44aa8949276225920b3c5f90bee17ec0b393a302324cb408c89ce82cf2f6c53d89f7011e04640b5819923864f2a046c43b02ce0dd49d392a70bee05444a0808d12b2251617292ad05fd25061ba808d227a059a49fc7710ead0dd6953815106ea17e442d4375811a059c95385f90bee0dd49e68119087629bc8a043758bf217dc08c8c6482cf023495385fb02a2059c1ba893f12960c9421d834f876245448538619264611b423481e7069e038464e493f82ce0dd449f808c86eb4a9c2fd85f902a202344a0811924be26620b3d2a70bf6054404681670bee251408c8d7682cf17ec21d816706ea24fc4a38a6f129524fe1d8939c86eb17e42fd89cd272e27420b3c5f70bf627ec53789f4811b4a9c2fc81510bee10ec046893f1306059c9d385f9129a0dd421d91510c0a254e16d865886eb17e4529843b144a429c1a2837514963bec78f8a3682cf29344a9808f2672059c516498394164e9c4c14a0b8bf217dc9cc8a52930717dc53f8a6f14f124fe04692a70bf217dc21d8a0b274e284a046c151254e17ec21d83250bee17e449f898b011a260a9f2c53b0d59293e52793a714f14f8e33686bca7c325244ba93ab12b54f7e28292a892af319c4ab517584421a5a1eac5b10b560f548ba49d993ae4e5c4ec53dd83c6319c56a53db85b60e029ecc77b23814d469a88658a3ff47fc32d53d786721ac29eac34522614f4e16d87d0a7a30b7406b53cf85ba19629e6c1e31c654f2e2bc8c2ca79306641bb44a585ba12929e3c19b112d0dd60cd90c704ba0dd29e2c9db15aa4eac5ff53c38d1a1ae29e0c68d0bb14efe34686b90c0a17ba9dec05301594eee17e82e515854ee617290f2a76f023c0f193b5a2a209a430282b10cb14ece51c86590bae088c21a53b183c60ec42d086610b02136c4bc93af8a0a2a8a5bfc2e516fd4eb6302934ea757078c63353a98cde445a9d3c3b1214e11b412f9322a74b141488852bb87424aea4e7c9cf271a27da8a0cd7717b144f6047913c98cb4cb45ee4a6f8b0e18542f7408da14e0ec48a8829508da4c8c047808d038a31941a74167a18e059c8a08a6ea6ab078c9aa53a3931e29ec52883b12743023c236539f80a6029a9c7c2e5271d4e7608c84e185fe1994270539b8c0a194a9ccca4d149e4e5e30a91509aef2a8c2828d76a72b0e8c2c95393893a194a9c8c33906e14e3e0ee82fca71b0ec426084e0a717130493453898a7615ba9c3c39b0932115a9c2c49d0c794e0e0fd827e8fbb1f7435e538185ca4dfe2638666a6fb2b341a28bf285af0b5c32d537b833624829bcc12300614dde0cd933ea6eb1a0c2a286b0a6c34d84018537381a60da29b8c19b10cd4dbe609936d8a4a30e29b0c39526c14dae2f085a2a6d3008c1ca9366a2d70f4c8b5536789e64d96081812ea6c735442eb43e781be0f9a404c05f10114d8609784f2a6bf4d140af935d805600b412b80d508b94d1606880d326890d9e153818f06cd4d6e08986caa6b300ac0af535786720c629aac2e506014d260149348a6a706641b9535185620dda9a7c685269b0d14357534b805a008c09a5349819e11729a3c3a308b94cf641a85f49cf30e8c99e41d983b239e29a2c257005e11729a1c3c725354d060c6810902b14cfe299856ea67b0e542d44e1586ae3852993cc4f23023092990c58925814b8e2c085db0b39386e0cd850d1c354a662a292988e0316041728700a5234a4460452cd8a321a72964c97f1c0e302a960c68f0b9d))))) (q (q (q (ReplayFast.packedGroup 6 0x5941e287df278a20e442081e31c0e27b2420ce0712e920e64f78971279a30b23efc3c51306054421d909914990f160b2808d08760f141d387df107221044ad8c0112b2381c3c2896492b702340b383a7078e2a04046816712b2256c08c895d232e2d1a4aec11924be386c55e495b9292257c4ae84b1056e4f0c302864c92b3491c92f8afc90731f7c1e283a702ca023421d8a03107230046328d7712b120e64f7897127422f4a3efc3c5072a280c41c446b8bbe193a1e2c165011a10ec1e2846b12fe1f7c6008e070fbe4f0c957897912b53826302864a950330244ed896b16b6281615b8a8092ff1f7c9e192af15d625e6633894b83ba16b2235c3c502ca023421d894b12f230046328d77140a25fc2358be69aef381c4b28cbf895e141c73c4c6598ca300660489db178225ac235c4af011e11aa4bcc94b078a0594964894b011a05941e28c010bfa319494d89792385327615b864c92f30464615897898cb491c8e14c018bfa3024605929b1856300a4a5c3c502ca21065fb89710232497c57543c5811a0f140a887df08b211c624e93c288b716242d643c582a202340b28e151082116424e90e90876116c1e2932108e1210670a85fd08764a6c22d83c508e311c48c08c6488e32fbc64e8c0288b74c9c60443c5a132309a0b2c08d078a13240a8847108b621040b286a3247a252a5ecc691259d2a060cd837693f71a8c01882f5259d05960b384f302264f840b288de90830f1423884c910820f444a54841899221044a5c6a30d1a372c9e183312561210604687df8bfa2f6222dc98302a225c44f78c3708b60e9c1e883cb17a62e8c256929488b705444b884c909e6044c22d8bd3011e05a222dc4c909e621040aa84510bfa116c6bb803088e302343ef894b08e225be30192a688e311c4953494b878a132427981130fbe220c496935511691f7e04683c502a210ec4b787df074e0f441ca83cb270e115c4a5849d12761e145c393210962440c5ef47df811a0f140a884c912de054c0aa843b09da280c9c387df13f62f9c6278a0512fe12bc04781431cf6382427f8e6a93f724e44fd850512ca12bc73c4a038d461be24bec3e9197d25be264843b12de17f454049598f0a2f9a4a5cbe5140625f44ac8bb488b70f442fe9140878b023421d894b078a116422d849d005e008c10293c326de426461289e518362f2c61381e3095e14ec7bb43c598020f141d3808d129610ec8ba9099184a279460d90a1173d45d61d38c3713de30b45d190a183c64daa600c6a321421a349e1849d08ba0e841d184f3180219f2850ce150876426448d4e1588764dba4a5c94b07a22f461ca845a929743a421d8bd11296116424e93c321323094613932118c9327629a92f2929717f44a58bd9a5362f624a5cbd10bfa252c6128c272536319660f8c2b8d02183c9f24bd18876304c5e88459093a4f0c9b64bd1982617f494d8bd117b31a346e586b906ba42825e8d29b186230dc61c854525e5059e70a8166949b279460d89cfa7562b824a6c3d109e617f49a4858d0746117408180d318ca05624a3c3d102d717f42d4408d811a29349a49361128e05ac5268a73087642645344947816e251c526894c928f293405b845b02d60234538845921c6116422d83a10746260c1ca849d21d210ec96084f309da044c28a894722e6273a52dc5350d612936046815102d61a8c21d80b712e61a9c2fb889d27c213244fdc901193a220a4f6cc6712b5260e61689ef03c6319c57549738bf64a9a4b7cbd312e232744f7495989564a524abc63d0cb105ae046816b12ab144c2bb416b82d6023405b845908b6008c1d0839509da1454017849d144a4e4c2fd820501aa0e8c87492c10432438c52d845901aa116c01782510742034c21d8369066e0b8c4b7895712aa25648b98a4c92af160c4b98957272e0c048b981e313c5255e2c1895726ce25de342938092e74e144c1496f985625bc5379173183125be60e8c4123fe2bda0b5c96f016e05aa4b7c08d02a213249b480b7270e115c24e896f0d1e175c8ba865892df023426480b7270e05449b48457093a28944fd93930bf610ec264815112e625bc4ac9397113525be2c184c902a22f644b78977214e0b8c11d91af066d25be5e8896f276e454430a89ec92df29bc4b74bd194de2f425ecc98303c60c042d082e5262e2b2c4268ac093f7145434e883f086d25de2c184c922a20c0430a81e3110125ce4bb8a6f17b225ca4bbc9fb12ed25564aa8a76a747078c4154c2b985e29bc615536794de2ba2540c3d10b622a049b353618af202dc22d802f005a008c1d0839526c24e6e0b684f2a733088c2eb538583c60c029abc53525c94d46028924181e602928ffc4c724f945062c685a898cb45ac0188395090205c42794301860231942d04bd997b232744fa49fb97ba32744fd513d875a4a72856c05907b9416e089925e9ed716340f885aa9da717dc73b41f38b1a07cc2d54e798a7615b26bbc05109013276047846d02d231961d3811309e5300608991769503132453fc05b00ae13ca53dd3dd13b529c62fb8e7892a70d141b8408d811a02de3518cf8811b02344a980b694b70c8c16d823094b330044a189de944b17dc32940b7811a116406a90e301a6116c1b4849d21d20e5401780b7087642b412883370cde28942bc819926a22d4c2928b5e944b) (ReplayFast.packedGroup 6 0x2b5656a917516ca4f545704ad597de2d6c9ab8ad4982f2f145f98c07181a304e21e928e97f30adc84f864b096243925e3c2b70c952d561d384da88db305c3469117182e11b4492815116a92ef61e785ac96ab280c0b28b5511f647fc48a4b5593aa2ef45aa8bf917d20adc21e83710672372c575c5310a4111b660b92a90a0a280c0b285f702a22bac5e38bf705ca0bf40ee85b1074e11b469f891488db27545f49181087a097c2364bf7959e2a042618ada978f2ef45639255178d2bae5fb8aeb182649566338d3f03ba0e9c2d850fb805e43ea60bc15102ca280c99d925917ae495448a4bd797ae47fc60b533d898642a447d525997d249645de533b97ee304c61c925589864952993c1dd04d143d687a8c64a62f03242af53078936115a974c5310ad94b5e30286b8948f291c4148a60a59318ac32952b1a7b2179a94ac2150ba92f264ad8bc89aef072c6bb525b8bee4c4292ac5450a3d491e1d590f092f316244bc521fa2ea426c529843d151147fe26190a8a3cb008401783daa32f013c1195181977a2fa45fb843d267945de5a183ab169d45d62619254a28316a4891c58d0b16319270dc3c125ae386c2d54e3f8bfa028471f510380be1e8a87dc02b09a6197a73dcbcd066d093601381db049a035a0ecc1d91cf6319287ac1f107a9386e0f88c6484074d2423c41f58b1616a20b2c20307a20f0c1eb816505de04ac185830d063e07d470d42039406080c0b2c1511406059487a88969ac31a341ab8afd2202128c6b050f59122225484c843d113942ce22c8471893611c2849c5870c0e17c24acc5d50b9e085c31c420385de04ac18584f3061a0c7c26584cd040642cc061930712b1422e285888e9eef14ec2998a6c9cf703341284bd594c6292c8548a7292b302a40ba416582a225641eb83c307a21a8c0b292670d1a1a9c2d292a912e219f4275865f05ee2f548698c65218a4f0c06692d70c6d386e5ea930718cb05340184bd582ea49440a680c300612f3617a82f7006125660a88bd50a6243343c98bcd0cbe358427981290246126c24f90d312b20e925e6ca0302ca2f5433b8bcd032e0d5c2ac92a90192139c0de81750152014c2d64bd582ca1a8c9338bd509e6044c09181290d1a372c9e1865f06ba31948bb867c9c2b0d5c1c14e078962427a5eac16517aa1a8c933866d15fa4f8c19c8e0723e2235a703d1f110f63a8448e4c01a3e222b25f2c53321612f560a88bd517ca13cc0898a03180135de14e8250980314c492f8c009ac306442ac4c0195d62b6c3818ac697cb2f540b28bcd06ae2f925eac165180213cc08986a324ce372c19c835724be2f52632c58b0b12434c31b4c0182ca4f8c0b2866d15fa2f9633b83390d46499c4bc8bd595da267c7508aa897a70aa435d4bcd8cda06442ac8ba589461aea5c5c33721f619f257ec3570d792a0656d90a9158d05960a8816493df182434286ac92bb0f4441cc39508ad05962ab8164905310f48b9465f8d460bd42c6867c82cb197c41c8165123e20a44ae83cb07a214cc263850b21622e2a4aec3cb0a162eda414c3d115020f2c1e886a317ce499c4f7882882cb059448f895d1276141427684bf0a6642c4482495d928e2574540d099087a24124bfc21d0d2d25766278be7108312bc414416582ca43d2414c5330ad9197e420883912ba251c32f83cb105214ec341850b0d5a18245d0482990520f2c73c894d895e12ac5d0482987ae0f2c1e183d10d462f344148b830c1212c429d850b2126422c31984e50b121a3c4a689fa8cbf14d48b9843d12fe197c1e583d10a162e224bfc535129e25fc537c609267525fe1e88be10d06131c35685010c0a0f94990495d90820f2c1e88839128e25fc6128bcb173e12bc29d895c92ff0f2c1d3853512fe27bc2378571011606640ba81131ac2147a4f7c4af09562ed24bfc3cb07a22f945c384b112bb142c2b6495b8b0e18548f291229083210441c894712b625744bf89ed8c12260e29d933a92ff2f2c257853b25e615b49d78c1e92bb309429d894f184216242d6938f15c5256e0b285fd08fe028429d879312b9210642088388cbf1824356865f0a3d210629a851f097e199442048398d4620e461c8c1712b60e9c1e883cb17ae2e9421e8469095a499c61d495b907230e460b8165098e256c8548bd692eb0b8c17e4839907224524b8c66d09ca1a524aec5a912b319dc2c6858b26f213ca41cc95d12b2251c4b283d117aa20e421e8a6f267230ca4aec959128e05944ad895d12cb18244afc5452675257698c8bd492b717f423f81710bfa4ba24acc9491825253617b867c92931514263851e928f1a8c93348358baa17442aec4a107e905962ae82fb02c914969a78acc878b17f49a14165878a05448748165011a10ec41a8459093a4c84292917314de308456f86090d0a4f92292c525251e42646114525a13230a21e2c08d02a205941e2843b2672149461d928f186914965378525243e304434285450d59210692d84f28a4b2bb42928ada906b251c33b894c878b054421d8839078a2d845b785258c1220d42f743c58876054441c928f21d20f1461a85890d1e4c842ea849d055a18e21e2c525078920e660a8c3b16da444c57647df8bfa4a6a292c3450a4a2b6a32ec5fd07a24a6a1e2c6090bde197435741658fbe0f140b293c51072210470389489083)) (q (ReplayFast.packedGroup 6 0x1fba4dcd2cb046526d68988930819f2fe4067483d8a3e199417e450d86460e0a067c0cf13724a9c2fc81650a1a26d441e8885125e078c63388b6907b290c43f88ed096220f2521ca431563178425886490c0a4f0c28592e8948721d40f18a230bc23822511cc67114d26d628689b9254e17e40b28a2316e626d49d58ab09447143406781651446236a520c5e11285288e43981e305fa198c172859f0bc22a82286c0cf13724a9c2fc81650a1a288c44f4a2d948215ba511c899111a4504436450d8a1a0bbc4c5c12b237114360a880cf13724a9c2fc8165145a288c449898b14fa290c2868a6a931722648a089810bc2262a8a0ce090bc2223a4c5c98f13024a7c4c54e09856e3a8419c8e09220128b6067868d0642146434c4a23944628c45168a271c4228ca3f7c5830be1033e067816502a247c448b88ad14ca319a067c14902a226e487a87ef0662033c8a050f581aa455a3f7cad502a21fbc4dc92a7255214542fc8bd9226a0ce487a5135a202128c6e550f5a3e228a44c38ea114d51fbe3c985330fdd34de31783f12582175c2c78591044a434c1e4843497b31a8c0a481511a6e053495385f9226a43d41dc83c909a62f628b9c5f900d201b406192e105c208ca87ac14921ea035a8abc35d228315646e540cf85ee0bd423880cf07720f2486940cf819e19e433d847b01422f341f683a4a26b156431b93c2a24714c42b74d378d1a34da87ac09d08f534de69b93c31c7f126c2ac4e1b8a0e43ba69bc49d25761172643c06f190d32fe01784d298f70d7488082a90ba52f064ec84da9717078c17e49b982ca26e449689b915aa05945c5926302a2245a55ec5dd237d26e656a89b9113a220c9d588b493732b545e0816513722af45c583ad182e20ac0f1815110f5305e0a88894957b05945e08ad51372223c0a88ab7275626f24dcc9b9171612ac1d6843d08d129062988c7b1b9526e693189b8946f2af44e093ab148126e64dc8ab3275628da286c50d18270ebc69f4c01875e28da5fcc1511ac12fae4fb82b716e12f065fc8bc115aa0594954851502a229544e98beb27562b325fccbc115aa0594954850502a2246c5f3ca4911f2245c9918a6583c621ea524ca65271629225f2c1e326452f0656a816517824aa428a890f24c623da5eac2e51793131c8cf4bc1a55214145c58bc11a7e0ec44964bc19716130c5f24b8b91fa224443b93ab11512b561909272950f346c1fe4a7387624a7230cc1130a0a1372280c6a3171511be28588e682cb05440b2419d8a1223aa0b2ca030d46499c0b28619033a14045438a7314c6292c52b8a75098635844c48a2b056e11ba543cd6115aa29444c78a8714622efe2578c9d0c0a4aa49e1850525d12b563468ad51492261c5358a29095e327430286072786299c3ffc5890ffd2b569318890948f181429893c29427128c2ac446f88de42c24e6c10d028920f615b883c929b0c7c939483d993a0dc430283392201208e3028c9c901f017c41146198c320674280889c8c3318640ce850111291866501861902ca06742808a5709862f5230cca03033a0594280921f148d140617785008c2f126c22c4501864244d2236c1ff0b5906760a8819c83eb00840158134833b067488c81f502ca11b428086a30c2e47c45f74617a3e2309c9338cbf184914060fa8165033a11b428091f117e614ec88b894f0d1e2fb2280c6a323fe499c28384c1123e1a0c29d86ad0a02253c302860907ca4c84610453f8d0614ec4e64525864645b20fac165033a11b488c8a0303ea2f9c5e09175179507d6501933903e9148698886170d2d07d629081f5179e4ea45e441f5898607d45094521978a07d45dd41d98c123d520cec151033a280c23692a90a0a07648f888d711f2247443d84af056e15b4237c3710a620ce46e541d983b217dc0ce816508da05248f892c90ab24a9460082e5120e34dc48c434b8a324aa215cc43d215214843308531277d076648d91f108d906760a8846d02ca2b544a381d90b662fe40ce8203a3e2247a0cec5951c3614940ce860922ae11bc1ff820313622a9c5a7880f0d0a27bc25786af0a8214fc324864d06960ae49584203a69e26741018ac488df182430c89b116862d3c8bb850d096211bc26d864d0cc209742f84619a69e267456282b7129a19320cecae313ce20f45b382e5033a319a292cbf103bf2d4c304852483b3251c56a846d02ca07640ef8c170c32130c5df91ff17c52efe60982e5177d304e93e8bbf9602304c56541df82ca077a5adcc2115be2d8c3fbc609269d18665e78c29184627a45b484af0c0e3272101c4af193907d68b9853522ea10f44a78bbe83b3251c56a846d0bfa38fc0a48203078e07d42d481d90cf2448c19b80cd06d1080e0b28e3f04060e9c30c83c1029a05242fe8b5b0cf22f342d5938f0fed2d6e2fe8e3f03b20cdc1b480cd21e9186630c8b5b098634fc2868ac125fa2eca5adcc0716be277c6068b5b1731186629a9175129e3014569934f16b1080e71f85fd0406450230bc05b0b120f6c1c9821d0ba9077e70d918103be0b949ea8d3716c5077e56f853b129d06769a792e521e64a2c0ef86190c2e15040ce52558cde1a5a8c0cbed16a64df49274e1ba2e645d429a843d169a4b945614ad595aa11b25fcc68f0b1217f471f8e1b0b512d6e2ef8bf895ab059456a91f1184d) (q (ReplayFast.packedGroup 6 0xc064ce8ae303c6182418042039012283c26082029013033c3518cf90fda13043518cf909ba044c8dc8a6b0fee29b23f6cb6916ce2d944d886091316178434a85171685077e3518cf902a22fc45f981df17dd1f363e68a7a8fd72fbc4e98bbb171a078c1d6882a8f8b0ec43e2466586ba18b435d42fb875e177494e40298d1a00a433282fa8faf45dc4cd46658cca131c06785d91782243a332c4c7019e1a8c35386030bb21f3426d881b0a3e14c433247cd8a3e14c433290a9104d0bee01481510f9a0bec4e9938b13910bee4e781e305f6033c2c192a90b42145c4748be7075a2eea3e6c15115aa1f1e5248a548f8b0ebc5c14665a2aa1ae2014c68d0051134e2c1879480530544067814d09a61f143e68151019e053435186a700520524408867d06ba15fc33284c70fae45dc3e347d78d46033c0a68151005219f40a4881106ba131c4048a290b26008428f85230a6210ec77d83df17b1199617d81e30b420e9c17e91730cca2f6421d85228f9b1f140a880cf029a1a8c67c80290cfa15fc52687cd133a4b7c4e947cd92864aa428b88e90bc246ba3e2c151019e053434687c509a706c41ab8385066e0a74128802f09a620423e2c7d70f9a0544067814d0d4633e40a48029102219f41ae87eb131e26143e28991101228a44c685db253a1fb484d47eb819e05340a8802910220d7419c86a30cfa052467c87eb1462297c2638d3f0a461fb61d3843b17b11fae034806f0fda20ec3f58d3e9463052435180cf02a220245148ea1146234dc5174a29819e05242c88c65014228a42a79143268e05d402c8bd894531ae42bc862f22851f3606787cd03620d5c407c31d07051f3634680cf02a2053401487cc901331ac1d18bd88f9b033c05b8c7b17ee009c034806f04a20cdc19c883b00be203c3e68ea1101120ee28b84368faf0544067814d0d461f5c52a8cf90d1a130453580291076261c51482b709b60ddc1d781990afa145c51d47d782a2033c0a6868d0fae00a441dc3571023140435d47d782a21a3405b8bfb004e03343eb8811107609445fc4d378bb6181c4c54bfb819e05340a8802917ef1a8c33e814902a2033c63d91b9024e05b42bc857d0a9e145c9a38cdd17b100a60a486a30cda134c0148c6b07422f645e9c35d17a60cda5ecc47b02de02742bc854f01ad2f5e8f18370971329ec52e4b8585c62e2a5b6c677099620d25b0c58f241918660f18618958f164494a4a81877e13ca53ac11314e929de29892d694eb0e9c27a4a6f83de07f40184a6382da0c2a52bc36914970abc15585d6945717e42404a11a3c212d24f9c5f90be927860b8847a93174974325825b0fdd1eb614487ac929f03b4322828f226d210e260858322ed186641584d9060517d631286528a87180c35341e587620ebc5c4416587620ebc5c240cf83ca033c0b2892083cb07940678924860309a48a8420386420c2c30c869883cb033c0a881e51ac2080c4a789490b06298c4f08adb03c61a0c1728667060213045f4420382a207946b080cf05de0c7c185816d07060ce449493751229079606781e5040605442c18843129e150c4f09113133d150e067815103ca150c2c182031086253c4c581e30bea319c98c8ac693172844531494f931627ca2a1c0cf03ca080c0a886a319f2253c2a18a6f0bea25944c54a11a22628424c5caef275629da4a7cb6f16c22db4554854513dd210e5b78b61145625dc55445f594c64eac56d41e585de262c067815103ca2364101891517ee17d48898bd68beb444c5fd41e58d4633e410180cf11b207942a1c9f3133e1fdc4f841e5819e054410186a319f2236452b85d30476117c2c18161149617d43f7894f20f618243068263227e05ec42181e501ba35542a14a578d4633e419c8a4b9d42253e61d8aed22263052101c1510292253c19c80cf040621f452b8a4b03c6319c17e86651501292e53182b91495295e3518cf914ae3a84537caed275629d252bc58315522d845ea8a2a93131454954420382a205244a783311316080a4a7cdcb226a1562101c0cf15aa080c4a780cf02a21a340b289d5267a2f9a4a7c0cf0b06054456a8203129e1a8c3538cf914ad253e4a7898894af033c0a8814921ea45cc1a58a5724e605345ec91351a6e0ce45378ea1124d29be5b685db16d5295e4a18a2b1c1229d2101c20314ad27562828694929f27844cf84c322ed080e4ea93ab159d033e0b280cf02a247c448b40cf8406253c067815114dd0c061729177097e0c02537ca6f23e24502537d1f10d0614ec5379175235f279c9d58ae2a2832b849d589e4819f253c0678151228224ea8c0d339184545062c19141098e46028a0d14113d1460645c917785ca467a572cae525be2fca7bbc533123d299e0f1878c929f080c0679177230205447bb889d23e2253c99c8a66a303080c177831f061605b48d78382a2ef033c4508203019e0bbc18f830b02a2044c09591f123862fca8bac32305b64f5c1c051578a0e4e2a537c9ef14dd45060f18c6715c9080e8f88202905304ac18542038406033c0a8891f0a764b94456420391be4504067820311c620a4469514182a2235a5fcc33706723a825b9c3210d3109a621d82b704d2022c41583a708f529be34186ad0c122b82101c20302a21a8c67c8a6f23e22472537c53b23e229bc48d4203819e05441014a438c12) (ReplayFast.packedGroup 6 0x18f251bc685231928c619f83728caf195c22c4a29867e2a3a513c03700e90436086867c93df41fc83c909093d3102c2128da893b7048401842f385e20bcc01849d5818e032431e49d39afa13fc6e749c58a7627124e8c33f0d61273e8518031024613ba4e4c33b119d27162a28be8936314ec2a2891488df141c2374985960a0d245524977820a041c33e4827867e3912408c4ad0c9d0d4e1a98cf28c3300a428289c50c311f5e24f84368f9b3c0c48746198052141406786190bf215f42bb815102de113623e8d4d089a433a30cc0290a0a033c30c87cd13a9186630c80291392273c3eb89db102214244e047d78b0605443eb89d1130a277c4cd897713a51f5e0678efb0a621f5c91989e713d227bc4ce47d793be27744f7899a8c3300a428287d7139e272401488270c323c0c408c0cf1df614c40a888112466293230cc8271362054430c8a270a1225245224a278a1228ea4d8c0cf10363bec0d4853102a205bc2b0849b08f60e9c9d1923314d6283c4f78a6c904f26c45c48a2714be29844138a38944f4eac45549b19712033c40d8efb035205440b78561093611ec1d393a31361283633d84ec939f4f7c01449c98052273c28289c893cb05242b049d18a1221d24e7c0290a0a1a345b949c9819e15f417780cf035205b41868151139203542b0857693930da42e9d11f0ba5271687e80ce93230ddc41dc1990af9204653489491511202606380c506d11fae0d485788f9b19b4277816d0af900a601487cd0faf033c2be816d26491f36067851300511f1e1c983f88f8b08dc91a82308a470c748b6450d85420da2188d2a50c4a2c442a7865906ba4f42101ca6f061100a610180288603160c8cf42038406033c35186a70c0620442868301019e19bc10185d902a2148c188880913b234fa188c203019e0c04286852302a219bc2ec82ef138a0c42291c0cf0cde17640a887eb1292277c9d58ad88a1b143410180cf02a219bc1988dcb0a62130428f85d90f8a136a286c0cf060219bc35186a70406180c2ec81510fd6131c06781510fd619bc3e643018406033c35186a70c06204417782030a1a033c101866f0bb20c040a882ef0a460c4426184db07623002291c20306020bbc17181510fae0c42180c2ef019e0c04286ca5127162972180c1510cde176417782e306021f1c26183310a46372a180c583141a2f2452a42038602033c177866f0bb22e2426082028603033c18081b106621432180c0cf016e0bbc33782e3107626440a883010bb227444e2cb85144d0c064e48a6d060227124c8c0cf016e0bbc17181512782273c4f28991144f130c2c18d3f075e45dc4cb4991932238844c049e59716274626185831826467c50449cf938a272642188ac938b29ac7108a3a9077033c05b82ef0cde20ea4d8ca5f144e28343fb8a608faf160c3eb8b8b144e28348898a60907720ec43c498f8c0e3d4a41dc6950a2e224c4ad8a411075256e9d58ab48faf131c3eb898490774eac56b48278bc218244c5420389b60ebc51b41df8a6215da014c02903be033c35186a70c06080c408c1b10a49080e0a882031022252449d481197964e2c5f7480997de1f1e3e290ee8407054410183111292131c4048a4f13a2294c9d58aca8623160c188881109821a0c3e3879524d22b12408c0cf16a6295456687eb10224b92188cbcf13d22fcc5f28a6c8407054406783111292241c260868309b6080c1d88ac48407080c1a284db0d6220443e24203969e080c991431182a20c442638809149e2412408c5311df520268548bc486232f3c9c58bf283bf00a40ef420383ba080a180c3010c2a18241348c2086033bec40d818b0ac2127c251849b0906145c1ff845f0ac60c04843908f20fa03b41c884b5088a1d743b243018a2e3bec40d818b035e158406a84a305c23fca134c68f0bb1077e06781df04d206c440d8301121e304c4784301819e077c13481b110361a8c67c83011012130c88b868f06222ec44af480992ca2442180c3010986202471088f486032e6460688110bc21a3c52c830114c109a60ef8269019e20ec413894918262eda41dc949181520265dc8311875e136a134c6a3019e33e40ef880904d2256c33f89490621209e26188268623130c2c18b8110762c0477d881b0a620664281831106e5256e35180cf19f2077c13488090bb2252441dcc13177109a640480cf1c4209a43478965110e34dc5d98b7b10360adc9e442699012033c2ec89651c4227142618e2104d2209e77d85238a62147a134c4c316961374291811304d207740f1830d148920263518cf910122524606481193be34dc603480992ca277c5af84c70a4609a40ee81e314c2080e190830883bf1a8c0678cf903be06c40a891170cfe1a3c40d8203173e309c6128c1f0bc20fa42c0932a8407080c4048c2105f62e82404c8091022278c4de85db253d206e28b857c9023182469b898b0bc20c8c85f8b9c901327a469b91808407080c4e947ed81921582180c31f0d2d080e5f88d3726722fb20efc6a319f205440ef868f04060c046138ae1184a4c7c60f430184060c044ce89e913ce4c7c4f143018602256c69b8c2886032d6c611420396ce2d944d88d3716c5077e06786a302a233e43f681df13ca309c5708c25068a3a820efc583019e1a8c67c81510fda077c1018ae506024eac9a7860913cd)))) (q (q (ReplayFast.packedGroup 6 0x20a9c0c40d0802371a9bec021005e0f7a9bccdd5082641ca9b7c51109dd482e212841f1d6d3a3e12f825d1d1d362619092708bd700d42f5919f0efa1b726afc1dd04f93576209920a9ab735746c48d5b04b6357a6c4c25d04be36229b6c5890d1e17544bf9310a6d708ac2d55369844a1752999c66f26654d9e12d8deaa6c337942cd8df09b2b13ac1ef4d87a22a0f826aecd5d1b0e09846ca43d58bfa0f529acc02f005a0be29abc02d099e441e883852ea6ab4d541258e7aa6ab05540185349866a19f2174c1f704fd0456174811505fd4d0e07a9234a67b2224455811910a54cee29590c48cc7198c17e532b8bde248a993c2d50fa14c860e192b185162c3a94ac0e7179d3dde2318d168807011420149b193623ddc4944b2581da2c92947c68506921aba773cf911dce0c547ff5225830a489270ac31d27b52e361ab91351b962e348804c7b8646436a5c6cb8d1c292fbe3038c7b251d17be93992b1124e4a544908321115e225c2f785e111d62ddc34589090982134c49245ef8bde4a9c49288c524e60c8444b933911b222bc95485ef252a24843488c6703ba2fbc30286bb0d72065c1b080d505420aac11985d10bae163c21783f497df250c43e833b06e20ac45f743a18742149c22e52e992ee00c2970d2d90a5d17be9399295124217bc300887d0642225c0f18c67115d17be94a892111f617bc48492df876213049ef84da8bdf4b7c264891511f64a544908691124a160c21e85ef0c0a1ae42988702a5bf4b7c1d392b1124e4a544908b7711d6178494a8921253a249265cc02119714b7e27692b1252a248447d89270a2a23ac1d692d78bc212b483252d181ca04ea958c925252a248493985f50bf217ec47d92b111d60eb443e83212746225a958c5f50bf223ec9548505252a248434891152716242294ad2950b1217f42d483d1078a0d2a94ad2b1252a2edc49388fb0b124aa43ff8b770a0a181448484c10c9a161443e84db074e119c99385aca5632edc49388fb0b1223ac256928b10fa1ffc99c8605193a236294ac589176e249c94a88d90d22445a94ac2b710fa4a2e0fd85ff0b551ffe3ff93c2a4b30f442764b8989462e224c7c5df131d488e35384770bfe49426bcc06100c6019c6bc508781ca191c843521f8ad2068a906c06101ca0a2454e4c6386de0a3463151ef805e009c0108e7a967f2cfc09d4b6580922d928f1ca41072a02625e0c05909d916162ff8bc08753098400c80090e3e4774366882f03d616141d4859ca35f17f42d84d579ff216e47c14b7b852e083a586c5b91aad2ab65bd8b0d06922ab23e9c4950fa5467e06d8074a32b05ec07586f4a31b18cc31b84a30d79462e1548256a3030eb42ce51778a261a5238bc03f04c21c5c417473783461c3c39b5175805604ba8b9d24d049d457e763840d1d79456624d92c2a2ab146c0ac4b3f967e0af28a6c31f0d39451e2dc86cea2830a5c3c05113806a01d284dc01f2135441e0c88156a1fb06548d550f58e721ef2592c28f164942a6289857c905b0a44416509b805a0f72847c02f005a0be4635508785120b0a83ec04f010610c42be474f8e9e1ba27f9c8970a76228265ec0eb19793efe02581349f5703d40de4fa589320e6c1fe4f538b6e4b44393877d0bc9355e6ab83eb0026006462c4f4d91c624a40cd886a99d710246754d65872a4c1a311c4970c4520b64168d649e0717ec13f4e31890a12da717c05b0409358619081ff1a9b49541844cf3895a192266bc189198b03d40db4be997d246c263dc4610c912fa619c8be89873428c2764c2784763312609d339064626dc1184bef8b062fbc2cf4c01a55214145164bfb8b7a16dc80846d781da1b5a57fc06115fd2fe607682bf096e1db439d4bf788c242da3dac2a501ad1ea62b3817d108d1e8e084879a88070e34201879d89b20eca3ccc05f0f463e943ce85050d16017c3cc87a305ca14543d484c105fa136c33383a703ba15fc2cc85ad0f691f0607280748f63038c39f803726511e4e3e087b10a761e4a5f9c973019d2fc6175833b06312fbe3f781dd047609fa5f4c2b10701212e147884a97cf1a7c9334be58bfe38ba2d7c5fd0b5d2f660cb8cd6905f037c41741f38bfe07ca524c6a314910826032820887cf019c1f3420d851608325e9c06323151ffe34787fe979f106401d8074809b01348844bcb85aa07dc11c4bc98b1e0fd25e2c68d0d720abc6e54bc183f64c425ddc04b01052ee634886310d752ede2fb85f4976701641ed4bb18aa215e25cfcbd3021e05621adc1b306b52e76315914c971b0e045c4c2a324750d6e1ad835901ad2e162a585788a6b14d48834b8381a2034c31c4b81987214cc6134b69859a18a432c4b6783f646542d54b6581de02a25b1c58b078616a25adc1b122d92d4e2d885ab0b160f6a5a7c5c90cf92c060d8817495cb0cfc4514acb818e3efa552c18502bd2a3e02c81349513163452f4a7b895639e2394d1590e51195e32b809894db0f442404a6b84b60dc2534c3c3099613ca52fc5f70b5529769ac824e94b3275432c49a7934e3eac71882611e99264e1a2833f132529568f786a68fcb01043f24a5385de0c2a528c18f02bd17ce2f981751492040c8a380590132293e1ca8030949b0a9c12b42458bda0912524c02f00561a840af915f01a6290691180988fdb03143f64a3b855e) (q (ReplayFast.packedGroup 6 0x37a29fec2211bd90b0e32182c299b337e46a88df0991301bc06b921505560a846f48de71bd6021c0e38c8901ca336496945418532120c24f84990c4237ec6fb8df5084a039c5ba854109754fb60738afea6cf172c9b0c4a107f93f2607c8c8a888f12141c7844698bf128431b422384464f9c6f547338e6624fe1128dec8e6737f407a8de7127e1ccc6fc8a8d18be37cc2178fc921b248d46f48023006637949b081c726cd317e3998df918be37ec5468df1127e379c6fe80f50b7210141c6849307d61d5c8de91530ece473c6f482a927fa3784645849d1bee37d49f68deb01da503e3238e30a7fb1ccc6fc8c5f12891cce6fb93fd127e03d403493f31be612847e48de90e66035c645818b1bc213e46fd4733927e379c6fe82a31bd603b432393d1038e0a446f88de526c2011c12d93e30e6607aa9b3d2c70b66473c38f86cd1bda07ac1169366927f24fc9feca8d1bf2013c07a8083085a3d4e9f98df2927f37f46f38dff1be24ff449f8df908364f447a9493f9bfe4ff46f88dfd1bce24fc7a984171bed24fe6fe80f5246a10bc6fb893f1be54ff66fe864327dd3d4e6f293611ea54fc61ff841f07ee0e4c6f84fc9894203d403482a901ae322c0c58de11bf613e46fc842f21b2008c2ae4c898b7216dc6f98c891bfd31561528de9010e0a7c6f582ad1bfe018c14380d501a203b424586450dea1d1430e86210bda1aa43558df51bf614ac2b045e58c8a3f2215fc0870b9637cc0338dfd01b2032406280c7057e356407a94031bee378c6f584870c8e0a2412d93fd226d0afe2e58df31bfa036401c841300ea1b6c2f287391bd60a2412d82bf0c8e37da2f2cdf70bca121c2458df30b9637fa2f2c0f91bc637dc06c80c9018a00e40438c730bca37cc20693f50db21c3c62a80bd05260a546f78dff0b8617240868de109fe37ec35b87410abe0db4682c563034904360a1810b0219315662a93f08bcb03e46f18df7019200e46fe842527ea16cc0ee86d30db61b748be87710eda50346f385cb1bfe37f421286410bca34149b08d511bf150360e28291161d1f8e3f18074a8170de43a04c798512096c59f8c790485502627f873aa30f12248c3540780f63562a02cded043a3792a01c06901ee035aa00c17b051a1e029ffc0870526470257bc0b5017e121c2428489091637cc6fa8dfb1bfe3e945c48af71bd54826635920898bf01a407a8a8d031615d46f88fab27fe37cc6fb838d090e10046fe893f0946035c14382a9055a37a462f8de6a7ff10bc99c8cd4a7fb05dc0bc91ab1bc14fee2dc8dfca7f306049f853f7891637fa9fac0e700e924fe9f98df9151a37c41c68dff001219046f58229127d4fce27d93f1a3da37829f7cdeb27db08b46f653eb81da191c25d53e98b722c3a9f3c0091bf94f962068409080235646fc8a8d1be11e9e154849d0f4e115c017825712e609429f1c25b057d24fe2da8df126c210148fd893f0bc90e8624d83a0a65f021c99753e1a3ce37a23e9c0ed053210343e952818a5643a266cc5b7239e1c9c3a28cd90bda4a046fa4cd999b24f762458df6a7b3190c2db93d7010e00446f48cb706660a9c12c8252a7af0a2c0328c59226e07040e3825921f237a29e8c22b1bd94a066fb80091be643a49e892811bdd4f460c1852b1bf54a062958dfb030246b46f04ed1800600449404af78b66062c24f806f0b96379c6fe828b1da2035c6fb80f51ab210945ba8df515ee2a7a5bac089090a01da57bcdfd01ea35642e58de70b66062c63993d11bde2bdc6f08b75062a37c45bd87e31a894f4607a849f0d6e110c5ba84389da337f42e58de7051616cc15486311bd2021c0e391cf18b21c9c3b68ed1256737dc91ec485225f2a7c6fa4ed18316127c1ff855f0ac637dc3238485097a37d4702c45f270d2dd61c9930718e648f257bc1432566042c68f4783a25e378239dc1431bc114f6354855e80131cec42585b508161914243800907d62bdc3ab40098026191414780ed0b6a102c243806700121d9c3c191c10976188429e8683068e1ac2004c0190012191414780ed0e760afc12c85b5081630fc68e8075161e35646f3821f1bca096c87b8de88e7716d4205828f0c8a03b424387350e621cec8de877f0eda47ec31086d709760e2c1c8853b08be37d49838dfa961737ac14780ed081a1f4c6f38b0b166f08746f64b0b9bd637f42da840d0c8a03b46f2803900ea2bee36d8af78ee217a2556c4871bed1cde375836f02f61cda555c09b02e90ba62fd82d505d12a665568b3d06762bea4d5caf716ea0cec59b49a5934a2aac1a48b0a934b0d1419f8a98932b2ab41a2833f1535264e4ca8993134a0cec4d549c995ca27244714b098c6a08e2572cae511712aa655483491611067e071819e9c03380412f825b1c093806700825d1da147d68fa8912a79b21e4427811910d920562e584a1055a20541fe53cba4623ada9e4d3c91d7e11946fb53c988ce11846fa53c581ce324c71841d5805e075452f83e0a77f0e348fd53bb890e15ac20484baa76f03fc5e953b58a9e344a9d9c05b07c147ce06d91f2a763118471885ed0eca1d742234e3188c238c29d7c0e70846324c25d53a9a3c212da90bc295242d4e9e0c7833695cb2b9445251f5a3ea228254bc33f068a2a5a9d1c10f02ad28a61a28a28a72f2b64591833b16bd4e4e07b9385809e) (ReplayFast.packedGroup 6 0x2c46f340b5868a1882058c10f0222508203bc53d1ab2082c2d980fd28563784016831500ee37bc6f680b1030205e46fd8de3093e0dec8f38de9239e45f4369943880ef50ac6f080fd062a37bc15f820b0b6602d46f680771bd60de46fb9417265e4f8203bc53d1ab202d410585b3057e00b4a0c87c109420fd41ff8ed100ed1f06a0c80b52856378407e83151bde50dc6ff453d81fa50ac6f087c10e0e082c05a942b1bc21ccc6f181791bee505c6398ded045a37ac6fe93d91bfe171c2e090fe816b02d46ac80fd2856378429e87c19bde0c54383c93f1bcd14f605a8d59090600940c9853d01ae0abc9ee8dfe8a7b020495940b58a7a02d4241802d287114f6038848301fa50ac6f080250da645f46fb848b09122bdc6ff8dfb0a7a379c18a87071bde37b4a0580fa8e0f082c2d980fd285637840128193062a473c6f792151bd1082e016820b07f91c1601d9417278a12dc6fa845f2571084636c807a841737dca0b942b1bc2018c241849f1bf6060415f84991bea02243c086d3005a13e41fc8df9085610bc6f88bcf1ab103f6a158de100c60afc01680fd0906127c24c84a11bf637d46fb8dff03020224a0b86f50eda13e46fc820b07f20ffc2158df11bfa1904718420b81fa127c6fd942b1bc2120c0c08df7282e0afc24c8df50112018c37a876d13461ddc2508dff0192007c2d983f1010635646fe84250c8212ec29d862081fb00b41fa83ff01fa435c36c87071ab2082c6f382111bd6506403d453d89164d9a108c21127ba4d9a105c7071ab203f486b86d90e0a454c1ff82bf0a7a082c6f580b504211c1e07e87070eda0ffc399842d085e378c6fb8df11bf215ac66c8f531bd608445fb93f684170ffc15f820b00e914f63e0820b800e082a07ec3ff28563784016819318e62f4c6f780fd016202fc0c081791bf6378c399810f022235646968de707fa14f468f922f0e8b32246ff453d842237ac15f802d032631cc1fe85b31a3e083c6ff87270c8a1db43a284bb0c42158c29e4d2d8556351a07ed42b1bc203f409f4bd3a856378407e817f027d0846a158de101fa2f4c151829f05420a746ff8de71bde37a46fe85b70422454c3828d2c97a750ac6f082bf01fa00940c980d72806036407c8df71ab2378c0bc813f17a6435c00186d900ea50fe2128dfc9a8f00940c980d7285637840168c73030205e46fd8de31a8e043ca1f5443a7fa379a9b3d3671bfd510606a8218a87f50841fe543d87fe01eaa1dc315041550e603d83ff07e950de9ec8dfc991332246fe54359bea16cc7d25431a82e37daa16c5b71bf950ae0c991aaa84317142e6867ca6cf00b49b342bfa8420afc6ff828f25690afea10828700560864a10802d003e009463982bf179a04445a742bf857e18bc143802b0326095c6f4829306d637ba15fd421050e0094015819301ae50ac12b8de9051237aca1682bf280950b616e8636a8570a1c0129421005a007c0158c73179a0444a14c219169f170c5a754219bce0a446f482971bde0a1c015833304ad506e0be91868a8316dc14c8b0f0e4e1db43a28540804f00ac0c9873b0b66009c10a8de6804f009ca0b81c103260a64a0d8087011237a46fa829d039612646f294031ab22c3c8be86d30275506e14c848b282e070462c4027804e06040bc817f1bf6378c6f7849f0fc11e2e2d985cb0f1637ca994c48b053647027a9cf53225f0ffc2b594171bfa191c70284bc99b3505c6fa93c9090a12d25fbc4a103260a8ca014b3f85161ccc6f180e9094205e4032842f167e16cc1fb919b19aa0e2c1c98df51bf637c492492310e8e42dc6fe4b3f851603a40e18b0f0e3e454c38a8b3f1bf6122495f8089225d2cfe2508a9f10620fd46fa8df107162fdc6fe4a9d81c601d2122c29504892a466fe8cc907360e4c6f88df708f64f2420b88e483272a746ac819307fe50ac5488df2953b064c6fb942b1be6034c211841919b106562178a9e832737dc0c984892851064e0ca8def0326065c6f08dfb153a13e46fc4a9da6523564a158df3085e2a4606980c5286106566fb941728364ca46ac9421030a378c59f8de700ca05dc14b8a9d0e1e2a446f081951bf615a4a1681a4a86710bca18c3f5285f008c041542d86de4fba548cb3f1bce37dca0b942102ee0a5c5485421a85637cc06980891bea0e6c0c681911bc237ec27c83f5085e37e2994cdf7282e2cfc6f394210006003c0c6818f1bc237bc9948d2ca84306146f18df7282e506c59f8de702ee508403b8dfb052e0a2c2b4807b0db21c3c1b881a4a83b1db425a541781ce03aca0b541b8b6650ac6f98df7283a35643998de3285a10b42178dfd1be237e42b5941b285637cc7d28df7167e379c032817701a237d49e4838f096a1d9c3b1874b0f022fdc148828b1bca37a46f581cb04d60942a16d42b1be6034c1fd541da83a2cfc6f38297031e37baa0dc089283550aea15818d1bc150ae27f9429832237eaa13c3fb1be550960168144a83b2cfc6f38177031a063ca0e5423a49a095aa10cb3f1bce05dc0ca81971bc2507e6578deea83b1e0c6f7541b9f4a37d2a08c4252821506607480e5282f378c3998d5885870a3c16154159bf235446f95413884a039ca08c48915fd2cfe0c7893f167e06146f152b5a7fa37aa59fd3fd01a237ac6ac8def06de0a340718b371bca2cfc12c825b256a))) (q (ReplayFast.packedGroup 6 0x17b43228b25048e187c1b6833f193637ba15ec0bb1ab200641ff82be854b05e46f14223841600640048de70516506401281930a7a315a105cdf7041637ec00c80091bce0a2ca0c80bb1ab250ac1118def037637cc037848b19e237fa105c4891bed06ee6fb80190012379c14580bb1ab25064206848727f61b3a004c019056202ec6ac8009055a37fc6fb81bb161637ca0ddc2bd00120ab46ff80191bee0aac6f782a51bd20a1ca0c80bb1ab237f4212820b042e37948cd81ba857b00241568dff003237dc322848b054a37a404382ab1bde0a1c036941901763564012819307fe082c6f281c927ce37cc6fe82bd1bf60b0c2d981431bc205fc62a42bd817635640308025030650443c080330ec61c1a105c08700c200e412d81c500ea1b4c36d8cf50e72480c1218733057a0cf430587808377072400c80bb1ab200241528de9055a37fc14380d500da00946fa85ed037635146f8805b00620e4c6f984130b6a085c5d740099bee01b400c82b1032637f406b82c5082237cc004820a858b02ec6ac8dfd003250640128193058a37cc2e5849f093237fc6fd8df5042a050c38c8358858b16cc24180bb1ab2109400c86472832064c0048dff094612746fd8df524261d5c8de87390ece4fac37f85631bc606f41b69087058a37a439dc25921ed1cce14493e28e3306046f04541807610649e240199bd600646fe421b83d61c6436d4019a88600640c985b70b7237fc6f980278546321a00cc0bb1ab2009c035806d00de3784a188de71be6104c10d87f9062a37bc6f682271bca00e403a86d3003215046ff421b9bda009c10d806f00da175c6f9806b1bc21506a058944843702ec6ac806d1bce01aca188def052e088a013c7331bfe02ec6ac81930e76009c6f385d70a82489c06b8de928620a8404391cf1bde34748be86d300f602ec6ac841f084e37c46fc883127ba21246fd40278e761ccc6ff81932442009c6f9821b1bca50c43c14027804a0fcc6fb87b50066009c86947b5817635646fb84250c822bec9fa473b8e76510a3c1c0bb1ab200e401281931a9237d424d94091bf51cee3998dff017635640c982990a82489c6f49431239e45f436987831be6125439d4783817635649f880bb280d150614c80bb1ab2120ca18873b1be6127c24c8df71bf637d4320842516ea15040c181c71bde37a419992370386379239dc4130d9d1cce05d8d5903260a8c6fb80d7282e120c250849d094637cc6fa8dfb242602243ab91bd22a6352401c8de50436379c42491cf1bde37a419992368e0f00c41c9839b1be237d420b8e308deb0a3c8e040bba7de02ec6fb453d862a1cea05dc707004a064c39d828b283237f43998de302f202ec6f9848708162c3205dc53d0e66378c0bc828b00ca37f4323941901761bd46fc842f247a268c39c87bd1bde37b49ec822b1bfe2cfc6f246f581761ccc6f18179051601946fe8647283201a421091871bf62a4404086f5091612146ff8df519e244bc6f790f50ed51bd614580651f8902ee1458dfd011202ec0088df50736126437a8df908424fac3b38d1d19322c3a37ac089032a37d229ec7331bc6064c2b185691bf614f40448df5093614ac2ac453d8e66378c0bc93d10e66378c2b58df90ad237ec2b194191bfa37940e1853d1be620c424f842f07ea14642f2c39d09e514f624385b925a5110e2438401191d082e6ff84a3041637ea208cdeb0c8e506425084991bfe37d410c81c903a237946418de886b310940308089051e120c2f28aff246200cc1c990d285874ff424f8deb07fa0e4c6f8803b073637d41618df908464f141a3c6471bf90b0e418943f1be23e9401d8df51bfa4ff46f58647278900668be9171082200648fd42bfa83231da111cde102fe1e0a0ddc19300da1ed46f486db0e721b4c3bf806101ae488415682ab1bd637fc6f794190c8612446aa82c3068e485a060c17d249101de6578de6804b00b403b8df3004a120c249848d0dea37ea012d43100ee37cca158de109f637e40608de70a7a37ec012822302f205fc6f18def0e6615d45fb8d591bfe06ec6fb87d31bd648ec1be92c4837715d406380d5088643141ac814f0375088e62880c11bce088c6f780771be64fec0608de72856378403182bf00564cbc62c8de903860ccc87c91e71bca48dc12c836d227237aa111c0771be650ac6f080c11bce0c541118c731bfe1f049fd82bf0182315c6f34c738182379c03b8df3057e16f462b8c518a7a37ec01680891bea112e24d844a844714f46fd802d01aa088c04486f59bea112e295845c844703046f3942b1bc2018c15f91c11a3a088c6ff82a918a237a2111c0771be60afc2de820e818314f46fd8223054a37a41568dff010e0afc14f8deb283250ac6f08063055637bc0bf86f50182112c3c0870901aa064c6398de306de05fc6828558889701dc6f9851b0a56112c6fa4c7384460a946f48087057e0a7c6f594192856378403182ab1bde05fc37a80c1055a37fc06a853d1bf601dc6f984fb1bf215d45e990c51bea146c22542238222043c0158c73191237dc1118d5900ee37cc9fe8b0a991350a46ff422380ee088c6f94bf789461adc2214bd389364cea49fd2a31c8d1f06016802b010e02246f48df5093a095c0aa845c8a7b01dc6f9820ba85613fc6f040fd853e0862058c6b70fd901de639820b00ee) (q (ReplayFast.packedGroup 6 0x20d25e9c60f0c912f3e30092a69787144c8db4bbd898231825d7c1f106f52dd61f4905c9697152c9e146c78bfe0b449c143a9961a26dc19b431387b20f7c02a847c83d3021403080db260904560e1806504c200fc042871f0752477436686c7062604540f4446f8c1e088a0cec46f033a2422425c4eb10952cfe02c8d94909321247008e02967303e40de4b37a6b2346a592c05909d643b409a4b0d85560862585c18f06d120b60e3882c95ff19bc34c4afb8a261a7257bc4af0c9d1b0619c86c095cb121c25b474f80820ecc3a78092870b0b3c1c245c98b922d3c88d82f8955b10c41ec41e583ca2e5c1d68bc295230b641c44a3b8d6e065c15784a30ac205441b549c982f206824d4c6510d4d17ae20f859b0bd52516348854f0c5e1ae21e3c3c7235d0b1624d82c48923055c0ae81910a5d00662488018909701649a583de9093022c7008ecf04c23b7a3fccd1b07e91f4e1558cfa8f83031c68047b5805600bc8f283d507bd1ea60818fbe8f17119c232903c8f072194486811911351d5e34886bc8e8b324435e473d9e02383412f8f0c8e670cec1a48b4a876f166c03c92f5076d1cbe20e87a919ca2a7238cc23f21251c1e59c8a3b066d1c1608181588deb014405346cfa4aa0c2a30fcd1b07f114f601782548823065c588437ba2d216b21bcc4af0c910b5e2fd82d6861b16b433c830c86b30f4c27943478b122ef219ec0f3046d0c5e3008284858b0e5422e42c3805a008c097407780ee3924711825b1c790af629d8c108553305429d8c28854b064471f42478322057a111c5db0c91082e24f81688327181c2ef864882d3065c2af413f855e48fa061c0e90de902fe57289c9068a0d2445d40bb862a1cfc8a28b7a816b012c687407780ee3ebc12f8f5e80ef098412e8f56804b03ac6844019871e4872009c055149d00462098eba801300446f393fd0176002400c40119bda00441488de9052e37bc1458deb06f2479a004c011001203e46f5828d1bde0a3c6ff942b1bc2004c6f993f309fe37e45fb8dfa802700441448de9051e37fc1458aaf1bcd004600480c30022004c57b922e802702ec009801981f60022009c011017e50ac6f0800901b202ec6ac93dd1bee37fc24480131bf6379c6f6940b283d004e5568df301763564244848b1bf637fc2e582c2802350ac6f080b5054a002405a82230da633d400880191bce01dc0098deb01b2031c05d8d59004a064c0b48de9027e50120b4d243035a479a09fc1c518f102d600880191bce01dc0098deb0012036405d8d5900c245e4019803b007204fc6f84077810e37a419991d880330044a158de10012036406380bb1ab200940c980191bca070c05a86d30db233d43878ded00ee37ac63c8de902d20db41bd8de302f2067c0b0924282d302ec6ac8193003237940e1800901b2031c00880b50da633d403b8deb18f24f8200cc0112856378405d8d5900320db405a86d904161c3c6f1817902d2067a05ac00901b202ec6ac86c90446000c05a420b86f637b200cc0771bd60044a158de1001202ec6ac8019016a06040bc8dfb1bc648bc11186d30dba45f43b6820b1be61f4c3a08dfe84170024a158de102f2378c91781811bf6032406180bb1ab2009410582471be20d1c382424780b60e4c01881c1161e16cc651420b801250ac6f081791bc648bc0c08dfb0176356420c8423041637c2111c009285637840bc8de3245e06046fd80d9017635645e7807b1be24f942118df3041720c46fc40b58012036406480bb1ab201843c091c122f21b4c68e800700f62c3c1ff83e90b66509a03bc0111bda0de40098019810e4f82009d42b1bc2002407c8de302f237dc06c80c901763564030878122f21b4c01d807b003237c42069414802350ac6f0800901b202ec6ac8def02fe01dc95a800901b202ec6ac942b1bc237bc0bf8077285637846f7817f01763564030800901b200443c086d3002637c405a8033007204fe6f281c90012031c06180bb1ab2009410c85b30062293c1c98df51be60c5c6fe40b5a85637846f7817f01763564030800901b200448bc40138176356401d80b4802337bca158de1000600440098de5016a1b4c8be943b166e379a05ac00901b202ec3648d5880270ac405d81dd046600246f7820b1bc648bc0438de9136e16cc05d8d590026003ca158de102fe002406c813b027e1b4c36d91710efe1ce43c58dff1bfa190c05a884a841702ec6ac80891bea000ca158de102fe002406c802503260dbc697813b02c21b4c36c81570f361cf438783251bf6069429d834c837715d45e9413f827e26a409d4019884601ea004c1bb1be6002400c849f27f237ea00cc1bb1be602ec6ac8009285637840bf8def0416064c03781811bf633c43a240099bee082c0dd8df3003200246f3828b01763564a0c82231be200ec20c8aff1da20224a1a4223848e37a410581bb1be601bc00c80091bce0a2c05d8d59283201840c98393044647040448df50932035c1548dff057a16cc76882bf87fe2a7a15ec0091bce50b43dc4223837637cc15e83f5057a37dc10581bb1be600640048de72832128424c8dff1bea191404483f90b66088c9eb8dee848f37dc10581bb1be600640048de7051602ec6ac941900c2064c04381c7265e492c8e085b30e5e1ddc61f92951be20e4c15e919b258e0fdc6fa8dff01aa) (ReplayFast.packedGroup 6 0x4e4c11850a381ee020a84ed3590ff109e69658279046527064e0885882cf152c0b34311a54a1544188505f81e602aa02fc05f2271203602f880c9c83017c7204eed80be417a268c05f09a1324602f8c909d9f017c7674df780be37da5c6c05f1719316602f8c589913017c64444a580be12921bdc05f06f51ed602f87b49cf7017c8a74b6180be2d821c2c05f0709004e02f80129aa7017c904413f80be04fa678c05f26a9329e02f91689873017c61c4c6580be39ea1adc05f06b52e7602f8b9c9713017c5c44bcd80be3192527c05f149d0d4e02f8352939f017c4e7431180be0c42179c05f05e529be02f8a6e976b017c5e649fb80be27ea1eac05f07a92e8602f92ce9723017c9464b4980be489a5a3c05f24752d0e02f92148fc3017c3f04aeb80be354a55bc05f2285291e02f8ca69473017c67842cf80be0b3a504c05f2191035e02f80d68063017c01849c380be428a2fac5fb0be90bae47382eb15aa2164447811924be229a4e0c119111d0bae17588ed0c324b7c47249978762239230ccbcf0c310bae346911705d60d2c2a589968fb3152c3ec49bf833630024dec8751dda288a2f8c23f0be11b0630286c0937714149c549ada4de291c1bc42eb95d6256c17549978d1a372c6fc8578854f095c8c582a70d75262e11d912892b71a7c67c42eba2322bac34f82eb17222b5451c90ab12b626ea175caeb05d622f44798ad511da23a434f92a90a0a42ac4688d3f0b36281c4c08ea106762822175caeb117a2e6c1758ba1168626f455b830186763a82175c9bf05d62d244e18abf26622ed2175c99705d6130c18089ad13162d1a180c2eb09860cec75083011381265e34f8aa1132e2f1c30293c30a6248ca4dfcbab168a38244df4ba9863a0b440fb8ba89317160c4c583270cce181493c4b9b8c02437a4cbd0ab132d2e5630080a305052bae47288e917362e5421e91510c0a2bac9e14b9597362e544ec909c97372e6c5c84ba9a30e4a0a5cdcb9b1751461e11c91e907112e6e8ff8b9a997f00ac65f5103876242769ef8d3ea09703cc1704eed911e078c4764ee785ee0bbc0974afd8a261afe2a5857686af152c35c420380be080a0b3cafd0cda0d5c3ab86bf0fba14bc86f81670bf21e9a6abc68d02961d125d7c05f175d29ae552817493b717f4240498f830a05b40da48258666056a410c05f024e276a02fc05f0646440c85f8ee68feb161c4c747a1871a0eca3ccd1770a264c5202fc05f06421e623c9c33b14d64272066d04b1dd9032e051831680df05f40d0406d825613cc035c67b0615017e939805f217e1e4a02fc0cd019649cc1b487a124e601bc036805f0fea20941a2806b0d2e1a3c6ab88209dcf49cc3c9406b80da01ac7734eeba0963baa8b9c4c9214934b633e833522e52c5658a8dd7261a41d258ec2a71b292c569878d2d1b9d2c4e58e8b13095e2c5258ec4ab09622c728bcd0fd235a372a8a9c5fd2625425684a923920e945160ee83c6a2771a5433585aca25719b428a912a9f77415482185ed1f7544e64bb84e919211c962318724a25f34ec370c6e12309442621687c6a1f30e4c21680c907e941b6735906d08ca416287ac0ed21e93cce0bc817f1e6543d60758f248c43122c14786450c41435e2428463096a478404a50878bf6196a825d04b09fe13e481a504ba06e13ec825505f8d4219f4268c4d1099e00c281ec60109013f6e35d85609f8b122c32284ba9f7f03e41be82e09f5f3ebc6d186451bad3ebe32086431b41274e4e98dde9f3f127422b4f9d81da105ca074f5983864fa27abc18f06624e8a7a9c0e500c20a3c24a91789e1b15146174f01a0d63f0c2f6905e9dbb018c0328edc80d301a402592e89dd3409c5fd8f909da321a408c889e9d1f3a3c0044ecf8d762e2435e4e49806e038c3644e3f810e0a248e04e3d8cb611f40798e029c470c745ad449b89ee13e477442818322126c1404e0d8cde19e42e84e0388fa1edc23c4e018192034c0da45afa4b219dc2d74a5b8d02296a0c9c4b10325357e0458d5e9bff20bc8cc91c6962f28a458b4dfd8a624b926fdc2d507c537e60c487449bef07b40fc80309beb446c17c94209be7241c08c88949be30ffc03a4def81c63f6a6f6c33b065137ae9d182df02ad37a60c787449bcf0a5c1498f7c98af315c4924de5924e23840cd88689bc7077450349aba55e14ba4d2c9a51355378619f91a29b2b19bc33a867b2845050608581409ab30d24898472f80761cba6a3c297287534be07593ba9a5b102c9c04d1388a24d5a0cfc179033d343e043920c9a13039403d46d789161b5a2f9c6a30be518662ca8618805316540144d05891a3e7a223c461088d340601a919e99b3063489d404d80d20132126c2f50499253e245894e995f037c8fc4a6385de298a651c0e51a9117961c985e499372a7c23e4b09961208da64cc0f11f390a9629582a49923015c8844c8f85164fa2644c057006248a410283c31871321e02a839508e60f7252ec333018a031c5288a5d02062aaa641c0df23ee024263cc405277d31ce0c186ab1eb1318633586790ce2187a62cc12902462d8262bd37111bd14762618d3f2392147262acbcf019d29de258864914ee15b2628c2d9035a0e22614c5531a2530563479311043a4b52608c439194610da21fc18b087d2fde28984ee92ff1a3c2c4931112fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ffa9dfc507189f300c7228c0a986f30dc8988c4ea777016459f802d02614ec666a83a4a72727a493c5383a03a36ac20f9006a703139c33e4aa195420c3a9bdc3af2657167433084da9f97130426d83af11e13c5e2ed858124d53b2e7898f1709fe3b2a76bc36f0e7e3b5a768c92f0fea24aa622c2b914892fa6952862517910d0e995892886370ab435d41399a6204e209ec343027a0c6a5aec54b25452d665f4830a95af433c0464acf9f962352566cad715a62a4c4138ad894b72b3c5698ad914b62b32582cc43187a4c7c62249af9da2244238cc9af16ba2d6438c8b04a6e31f045754b9985722e6290fd1ab21fa061c2bc4fc5a78e21427dfccd50af13576431937b11b52fa633d8be883ab03b47e241c983920752675c0eb19d53286075921e87ab05ac1ea4bad8cde3572412c18f10492c761508fbe8b170ae45d6416b8b1605aa540c32f16390a162658a8085071a941428ca105054dbe24293b0876f00e41db4b9f81a22e7a1f3c03f07cd08360e1820ca28f104c8a347b580421ed2942c0e9280100960be802483ab00840ea473781d21cda911c0f1244533ae2438ceaa43f05f490f47f58d0e1fd293cd0092022100480e4aa180b233ba117c31d250604b455082d1045e476493c4a0ba74e282a203d0391b76101c8174d95972a032c1638256845f46cc0fb822f2596020c94280c71b294da68c585d6a6cf0ebc1d688f6a4f307dc93c9284a6af2d7c9304b4fa1ba06dc07a8b4f046d2cbe312865896330ebc1d68b188143028402e49dd93ba2b5a4f8c9f1186e2bb461d9277165d4d568928a6f061d2fa6178912506b20bca325c60917d2192a99dc35f03221d5a997c54b170a37e66fc86bca6474da421a4203863a19ec26684cb04052d7e1e683bb224a270c9b741118d4a044433e4b23842a4c8a1aec35d17712c866058b2316be4cc44ef43478d220d1a4eecc09181a277493b8b20a45f251495186311cf5476e917827584ea476a991c24b03b50d1e31885d0840308041a351a98bfa46a298bc6091881482649888b1068a236a54cc9c50d6126564ca8a9896af020490480fa963f18ac32c49d7963e2b445ff89d726622d5a15ec54505794c5633892668c6b0b6c155c239046e18d41558380a6273d5c0c7813982720c2a987c12b00da0c2c986c3cd07760bca985c2210cb14c1698581fd03de4c12985c309061e049c179530590420bcc18552f5818e031406481ad06d60e12974c3b925c70fbc21a52e196c21752955d2ab115131ce24b8c72a5bf456c4d84b0b96160bbc86a911f066d4b4e02b8030a59f0fc42ac52c798ce22aa4dcc9b905094ad663381dd14bd2d8e1e88b62935719ac4d552b386720cda8c6c531231935762a58d5ca51b1fb42bc4d5d9eae1af240fcd5d103e4c2c6df49e993d236ac209900ca4f34b2c11c4c1d8a663072188c6910c4a2c44952855117920aac1888360a49717f486f45d3a11e0f6a1aac0d106aa174a59ad277166948fe0d880cea47b2d842e8523b810230424d5c6770a9626ac1ab523781920b82918d36119b61ae21e0c2a3046d05ae1e0816a92ef25dc098522f80a6015c0ba51af8b124b541c9883496c717f48a991af02462d8a914cb910b59489e06480a4a4430b448e8521d840207c40184c91a4522a3c2d6454d8a9a15e25b1cb630b5219dc338866b1921485e209840b1add4856432819b1245484e983808ca3530f448d49258a41b14cc61a5209a5122d9405580ad086a4f3c0119360a3ff218c47e808f10fd38f647f9323126525061a785f9128238f24e7c3bb139d3c367868c0ea3f3132497051f7818a4c5a8f0c05502e946260678a6a969f19648c48b4ea39317e471e5125825a44928dcc3930ab9467e0c8855e9793175c2e8849f17912f065e084ee99233244279519780b6465a8ccc5610af1463621d915aa30f128c15180d6a2d33e9421a5125824a00c270ac6310c5e035a0d9c1b315212c5e17790e7063a07f4581ca531583040c0984aa185de0c748d94a2d9c2a148c0c49125036d28a64538a29234a22f2514c2b911e926f62cc86668e6726f455089bd0e662c0a4decb17067628a456042b98d1a445c15c42eba49a095215cc2b9137a1a341759177019e234447592a90a0a28b442c49bd857223b445e8ad5137a223a8a7c555031e372a6cbc5fb1b2d44e62ac874485730ae4802c69f2601393e11f87ee857323cc45382eb0572401489c88ed111e23ac17291f111d2132444782ff02264ce42798e4f11dd40164a682b89c9f0e9c9714e4ba31a1aea15cd2a911a20bac2898505057223ac516c19b14590ae615c88589bd30b1c16980d69aaf380431b4ba380aa477a15cd11905710d461a88ba308c611847254ba3a00a119c72743519ca240542329006857344e41a88c5511ca0ae40a888e885730ae48f88ba297ef1a348bb435186a223ca4deca0703c621d21a8d13917ee22f41a889bd111d0d461a8868d229e355a1a8c68d05d61a7c855888f0d96044c1a88de8a29f14c417584c90d3e42ac8a7850511d649bc472435186a213cc84783dd0322007c0af514f89de13b40949143a11e0f7289cc68d22ee0baa5fbc2eb17ee37a42988351227204ac277850511d6239493788f2a27304ac8b58a8105e646e26f4c68d1bd2372a5fbc12b17ee0d444aa5129846a428c11850c9846a) (ReplayFast.packedGroup 6 0xc3c0ae918f149e441a187c1ab025a07fc0fe835309d60c3c334868f0d4e180c9c985a3244e0fea187c4eb025a0c140d581ff03de07f41a982f3138607741b1830f077e1c8468d9392877f26944ca83f1237d0c3e9f18af4825b0c24337812d0d310c3652783bf23f24f842ab830c825b0c240968ac9018a34c2186c9b1208904b618784eb06120bc49499355061a0c3c0d58353025a4d4411c435391a2229c47593d511e904b61878239035613ac096939306a60fec23fc0d5246d0d4e18e84eb06c64e4c1cd83f323f2439423f855f017e26c41a945a388f6466c9c9452395924b2c07b80c7157d0fc64ca85dd13490dae1b58fff06fb3fe42058ffa86d726544d285dd24f10d4e9f09044863b034406282e08597485446e41ab95aa06aa164cd130061080e92e85a3263a46fc1d88c0283672cd411741ab863a06ac9ed916d03120b6c2918659055e1f640f78b5b06d6080c58b41ab863a1b3c0d581ff03ee07bc18e85230366049c164917b23a22084114880f06a62c6c95342c9835607f429181ef1582080e0938b5f040649820d5c523024e0c7487390d50cf619d4337867905e24d5c407897700fe06ac18e823883570c7486a81ab06fa0b240cb85790a4506ae18e852321aa049c87386790cf60bc49ab866f0cea203c4bb807f05964f5c0d983830356035c51683f11b8528b621a8126901f45ec8e881b10592065c2bc4523863a1b3c9f381f7063a148c16d916d27b6203c06792f5229604fc32c480f863a148c9ed916d03120b6c9f3830503fa07bc0938a2d101e1a8c3368677138625da407c1b724822d3c0408b088a474f9c0fb8a6f019e203c6958522948f181c98b453594b62fd429a8bec901f0c749f3812714de1a5c33481f703fe0b2c52382d90452203c06b86a716370fb458d480f834e063c4074b1b9656180a537d3e71636040c5374b35966a2e3c2ed853b18392e3e15e853318452cd659685db1e192cb615e8c34963746dc9f381fd005a04c428a812695eb316c33e4ae7872a3e942194ac9a46a020c025830e957f508c13e49f99dea100477c49cb96362b245ed89cb24ee2f720b2c165171d1d0e3a189f893d72b9c5968c2d13d649b461747438e862bd24e3c3ad075e271a55ccbff07562f6a3a1cc47166a310a394c6a10d4a02648f19382847b02643a1823d0e512ace55f8ab91565370e184823505e208626d1c31511692d667a3840d1e811fae3f58dc3084e106c2108dc08caf1a8432b420b841635f2548d3c927963ad252acd8d1b46096c6cc47eb9b861fac20e84151bad1fae6e3842320c90c7e01683de83b34d0c8304127824e0c7418f93ef061d049e18e831f03b2049c8f48a9101051f6686a836a863f358418f4355832e1faa18fc1d91c46453452a831f16b214643ec81dd036215e49388cd506aa4fc25accb5900d929560ec831f1ba6376c6b08a549bb747440d8830f23b62c0252ac1d9024e374c18f917b23a206c471187d904ea063c52a82770c051f6618f917b23a24354184818f24221f641644dd383b20c7c8a6851920ce01b21c0c12b0701370e6e18dd3082e10646ed4dd39ba6107c8464e23a7e607648a68e23063e419a9f9d14d03b20c7c0368e239c4614620ecc31d03b10dee47988e5095e23aa186c30d025a0dea105cefd08323bd20ecc1d9041627a416c80f507114fc647988ef0f1a23b29f0d3f1124e12b447d50678d2e1a7433784eb06152ae62578ab89f97419c6c7420b9f96082a599cb3311e1082e10581d885e70bcc9f053f1895612c4481406b80d613c29f7c22926860e229c6c66d0749404e9c685b70b72404a9c6cf870b6a3e4a947c8f311de23d430788bd114e4a3c47a50679f0e3ff62068f8a8a470c7c1c441d983b24e347fe8523063a41868f4830e9b87419c83084251b854f9e18f8d4ca7af01644bb53cf80b20f7a9c6c1d91ffa08ac9a1916c8b97172c91c4ffd83b20c7c7e5d2710c693ef647688e7271a2392487cffd1dca0c547c7429185220a6414b8fbc83b3076418e869724e23584337830903ba4f3a3e6c7cd121e3f2c49653cf92724f3c4995383890211629c0c02d004604c2989ccef061d490606380d1036d35de92085d484d709ac6bb52419a36434c3fc4c3b806e00d40044b33987623ca58ac0e30349207e40f8b1495e3177c2f08af113ea310493b8b32a1cb180c920847aa113087441a506fa12e3f442f690889f8f420c83785ed1f8d369e9c190e5084a105c6d350e59b5e106480449e9a46a020c096830e86ab27a41aa4b5989d60e061df8b58822b070c08a92b084170e04105494da1ca23ca1c0c5132299082e18f869d129a082a1aacdaf203a103480842a985de294c9f19380845f4f5c154420b863e082c407838121ba03e41658e40841708bc6b0831f0d2e4c4c33686690cd64354529835503de13ac89287050d4e180c228852f04160e929f2c67907494f8e33c858f0b224f86892830aa36b335491c93c2975346d44ff42fba35a43f435e41d985f6076418f92711ac22ea461dc8ef10ea34dc47641d9929a0bec18f93391ac230ec0ec53dd8bbe24aa0ecc633121617840ec90269877388476842fb91e6244499c8d61126a0bec49742a99876151415453d988f6180a9ebc5330551452e06a914aa7a30a8c31b53cf8f1a24b29e3d0131f2616e481353c58a0e)) (q (ReplayFast.packedGroup 6 0xd8c095839f072611b401782cd02ca01ac092815d07da0b240368255073a080c0f281dd047a2dcc337867f0616044c17884e306120ec418685db17be46c45f1430da38627c2184c30f0e3227742f687f715990bc61788c370bb624ca11ec42f0552157c29781b3208241148298db9205a19042a041e583ca0c22101c1ab00da05741b1902f208608f45b9866f06120774101423d885e03f482381dd08c24c720f2c66f01fa10bc5b94165859a04ac1cf839308da01ac03681ab06c6057404c839d005e049411e8165236607dc1f8416586c609540f2894d206241241df816515660ca458941e5861a07943a185df15e230f20f2c5e10bba2f840f28c33095640aa186d02f20aa3eec55c89d92522162a11ec1ab04790b36095806b07de1aca095c02f02560b341cc830d236607dc33780fd08622dca186c12b00d604941668399005a00bc5c883a7261e0c340d5836304aa13745b9866f0612077405f84df086e08a4271874313d64f147dd8a472092191c7f144e38b4220ac2c08c37277e30c226fd04d209e0bc481a85b512651376016802f02560b345c8860300d60e641d3930f03560d8c18680990a0a2ab407e81dd09ba49541858c6b022619fc73b84e309be2a642c544dd934a33fc4ca4399859a0e6409292c0859b0c34166852316e50b36035830d06d60c240d5812b236604942a1930f03fe0c2c08981dd0a0a168c1668d1107490b360178023097e134426e82cd13ae1e344ee45438b1e4e342e7412b9ac201ac0d58363061a026430b83d902564a0c2a14617861a01ac03685190d32148e336866b07490dae33d93e4861b04941d192c106d62b9c30b8395024a0e8c960836b086a3584301802d028a01ac03685051cee0c321b5c12507464b046b0806b072a01b40d5836a87e319bc29180fc86d710ec1b1836b05e62694182899507e20ebc5ba436b8e660d8c4a6836b077e454481883b1170d0c362ab81ab06c605845b28a6b0226168c18681b3206e411481690531cba16d4320846717c10c362ab90552072411c8178e5f20a23bbc0338495010a03843f28535045e060436f86110f010bce18682f32052105c819430da0720c34823412580d64c1409284a1005e1e2434e86970cde1a3c18589d50c7a02d41e046b3872601b428c869a82bb0e6c982412583560d8c092815d013233e435944d789c6135c26d46b39b1218ca26fc5ed138a1aca0aec12502ba0ba66588cf882bb01ac9828451005a2e0c0af41258c0a06ac1b1806b05d21a7434b85050cda19bc33591b306120c2c0f781130256095498283a5074e137c3e681250e4205723e6c52f0946467a390c67f219a26c43578fb9047e24ea26fc3050982137a367c1130b4519a65988b6f06762bba31dc0c7019218ea30bd25523650ba630b806b260a00bc8c582e9236619bc957849d12b218ca30bc06b260a0e54036849d255e06ac92a830b0226167434e867f0c0a14142d186af222217b65908ad88b474444182459d804600bc77684588b1730347aa8c0a8a6b2e3c5964407a6f2109483c8dcc877f2e9c5d5858b15764c7c5a2436b97262e5c5cc8b41263e2ad21a9cdbb208e103481c430f989e3022182d397130a0cfc1a28a9281fb08e407e8234847b08f4399415d82ba221a035c6cf1a9a07f40358ac0859b14d460342318b3e06cc975415da26221f2092c8c52262233a035c23103fa07bc4e1812504620574035830b03de44941dd84ec80d70c14986806a84630494184815d261a28320aec515024904e616a82e923b208c2092c12502ba07642be815d159206ac03e813916064c4c0ff80c91012031c07b8d890d2e19bc1859381167e2964166430d880240ba179c40b080a40aa166c3fb0c760dac399894d2001057634e812502ba294c86a81fd0a262b02154c0d1063a2c220aec2a902ba2bfc185415d9ac205749c093cf05990bc681f8fb70bda413a166ca290fd60aa60ae82a9250607dc677802315422f2c6c483f927264a3a154c6cf02ba35849dd8d89055225046c48d61166636246b0815d0f9a3b4416681dd1a990b3655e8e2912190b260d580be855336246b081ab0a0a057434b866f061207740fe93bd026200b41fc82a911ce23b49c588e485530d8c05f8407055224ac8ff83e91cad0aa62ee8e3d121908f64d2899507e216042ce884d075e2c64561833b1699057634e81398a260492096c5790c2e4ec2092c125236619bc34c8519024a46cc3378699024a4a0c8d982f1224a19d40fb867b05de19bc29181ab06c613ac1a99393073647e42ab89b1017e411481684191b71049634e8519024a04b434e81ab05de2c2c86a80c713d20b340f78139075208da096c69d0d9e35340f781fd05e600b409281ab09d604b48c280ad059217e423c835321d24e4a096cd4d060a07bc0fe82f3005a270c0d58363024a04b45648229043e032432c872913aa4f8c3478d76825b13ac5158305005a07bc0d58363028a0d4c9c9839b073e08f48fc867d0aae1a3c1fd80d5043202fc4d88e5d121e4aaa092c1ab025a43545298b0b03de07fc092912501a203540ac815d08a2180c73b415d8abe456a09cc6a30d1e0aa2096c12d1592031409c412d825a07bc0fe82f3005a0c3c186919102b90c3601681ef03fa270c0ff81ab06c602fc34d8b33061a13b2187c12d03de07f4179802d1386) (q (ReplayFast.packedGroup 6 0x89400c92a90d1a4404178881514de311454bc51514eb072421a4a6f87fe1c8665c881e83ff1c840ff4a6b804245d2527c08719f920b6527882d0826102c6c1482d9e7e10946c0404381fe010c4164a638c8212da1c2c51b0aad06b61c281ad01ad29762c4868f2111296e94d88311829296634f902086331a1418c44cb8cda132c34a4a539ef63dc46c58f7519463d72265c66d22ee4b1452984cb0cf619dc33984e50a2a20d43fc85cf055a19b48bb92c50ce619ec3fc81b9099a132453581851c822fcc7d5881f057234ca529c4cd099219b48bb933709ca06e494d85ff23110dfe07f837e949f2d646c24a47892627ba516c5db076928ae3d4817484a7033c1294a2998b213ca506c363013127fe84e83f493e3119c85c844293df0394145914693d7104c2f349e9890a118462949e186620be24eec40115c92766198921093af00ec03a929501c63c524e7ccbf039d272e0c4818b1b95126e49488af068a23620b2cd1b2461033624d80cc82bb05940ae8db7082e36ca4e2cd7f084a3ce2415c82b0ff11f4e88087d32785265e212840b1b6926162ee8076887b21ec43b843d110520a64148174863f007c18f44f1a66e13c24bec1d902b125de150910092cf0fec1fc80c9285d253615483f89293335491c86b8928300ac00f8204921f26bc8fa860f0f0520ae24f857886130c249e14829830a2ce2410cdf704f917262e492fe902333547d283f9073a14ba407cfa522b51f663198e708faf185444e4407880e27ba3c2c56d231a1e123e6c25f1f591e2e63087c70b511e269ee88ec88fb293c23e47438a761a0c9c490c10d611c860048e8f04c23a5a154c2c30bc90a161618284825304a41544719875e43ba367c7d10d670f6440f467f929222522cfc1e31dfe29d42cf4669a3ae2272125c24b23dd193e4e78c3880f7459403d463da2d211e22e4c5c92395185e06e8ce08b3f4a842cf45eda2ce0e0a2e4c103151d16d63ad8c808b47015c655812e8b2f1b5403c458b856e2bda2b0c58112f9150e47e890b075623b2090d367024114f61458cae879b16441e6453580422eba291d12b2229138e00c8df489bf1c8c6f5427b8032172213cc27b04f1137600c8c9488db1bdc6964451853631ca1f8c0eb28350fb61c7936e879b0bd459143bf94ba20921dbc41f076d0ee69ac92ba873f038486b429f846a0a7c85d4399879e0ef45e6400d85a200321c0c73307d22652117c2bd0c1e08ba1bec81f086a0ae21bdccbf22350dae6538eec84eb03ec5ce405380a609d2194c69125461aec2e78197259d0c8634f924d054d0c6e26084c712cd0c3e2f0937a80330c849398018861b129432d430b8fae3042184cbc50c6d0bc610c8b0d06350bbe303837885d30adc40842cd86c2392a164c1890d790aa61e6918e847b056c118c18f03221af2101d3e106f507fe7478e8c83fb31ac37641f78cd22a5c55441efa2be35ca0f2c2270cb107660688251274d00661908018836747649b441aba2b605620b2cdbb205e1064823414b9bd208ca09cc215046504b691c86528243239c4cb88ec80d710c407e4019835601ac00c8139024225cc5858a630292054406a9198824304e41748019217e00640358d4d03fe362434b8afb0cda19bc33583d9061604840a59305074a05b42958578824306ac00c806b1a9a07fc0fe8d8915f61a5c337830b022602fc09083d90cd619b40f78363025a434c1fb82f31f7904b61ec8aa50259057620f8425205504e600c90bf1b1204e417790d500d606ac0ff91b30d462c2c0a8814901aa1a9c1fd85610c06186431988ed122e24b449789311256291c94c413980d64c1400c90bf00d6362409c84cf029606ac1b180bf0c663ffc800837d1299052e0ae8cd50a5d04e600c802d0356362409c925523660aa40af413995920764946412b8a5e057a00cc06b00320bbc8d980ce824b03549b9401980d64c1400c812503ee04e2092c019025601ac092930f0356059434e86970a0a19b4337867f0616044c88885ed0d6214c44e2852f0296114c252865882cb01ac09581ab261e1a7434b85050cde1b3c185412b80d61a5c966866f105101b681d9049081a36f200cc02f024a06ac035812b1b12080c0b58019074e0e041dc806d061e07944a683090bc2177462489ff16762be493b8c4c80db26544d281650bba1cca00cc125025601ac017820302d636240d582c900da06cc00c81e585e21d0a00cc1ab024a04ac035802f040605ac1b1853d0592362403681b3003205741ce83ed03ca0774118823d0d3908c67dd91bf186244c4625401982d6117c1668557061a40dc828902d1f7231e42da859b0b2e1d4c118875d184630d400c9098861b08bc29a86071c8a2e020d9c16b06c641540d98451099e0b34297814b07da157a0d9c1b30aae414a166c45106d60c32036c1ab06c605ac017820300da1d0c178900080db01b401782030a7a06ac1b18329129a0b341d7902f1f6617742f08ba918910ca60d5830f86c64002186c9e106150c264a682cd033a4dea178ca4716e22c1457942cd8b163014948420383ee36520b2c9a5252e2652095c02f02560b340b2820303ee0792101c02f02560e4c1cf846d059a05940d5806b024a05741f682c9073a0d8c12a82030e8627ac4e584af05e208f421c8b6520561e2c72d42f19f762fac32742038356) (ReplayFast.packedGroup 6 0x2ae4371875f0ece14a47c285c7096a188622f84630c2735947c445c79f16158c870851b0a82118c295c52b1f11150606c80c50f22024c6828a828a53340436a8715006a119c3c891110f410fc653c80ef01e2363c78787511f16000c1d08f8701e23c3c0798f7f090e29e406c80c90da61b6c36e877f0e721db41f884bb0ac63e443de8f8302d21aa435b8f93202618821f8c0f31efe20947c5438786720dbc942838710150e861d080bd817a38921d0cced0192000c7c888311f0a29e47c580d908ce0fc47bf80f71b1e1dd42938f9307423e945438f890d6a38c431f90b48a4f122c53143a19f0a3e2c233800314f203646768d1f07423e2424284b50ac614a487043f1800620c47c28f8b08ce022c67680c91f2229e4158864707e210bc6c780fb039615d4862854109163e247c98fa50a4e347a1f8ccd50ff223cc2e38658839729e47c580d91f22340432392188007000c7c58f8f0ad23c3c07a80f9046d000e7c780031f0e02f471281cb1e1e03d41f88a8b1f110fc607a8d8f006a3e2c2448a791a2e3e2c064845f08ce20e47c241cb810a019c7c5848914f203640be81cb07e2470455c8d8f01ee20947bf41cb8c263e2c2448a3d1b1e03dc7bf828d05123e0c7be8ab50eca1d748ee81cb1f120e44231844509fe146c76c833319b1072e7c589f1105e3d240e58333231527c622f846713e128f63098f8b091229e406c8ab90ece12d422f846308ce3e244f8cf85072a3e7a309cf8b091229e406c8f9315423dfc07b8d8f0c263e2423184b50eeb2ae43b346139f262a847bf80f71b1e03e4787806714f23e2c51e861315761bfa309caa11efe03e4787817d01ee363c7c5848914f2036406486110c2627c47c28ab90ece1dd425a854908be146c9614ab994f22ae251ecf0f010a3e2c53c80250da628f2550c08500ce3e2c2448a7901b20a3c0ea87630f02060452248258c8e3e4205ec0f301de08da001cf8b1f1e122400188251f120e6c05e8e2501de03cc6c78f7f051e2ad47c987671f3e30fc2398aa0817b3e3c7c5848914f202f437186e9187e1db455a8f7f01ee28f205ecf8f000620947c4839b017a363c07b80f51efe3c3c14782891f263df47cf845f105e1e447a48e930206072c9694abb8ece2ae661f8d00817b20947c480bd1f16122453c80d919da2ae436986dd0ee61db425a84bb08be156c28d85490c263e947c9852d1a3d2ae653c8d00904b3e2c2448a7915121d9c3b28c3f0eba47744128f7f01e603dc51e8e24904b29e47c5828d05123e0c7be8ab91c4a20947c28d0121f2363a412c7bb0fca146c0b08824957329e40778d091b1d2a8694a8f84951329e47c580d9096a118c71280f315423dfa001cf8b1f1e122453c8a891c4a03bc07980f11efe2a846c78f0f1f1629e406c80610ece1d8c61f8025000601d255aca7915423e2a544cf8b1f1e122453c80d9019202145448ed900c606043c08763096a119c7c284f9156735447c64a899f163e3c2448a7901b203240638a891e1e03d47e48d8f1efe00d403a86dd0eda2a869f58f909517363c01a8f8b091229e47bb4a89810a3e2c7c7848914f2031c544802500c200046c780f71efe2a2c7c4839f152f0964130825d1e92447c7be4a8b80c2363c0408a9e951329e47c580d90da61d8c25a846708c63e147c48a9f085a444c6c74a799f1603241ff8a791f1a10542048f8519763e1a542c0631db12a0e7498a7d947e3e2253ccf8b019229e47c884171aa23e1253ccf8b1f0e102c7c84a75a40205e4522d1ed1db128fe0b081031a1928f66808d8e946b24240cd885c94671a349e18cfb0d7528be3199026801b4ce416b8c7b0c660032510c07f00b9287e4e581bc943717442ea84a11a7928660c58b3887ab05ac90e83d4942f17fc5b34a15968620347ed4a0b8d464d1489049f9849218da4e0c33918c915c619c86bd0d7614c4302857106de19324cad35b26a6472a4c6c9c111cd03360668eea84631a34118498180322272390c8af115212bc45b4669920a24f4257892888df13ac54743e7851609840428067090e44dc25683e687530ea423789f91df911be202840b1de50ea677c8ef7082e3bc2156c30b0aed084e44c88a108de227a036c2ad00da0064552406d8e420c8c00c806d043a081c10983a9150a28d450c8a210d122fc21d4c01906460ab433483a9142a4d3c51743a98d020064156821d0cd201b43908323042602fc3574213936e074c1d4867905ee48a20e9c21303a6282a399c507112d0ab603682210fa208943998659055a205453a82188e6701b411082250a2a196440a843680db088400c899500da26344c0406d84420c8c3908995044a006444e8633142e26dc00c802f0426074c0f983f914160d8c399806c942f18cc44e8219161a03541fd806d1136177c447499580320f8c54b888e931b263451f85db147926362f085df14f1260653e8aa111e51cce4c685df148a260450d873323992636542898d132a473450f406d9516285c5198a8311e618541a2806c8e430874390801906461a34178821303e62a247258339111a227c750886c9553272c0dc80cf06c11c8600c8721154b226444d85db113d2a862f085dd15051c8611087d10e412a5e44d85dd113129be27283de8e4329bc58681d30d3e0894346816525522a5c39082b895333f146004a6f8d52)))) (q (q (ReplayFast.packedGroup 6 0x12247c98b891f1d02c69408f8e812f040c097813502c205c426a8e25012b119c3a740918862013c89482290f89013600c81328007006409a4001817a01347c780911e1e3e2c2b4848914f203640428095096a1d943b1876923ba1c3c0018ca10126000401f8035004a3d246c782291efe0acc04b400381623a4c00180c502c21c1204acf8b08ce02547c240b19f1601347c780911e1e15a42448a7901b200f40b1810d1f0a02545088092812b000c7c580c908be118c9618f888123032406280c715d603e47128f7f08da024437180c5018e03245758e2501ea363c01a80031f1603646938725012a3e147c4845f2585024606280c701922bac71280f51572363a001c51b012205847c5804d1f1e122400180c5021e3d5c0ab8f83066a060c7be80b11c4a03bc07980f11b1e3dfc7878d0f0ad20dbc3878b148163000c0488161021e03140ab83351efa021c7ab8f831bce01347c781830162363c07a8f0f02c603dc74940b19f1601347c7848914f200d49f64091812238940588f0f01f23dfc07a8d8f14f211b43c740b1812238947c5804d1f1e12240018a7901b215a40588f8302823b640868f85009a3e3c06484ff09f22acc7c3410d88ce28443f240b1809a3e3c0be8f8b0ad203640d0804d1f1e05f47c58569091229e438487130ee61db42a486ff0d521aac31f8d331f2502468f68f8b009a3e3c0788f0f0ad203bc06c8ed913921c3461f83f0809b01347c28a79049e02c46c789d70da61d6c04880031f16031408781590f3612f2082c51b0f7502c6048824f1e1e000c06280ef1c4a02c40b18e93274603de0258ee6816302440018f571f1603bc712804d1f0a1f94372870f01ee3dfc001824f1e1e041406c87591f0502460b0804d1f0a3e2c0488d8f0f9602f2048c161009a3e14001824f1e1e041433c866f14f23e2c06c80c519da03dc0778f7f1c4a010423387e508da1b9437386e90e1e1ce43b686d71f2628ec7c1836f051a068c16084a9021a2a1430d404d8006093c787810514f23e2c06c81cb1b1e03dc077804f1efe3894042804d1f1a20c42188f8700ce121c09b81cd01623a4c01e846d01221b7c1c387811f060a3c51d8f92839b093c78781cb1b1e013c0778e25009a3e3409b843114f2216209bc003018a05840b18e931a6213ac09b404d8396363c0778e2501ee3dfc001824f1e1e041453c8f8b01b203142b5804d02c20e847c4846d274612141cf8325066a000400387ad1ef901360e58d8f01de3894001824f1e1e04147c58cbd0e261db40e6804d07260e547c38f8908c633aa0e6cf8b049e3c3c0018105197a1c2c8ee856b0396363c0778e2501ee3dfc06c8cdf0126073423183951f1104160bd81791f06050476c404d81de3894001866f0cf633b401f803d1e923a4c082804c8397093c7878f8b018a01c42958ed902f2072c7c6856b07e21b6436e870f0eda211c0eb8f8907420cf471243a182c60e820ebcf8b090a2a220e5c24f1e1e14ac76c817900e201840018f8b01b220c47c384870a5203cc7bf81cb187e38fc7be81d70a8202247c4810f002515060018071049e3c3c4188f870a5203cc7bf80610a563b640bc8f8b090e03640e58c3f1c7e3df42a08a811f051506038824f1e1e20c47c3852901e63dfc7c5848700c24a1436983f08a57000c0859204849f15047c280c9018e2d1c7bf80c515d6389407a8d8f1f16188429541cd8006031c12c826104ba3d247be81cd00b62ed41274541818a031c0648aeb1c4a3e2c2338b471efe03d46c7852b94f211b48f944bd8a3612f2236c0030cf219bc33d80c704b2097423644bd8f763e22236c46d1ef90fc66c781cb94f21d42058c019020a11ba001c0bd07e2032400180c701623c3c5a38f7f0396363c53c8a9723e5100e2428f8887e3000c7c5845f0b8d02c60e58d8f006a02c47c6800314f23e2c2b58a9d0daa1b748ee876d07e23e143108a791f1603640628791012612d4749848514f90fc60e58d8f01623e3401a8a79153a1b743b686d523ba3e2c2b58003018a119c3f289e90f222a0a1d0ca3f1d25072e0588f8d000629e47c580d9018a03bc07a8e251e1e15ac0e58f8508ce0e840b081631d2628fc3828f890a3612142da87ba874303bc7128f8b03963e1423380b11f1a03d4787856b01ee3dfc53c80d90fca1ba43b688250979072e0e590f91f0d072e0778e2501623e340018f8b03963e143108f8b01ea3c3c0778e2501623e340628ceb0eca47743c88e9309f61bc476c41cb81ea3c3c0778e2514f23e2c06c8467008233ac3b387650e96477427d87a10806024c76c84d51d26058496e40b180063e2c06c83a11f0e019c24383f11c4a072c07b80f51efe3c3c2958f8508ce010435a8f831f22191c4ee87670eca46f43ae91dd08861504809851b01611ad607a8f0f01ee3dfc0428a791f160364146817b104a32ca295c3f11c4a3e2c0018621039603dc7bf83f11c4a3e2c1d08f87090e29e406c852b1e9220bc374876d104a12da295c1cb086203dc7bf83a11f0e000c53c8f8b0a560ae42d38f910c8e196c479452b9f16121c53c80d923ee1fb42b1851b096a1d943ae8d050a55072e1f88e251f160e847c38487000603240638d8f0a523c3c5a38f7f0396117c00183f11c4a3e2c2e3c4631f12119c6b28f848a5338946c780351f16121c2828a7901b2) (q (ReplayFast.packedGroup 6 0x402c8131021b013c086413180b20e4c2b18f8b00063a4c6c7803701ce04c41fa80d309063e442128c93004d04c67c58d8f01ce000c74980370ac600041ff842b00ea3e4436e876d0262009c241848b01ae0f047c94027800212ec9f586411efe009c7c941319f1a06447c7857b09f2061c76c40599f163e1434e80590262050424481911f1d05067c88f8b1b1e4a5436e876d0ac6106462993eb08be119c7bf82c11c4904c606980012865016634e8f850ac63e2c02c85751f1e12240838d8f085e49c44b34107a52a015c36e8f890eda381462940598d3a3e142b18f8b1e1e041c02c8d8e820f10bc54f8a451f0a3e2c7c48461090a0224075856300063a4c000806302f2330c712912f02c2272465a870b0e260a1c3ae876d01ae111c25c84a10c1a3e4a080d2cb1c49016602b8f890a2e2a7a02bd29522ca27a2001c003036e015c76c86f30af9015e02b81b700b2041c276821080f73e34037c41b1f21015e02b8f8f036e050202bc059036e01bc19692d909da04cc098805721a900ee01d8a9c80b301647c381b707e1016602c8001033a3e2c03d8e25020606fc22f8463020106fe0db8f8d0846340436e876d01b601bc0018563096a12242428f8f0f363e2203dc1b71f1a3e2c2018d8f01ce108c03d81be88070164000810c837f01bc7c580010dea06dc7c680030ac6039c21180b4837b0ffc2168d8f01ce06fa0dbc4330872100c0db8f8500b213ac1c98c75176617f464d41b79f16100c2198001000601bc0db8d8f037a12142954439800201bc37a912d19da42aa219c001000601bc0db8d8f0ac63e1c2018f8b1f96121c07381bd1f0a13ac219845f096a04d43b34433837a3e14073806f0006158c0008d4f176638941ca8d011f121b74231941c8807000c288821180de01320dec06f0006158c2ad929522ca314a0dbcbbb0a220132037c06f042106760868d8e816b117c2398403096901be00181610ac602d47c2819d1b1e05b47878f8b036e00d606d8d01006a1b647c7870f00dd06de2be857910623f2a0cec0b51f0a00040488f8d033a3c3c8f4842d1f0e1bcc1d0419d800602d47c28001012220ea086c42d010502d605a80e11f1502d60b080030ac600040ce8f8d036e02d45dd8f8b1f0e0ffc243810c836f05846c787cb1f150676522804102c2000c2b184fb09f23e1c7c7816d1e1e272438591dd0126117c23292b91f1104069c38f88812f0a1c06b407980f2363a001c0971f1a3e2c080856b1e1e000c7c7818b000206f2080c19d0de63b640018f8f033a04047c280971f1a13ec7c38393093e336c2f78440833b15040808f8500b206740db41bf88be11cc7c4848519a506766c78f8b1e1e000c7c781011f0a06741ff8161042200d607580351a021b548ee80932456117c3094003812e3e347c58433037e058421c8ed90006363c25e84a91e1d12f621c86f31db112a60be8cce8873025c0a041bf812e3e340808f8500b210cc0df839e836f10cc5604101812e3e347c5843302023e3c2b28489036e3c3c27c8ed90006363c94a872f0dba05843b6855b18a506de0808f8f012e3e347c5839f086600040c38003036d040604b800102023c3c0c581bda36e06f20dbcd8f095206da080c3a7012e067421984bd1db210e4001c1010096000a25ec4bd1b1e150621980190f5112f67c580971f1a15ac0758433252a1b6438789c902c20132082c49f054a06447c481050ab105ce00080c3051a3e4c51c8f82826b31dc6c740979f1606741ff800102e63c3c07581351f0a12f46c780b500963e1c00c838d012d12f62a084bc8ab7000422f84670dea38922a0c1351f0a05843e5821182e2389209acf0f097a084476c8019026908460ce842b1f0e10c46c780eb07fe13fc7c792730422155c0b0870f033e0db40a8910d017e3e0a25ec433009905ce7c5819d086600040b98f8500b210ac7c3816d0d8a06fc0d1c1a31f1d05ce0ce83ff0866000425e8d8f016a3e1c7c88019071a121c099816102e6389402084670fca03dc29486e308861d2c51644bd80023464254c16102e61f2c712419d895210cc0ce8f8c89531464219cf8b097a3e34219842111d612a47c3854107263e2c25e8f8d086615946648f8e8a8315046c78f8b097a3e3421984a91f0e3e148d38549252a1b743b689e90a5515062198001177510862108f90895312f41f8c3f11f1911b6370847a886712f42a0843308da10b485e869b09520c2c407446d897a11b2219cf8d1f163e148d384330ab63e2423088fb0a9315ac2b28f0f21d63e3a2a0c4bd223a19b434c44bd8a2a12f2294c38d0ea646f438a8767216e3d241148f7f01da191c4ee44bd8a52117c25e45299f1613ac7c2852909aa00045dd8d8f00764a5436a87150f420ecc7c3838f0a572a7c7c445298002100420c8f87016a363a25ec4eb1f0a3e2c26a8001097a3e1c05a8a9f1b1e3e2420c803b252a11841c78528897b13ac7c28f8b080212f2294d2f70da912f60008ced11ca080c2338e2500a24c0405444a98aae26c47c7446d9f1a3e1c1f8c4fb09ee3b649038f8e874313ec76c439f89f23b621c3c40f1f210cf627b8f868583014c11a424f82de3c3a0ebcde7282507363f082368397051c76c41a389fe3b620a0c4f91f1904de151849d191504d6080846e81ef03849d4809281e3105c7c840bd8916) (ReplayFast.packedGroup 6 0x58412c8141194a3dfc00a9245048a3df201dc061083a038c8ae803a80a7004c7c68f8f001e3e240018e9300023e2c0c380eb0ad6389451c8f930122363c01b805708462a749d78f850da61b74322805519ea1db47bf80b50152491402982591efa3d240e282448123004c7c68f8b00023e3c0c38e2514723e4c04a80eb0ad602447c3800f1f120e447c8864123f646f43b38d2e8123000451c8f93032e003c7c4849f0122035c5a1828705423df47bf81d50c8a1dac1f687771f0a18741c9842d19cd02567c683ff082a10247c28ccb1f0d0246007800117b2065c5a1928680b31ef49428730802701647c780131f0e024404a8f8481233e3c000805900263e1c0488ffd1b1d01660018e931f1e03dc6c7803701c601d436e876d0da630fc02c80131f0e3e2c0c38e2500aa47b476c81790322003c7c4848d072245c41f58067011200043c0828702e6035c7bf84a31f26293c3088f7d012e12da07bc001012201660078f8900263e1c246839100b23e1408080f70eca03fc1f5806701123e2c0758e3114ea18fc2d982870c223e4c251863682033e1402c800f1f12004c7c3848d00063a4c2b18f8b01d6118402b84b51b1e1d948ee8791020103fe02c800f1f12004c7c38391091a1d4c8de876701ee158c7c580eb08c212d207bc0031d2601140078f891f1602f638a875d08c21eec1da851b0b2a0ae42ab4059817a145c02c40bd87fe003c7c480131f0e0e44246806700063a4c00084311f16363c7c880eb006e01d409a86d322e20fac8098a391f0605ec9ff8f7d00f30644406405980263e140078f891f1611840758f871f22064401389dd0ece1d948de875d08861eec809851b1425009e00086470c823dfc8c38f928027003c7c488311f0a3e2c009842f1b1e015c94a85630da61d6c0824013a4e23352007c0031d260164787800f023a3892007c02721a201647878f8b01d63e3c244817d0ad2003c0d081611a76363c00981311f0d004e7c58013020e3e12007c0131f0a003c3868c3f252a363c03c81951f0d01e60988f8e80b3000402c8f87093201e472040a78a36117203ccf8b00f201647c38499028e3b640098f851b1e4a5461f80d11f16363c0738061000207347c1817f046e02f45a493ff1ef9016602c81ca812f117c922405980b2003a03cc0791c4a004c7c2800f0002012404183ff085e3e1c7c8838d090e025c29483eb2026127409f8f83014e3dfc323828d17f2096495e40a7800204dc5c481a2812f01e4712804908be326204ac4051f2101e600781471db206ec7c7818100063a4c031808500263e1402280011f16038427f84891f0e126454f8e4107fe10bc143915d00f1004e00780031d26004c712819d1f0e005c0b180fe80b313fc0dd8f8e80270e540018e93000211cc02a80a702c201646c78037012e0ffc7c580e700ea1b543ea801307c2135404a811e80270004239925103e6004c02a800108e6029c0a78bd0816311cc41c4097800211cc9288ced2042321a02cc0010122003a013c47519da1a9a007cf8d001e3e3c0138ed909f64a047c34027801e43f47c7400f9f1602c47128f8d087606dc013816f1e1e03dc27c8ed9031a003c7c2847300b2115a007c0eb0aca05f40d0870d0df61c2421d80031d260004652800b001e016404b8024804f06dc0588e2508763e2c0138f8d00063a4c69d84731f0a13d426c885c836f02c4712843b1f16009c7c685650912000c74981611a76117c2398f8509b210540db84b50ece1dbc28741b79f163e340b0843b004e03ac78781b7073d009e6c780e7004d03de1cd833c8163000c74980b1023a3c3a058c43b03c203dc7c78f8d01623e1c00b81610f460e82058c43b03c203dc05841e183c23e3400b8161036e3b6427c80b083c33e1c7c6801702c20e840dbc7a30aee430a0c3c0031d2604760b1801681ef363c06d8027804e3e2202ccf8909320cf2013cf8d004e2a7c19e40279b1e3e347c5842300063a4c01b807509f23b640c686dd0eda15942448437004e3e4201ac261051e190c641401780063a4c04a80171f16000c749803d006a3e3408e8395030e01646c78d031a02117c36a87d5023e135407b823500b610dc1ed40f780063a4c01e8f8b006a3e3408e818700b2363c7028d0280b3005c08e82c100b2117c7c38017006a3e3408e839509ee03da02ccf8b1f0e121c01a8f8d023a061c07080031d2600f404986e30dd21bec3b68059023d061e20482bf1f0d047601a8f8d1f1603840018e93007a3e2423180930dc61bec08f842100063a4c01e8f8b1f1a3e2423180e101261ba43b6848500b3141c25a40359f1603840018e93007a01646c780351f1231b4915403580b2363c00b819d1f0e3f2c01a80ff9e1e06ec10840f7a60e3e3a01acf8b002e061c01a8f8f0ac60a9202cc1b7002f3e2c7c280f11f163e143f286e30df61f2c6c780031d2600f41e08f8d002e135407f811d01ee3e1c21780590a3103de3f286e30e9646f436f8467010a019c07b838d08860ed436181e10f1903fe0018e93012b03fc52240178fca1b8c37d80e1007a025400b811e87831f9437186fb01c21364652801701290b062168a9e84233e3c27f81ca81ef121c07b41bf8a663e3a07bc467080203da0dbc001012106762158a9e830f000c74981630ad200d20a0c0e90eb104c627f8a4480b3))) (q (ReplayFast.packedGroup 6 0x6560ca807b8bbe178403d4195895a2f4c44d858511320eb494e889c831b26341f48782830f4b1c44941739122319c45441719d823afc2128d6c828317dc32d8141044e08a462d926682834c5452f41378b0e16fa09ac0d3018a03447204131a0263ba2097c5f91ced047e0c49241198a2c2208ec6830a7613042839389222239e435686b102f603ac245829b276e140a086c2a3135218e2084c4171ad1041e5b28a2a820b4b2c515410186a6265c81984131b6d03fe06e80df1e5103de05e889e80a301440818171025d02f605e888881e3225c446805318aa2a62073ca0300a502f62fc80bd21be228205ec68b0fa20d3c302934d05b6223205ac89b0d024d3444440978a0a01e204acbc710d902461a2888880df0db4449806f113a3884447406f911a2ddc134806e80a72234029888a811716242d48d511829019e9e185310d1a1ffc44c8067111e224c284808b06ae2254187889f069e440c448408b8a322a8a033c269112e224c39980670add01ee44c8585113501e6449806f00eb130444b88a11fe6260c93792690c0a227c512889880df225c600806780a6222c7e28067182d014e44b8f5111424aa40298c0080cf47c444b405391263f1428281991ea2228434f911121de044c029889107622264810886d113a4cc44444053a39621b40ba808b113a08fc89f8265113e0ac43e8404980b60f7428a93b28077262c5ca4027805e008c10240258d1e148494d40178b0e18542f84013956e003e2a58357055e1af2005c02517f64f1a001ceb51e6e058c731400180163c3c001845f00023e147c5800f1f12118c0098e24800700946c7803b07fe000c74980371f16039c03a86dd0eda003c7c484851f22005c7c6800b1e1e12d425b85651f1e062c013400180760ffc0018e93004a363c01b859700063a4c00b8f8d09b200946c7800f1f120e3c01d803707fe3e441db8f4900163c3c00087150766117c2328e2502de4e7a00bc03b07fe000c74980251b1e00dc00b800b1e1e003c7c48089000210ac7c58f911f0a039c94a805708c20e3c97c86d30dba166c3ad876d1e921eec7ce85270a363dfc7c9826b160e128409f8f8f1f0614dc0eb403b9f16003c7c4803b1f0a0e3c0018e93004a363c01b8419252a015c36986d50ac61d6c05e81bf0f7500ee00b839307ea15743e3800b1e1e051c00b849f1f1e3e2c24185b31db200ec0c080251b1e039c7c98061001e3e2404480031d263df49438a4f052a30fc95f9201144e1ddc3ae86230c3a151425684488077005c24f8f8f1db206040128d8f01ce3e4c030800f1f12022401d8c3f265224fc7c1403b804a363c07380031d2600dc3644025802e000408680251f1a3e2c00b800f1f12000c7498f85008a0e3c20a846109b20ecc63f874d0a361d2428785630a9100967c5801700163c3c007842f151a4b2c7c2835108f603c4472401780163c3c0a38f8700163c3c0008ed909fe13ec7c78f8d0d8a058412780171c4900561998a4c8027015464c400b802a061c71280491f0a0004005845f00aa02a4009839307ba16143e3400b830e3894009800b00c200ea005c00b1f1615a4075800f1f12123c0be808900ce00949008cb50da21c248e98161034a00540c38e2500923e1402a8f8b001e002c298839300de3b6427c80531f1a3e4c6a8864501a63dfc1b88d2504da2702037c001030e38940248f8500aa029412c8109268234e40188cf1064a0ccc0e082431ef9019e0248f85002600548dc8f93051e019c7bf4015802a3e1a029c0491f0a004c029800a80cf061c71280491f0a015467682951efa4914031c4770d4d014e27f91b91f0d01260c38e2500163e2c2b4800f1f12123c0be846100ae363c07883a701d612d43b4870f03420584897401380163e2c2b480eb001e3e2424780031d260ffc00a8f8700263e14022838f08c2015c25a8d8f0ece10bc3a5879d1f19004e00a8f8707fe061c712800b1f1615a40be80031d2600042168d8f002606f40b08d4e80774b2c6c740158262002a009c037153a3394423400b801e3e2400584851f15002e0098f8d00160ffc7c780151f0a332c04a401580263e34037800b802a3e4c0298f8302f63e3c0078f890112000c74980010016363c01b80e300c6025a005cf8f002a3e4c00080531f0600ec005804900c701e46f3400b80263e347c7800f1f12000c74980630016019c76c8f871f1601ec7c284d908c20242024cf8f002a3e4c25180531f0605ec0098f8d001e3e24044800113461ce40c38e25009202d40b080a504b2064406b82a30dd63dfa05ac17b001e3e2404487810e1232f47c54015802a061c712409780c2025a04ac3871f0d00560098f8f002a02547c5401580a63e0c14d817b001e3e2404480031d2600546c78061006e038c04bd15d1539005600a8f8500a63e0c14d80131f1a3e3c03d8f8700ce3e2c0bd800f1f12022400080eb0ad6465465a876d02c202d46a7407b885a332a00ac0131f1a003c7c480031d26136400a806300163b6403d809108c23e2a048c00f1f120e3c0018e93008a0ecc3a3874d0eb609bc222811f0a3605849a0407b802601ea00ac0131f1a01bc0098f8d00a63e0c00a803b81d63e2a00ac00f1f1202240bd829b0076363c1c780031d26136402291c12402355437d874b23a61c241d9845f08ca38940248d3b16ca) (q (ReplayFast.packedGroup 6 0x84410288a701e223442fb934f0c0a185432a88ef044e496a108c2050032019c45380f111a21fdc47986970cd64ad2078c2050032019c88b8323267203c4337868d11de21d445388f50b0e185417285f1117a251c3198211026233543e38a9f12ce407c812900b202e36c429d80568423081c4db92b30631081615c88ed11ea0814108832326720b5c47788f30d02176c3254211857223d4468821111e61fdc4534211857223d4468820520e24eb4453420591da0064033887503c6288a0f6d2ad07fe04820b3c34512a60dcc15d816683c34f5408e40f7830a03da05ac0b52425075e3508a0a83ab0e5c53741cd821e2782085c10b028906fe0f683cc837b00ac29a41bb831e27620d2c5cd09c504f6345813c82e313841d3894b0605059e172934f25ca319c879849702fa4bba097cae9186a0d145b540f185a21b1c0fd8c1281cf1a3c8d785ac817b49cc517404da77a417c1194013865a4d22008cec708323ae2007c00f128a1a4435086bf0a2e2e140098bad0ff22d7431880e701ae03d4575854b0eae03c457e8339254a02f402692730032059c4d5867d0baa479c296821d0d4e09f4301812f279a002443a81ef02e221dc23180111add059e00786bf017a152c9528b5d15fa145c4a2863101ce035c0788b850d22004c57580f5175a1a843fc804d265e00645638155179e0f5412882b9103e20740b3819580ee07fc95685e1135d059e43f888310f23884442412f83fe26bc0db8ea1159d03c607c8b8481cf272c2a6400f801e2e12026cafd0099003e2a5800f01ce15dc57e90e30a2e2d2c6e591b5027e1f8415c80f50d9d039e073854b1b95039e2a580e701920c22073c189017a2d2c15780e706c1003e0a080bd0a9603c429781850cda1d14007835702a2355a078c54b01e24f0a07bc16f26e103c60a0849d0c6e152c5e240e782a206d205ec54b017a2e141ad8dca817b2e14069854b02ce06c42388d24816b04bc56b40918122033c04bc8c925fa228a048c86525fa214a03dc01900cd01e684790ac80cf014c88c807480a701d402980f7017a01bc033852316ee2264552807880cf223403a805301ee02f403d889900f2019c552407b80de01d402992a90a2e039a037c05300ea1a7c447806f0df22262037c07500a603dc2f0807880a701d403d889922322234029889f00f22a942f0806716ee223a029c07500f62264954911900de225c4448891111a227402985830a2a223c54c83ad200a2fcc2d0886d0f26222a03dc07b0282227a03dc0750c7e1a3403d852322ee02444478203236a471444d40918a4606da03dc89100f601d49398323111a025c954407b80ea4aa434685130bb2224c923888e80eb2284048888f00ea227c03d88970962422c73c40958d1e45da03dc07b00ea227c0d288a0812301ec03a889f114206ec078407b80ea22840ea889100f6226404881bd217e0c8c05a409180f6226444981d511220ec403a889f111e0f6496b407b83aa22444508075113e01ec048888f032a21b404a889b26720ba44464095914201d444f81d51122223c2568bd2812301ec03a889f1142073413485170bb2226c8db866b0c1e2234945809480f7228403a889f037e01ec447928b0cd6176404841bf80ea227c43681d7111e177c0df41d780ea227c0eb888d056e22844a9888883af22840d1809083ab228403a889f012206ec44781d51132224c284830e83ab228404881bb111e06dc44d83e900ea227c2ef88a10c1e17f43c58633210506ee1348efb113614c403a889f25e6228203ac0bd00ea224c45081411132024405a8f1f111e068e28b91b680eb22840eb889100ea148c28a81d5034606ea0ebc8a10bf239dc33f407588be01d444b81410a2607568db80b480eb2284447845f00ea22640db89830fae226a029c053039b02444504053912e4464446805317e62a62048c893112e1ccc26080910396226426d83b1112217e429f41cb8bee14fa0dfc1b71135024644b889f01224ce4615889a8123225c4468091226106f644f8897095e16543548213113606ec99c8091111906ee34186a91fe61ac20d1c889068a46dc44640f18d523fcc9798b77113501d64488595034622443478aa30a0a01d44498513222a225c53d888e80eb22440788aa30a0a1aa403a40b5911a226403788a1112203c444d81bb0a2e06f44498f17113e42fc156883f0c0a02d20dec89900de22843ed8dfd111106ee078889b11322244426888e81e322643478269111e03c444883ad21e101be88c806e836f223c34781b7112206ec8bb9247112506ee2c4868f0376227c52f8e87235e087493841bb911e225c2c4868f0376228434f87ff255249cc3178519037a0e9c94d85ad0bfe08ac40f855d0ff229a416180cf26b106f644b81b71122422c44784ab037622849548519113a498c3c288948377260c304889c836f05ac2fe897e834b144c0d2868303be4bc203cd11900f201bc0db85050a2e144c447937b112506de4468991056e21b45e7888b2552228441381a59546226a078d177112501e63468695112e1a3428280790a2a29dc447407980f2141444b8053135a186444840798a0a22340d2888f0a2a01e40788890834b225c428888d0a0a3872037c1a5113622345fb806780de019c312889e834b06949e0888e834b213444841a3909a226a0cecd5f218d) (ReplayFast.packedGroup 6 0xcfc37b8c7d1a0e0bb41408578867f0064196433d8d0a274218cc7970f3d075e9ae81d6803b0c6419e91b70a2e049c00e8e7722de1eba19ec319236e144c3d5432d803a1a9a18cc3190f6647c43d743198032007473b430f8d462832077ca8d010603bc0ba42ef9f463e6420f8d9085d3038c66642c9940e019a125c24b019d042e4e6810b0cf90b0634f868d02c90afe54f847a8577019c365809080cb01948a042a98f0e1f1c3f542a787f20fec0179440854b25ec08c8c0685470aa41fa42958fc23b3a146d1e909e50a1e041804f09e509fe13e91d9046509be2a882c9176109b6151897684d7272c7d542658d1a44e2127c84f10e6066c43e4245946a2352121c05b09b908a61d682138cc61682102c2050a761a0c35886ad067e182499c88de840b30ac29d86830d5a182449941e18962039a0e7c4af0ae20dc2076cd4b01da037c6b141298512071491640c382fa125c06140f781ee05bc70040918426231c048801900ce04a44388943119504a610988c7040a00640339339117604a446688a305aa41c430288cb18ce1fbc0ee823b1e0504a60e785050252231404a88cf0f3e078473c88c1096214540734213840a04a446280910b1208a445f8213119a4ce494588bb0b1621c2109c229117e04a44628213119508a6102865d078a073c0948518840b232404a88cf040a185446542058252231404a8983119d073e0e791b71175073e4518129118a02549ea88ce825304a428b91b7117604a428b8095119e15dc6fe88a2825304a410281cf0bfa39da0e7c01900ce04a44658205039e23040738091253e231a0e7c513234e46841e88113118e4cb40e742059186232c0738095119e024410288c1253e231c0a089651199081600c80670252024428991a9118e167c0e7c20504222332094c0e7117e02544678091119604a44638141119a18246794129812244f204ac095118a1a3409488cd039e45dc46041cf812a231434685d901ce05044638091253e232a094c12901ce073c4608229248e22fa114cf1f21e2231c1d385fd253623243fa88ca839f04a404a88c5001e230c0488513003215dc26380670a62073c45f8229118e167c10842298a2646a20e7c8c32162232a094c0952782231204ac09510aa44644df88ba812b232c0948095119104a609488c70ffe2edc3028a59119a073c438422381ce12c432441cf81220de40e788bf078a039a094c091025222fc5cd887124ba00640f18066839f02447039339117504a62c1809114e623045bb918101cd02563468095118604a44638229117e213488180e7222a2302094c095118614cc263869f21621be445f40958b0e16cc346868702520254017802d099e073c4638ca706d60b8c11185230786039c4088193074a29c446642238dfa23020e7c02f0b0e024411488bf109a039c11185150c9d04a62c381cf118e04a445f8229973621c469b895b119904a6048884d01ce04a4111d26b1181073e048924b117e050417788cc839711c422b4095812a072c2c681cf2496230428384c1012222fc26d83a717de4bec46641cf8b1a1a3434f84c90a46073c0738a5f032623320e5c69f118e072c43890ab260222fc46684af0c0e088a0e5c019118e024404bc94300cd02560a780308123024404a88c70a46039c04b88c90bbe05044664097812a231c048868f22ee231404b88cd176e072c467409781221a3c8bb88c5012a231c32e88bf0a46039c25585890b660064033879f25164ce443888bb1146059c46788230ffd025600c806701221e7c04a88cd0bc2176c07388c90a2a4ce445192a91176059c46740958122025c07385dd11921a3c04a93391146231434582290486189495287d31791090e46780bf0d61025e048801900ce1454954869d1146233c19180bf26ea230c82d91908123006403388cb1182130404888c504860e9c87785050d2a1a3c04b424391962304260824301ce09a404b4243848a233412188c71182177c92388c90fbe22fa048c8c10486231c26080670a0e39d45aa856300ce232c5f288a312f20242122c2430282231a121c8cb118200640338843114508a6298853b254a233a109d2631da6230a108c2110c02084c5cd8229001a1a9a114cbcf17360d8a109c21118f62f3c30080e70bc21a9c34f80bf1a6908460738205110a084443c8e21110508460738205110a0254440886f05ca1a1c2c085e10ac2221c007937f10f508160738d97040a17e443b924710f202544268880840b039c6cb8205110204b42ee83e91a821a9a102cd9701ce1a3c55191770a0a1c6443c40e781ce23c2078c371140e0ac40ee8c2704fd039e102821111ea039c47985f7144a2edc6fd860511de21d42c385f1254e22f2073c21111ea081407386050c0e1ffc47740e7914e0064033938f040a084447a868d01ce03c443a858503e60bc2078c0f111a2081410888f52552141400c82430afe19842d585ad0bfa0e9c59282290f32136c47340e7840a084c43a82430afe161c07388ee848708142f888bd1406084447a88a701e2234400c80670452003c5ea88e8845318fc114423f8b12039a114c2031939084e10980f111a218fc10888f50d1a08142c285ff13720b1c9c88e4a8427081410888f50d1a03c446882b1056e08cc43a92cb0bfe07cc13e92a7054d084607888d1114e08443fb88f28423))))) (q (q (q (ReplayFast.packedGroup 6 0x87c00c8a0f154e2b6c571819b15c228148828377133a0ce4158819d0476424c56f858518022b74521891e833b0cdc171819d05f90dfe061850b1c39087e8db821f0a26241c26091b70a0a01ec73a885e843f0a4c48a86a90aae46dc10f8519043e14ec073801926720c8c48c83e9129a403a10fd1b70a2a145c1ff80c30d52155c00c821f02660c8c48a853b1d51090614b824116f50cb64848e3700cd0a6610b80d6827b0ffc2f440e9868a43cc09e837125ca4d3c14c80e90a8e0cb21bdc6810b021e5451b837989fa4b9200dc1c500350dae98f816683df07bc90b930886cf3d7c1168d8c860f006444e91330032227492f88b480370c1c00d435b8d3e0dec178435780321a7c2e94353974a1af21a8c18f0a190d3e8ad80e71362101a02bcfc31f9e3f3402b8d988697064450443499aea359c3558d7086830e9c9ce417da69e4b9424b834505ca0dc41b98c6721e603a40be82b2867f089411f433d8bfa29b2032d0ed23ca0be200ec01d00c9059e00e816680b3007402c411d803a0472196c01d19690c6600e8f5285d3007422842c5803a34a215cc01d129d0ace00e92ee84130074104401b803a006a155c01d226d091e2a78a14845304940b441e98d5207a411482dd048e372c9e1833d1739091e35480c307fe07a4159822905da46d4346801905721a5434b822d05ba0aac2898a1f103e20b41628319048e17e4701865317e60cb2123c3ff0b2a426c1748bf3048d0aae34686a903d2165411480c307fe1a5c11682ab05521aca176d27104420bb2114c01900ce0ae453282b90452319c4ce42298d52030c0f493ab0fa208a4562433d8d5207a419582b90032065c1af93c3065b1814196858110f60cf4507926515290cf69d5889d0be22872196cb27183e393c4f1432b88224a9218cc8d703362452155c6a905550bb63468be885d325b4426896285731aa46cb81e884af508c65f825685671aa414942ab923e030c1ff834a85534ed43e8826f09490a6e3468697254a18949858bc88527446448f41e9923a07a448380c30bc24a7c48d41e98186247448f81e9156224520f4cbf7123d030e06181e91239099e0f184d683d3247c5f382b903d217e434691150d2a141413341e9923e2f9c15c868d222a1a5428281e904cf245c47c938b120d07a6346911524e61a5428292c9069e1f4431281e91f4a11741ca822d086907a648392e708f1027e04f8a208187030c48f40f184962f32061c0c311d21a3488b88d701e201ec48b8907115a130434584d3123503c600c80670d1a4aa4282801903d20254456833b1d4221ec2ff80f083d3176487d81e9043e0e6406e421f9be6217a0f4d111120d03765f280ce8187262407340c184ba09847a7407387fe1f8a020c36f1e71000600e817d02c6037472486d90e1e0684637803d00e60004159821e800305f40b180dd1c921b6438781a10ad2000401e816302fa01cc1b880c302c631bc0be803d00e607a402080dd1c921b6438781a10ad21b548ee87910da647b41108c9d044e03020f4c17d02c6037472486d90e1e0684369917f007a01cc39f8539068207a2060c06101ba3bf476d8ed5052e03042f58468818705f40b180dd1c921b6438781a10da600f40398c3f018614e48bf806103d24ffc1a0837f23da3b7a061c01d02c6392436c870f02fa03740d086d3018614e403240c382fa058c06e8e490db21c3c0d0853902fa058c72486d322fe31bc01e807303d20d0439d91ed1dad010600e817d02c6392401e8073187e018424b80c303d20a6c1b84001803a05f40b180dd1c921b6438781a118de00f403980010082087e29c8d2880830acc1b883410f6247b4771400182c631bc0be803d00e609641ff8041056600041b84041803a3924369806101ba00f40be8d290182124c80a8a9f2019000614b8293000243dc7d8400ba376099c15482d10016304c13e400b85a246dc07a804124e249cc16b9235043e10bc319800b126a0aac7eb8647203d0aae32086431fa50aa613382ab21b5010613391bb236e49c41b68a8d2012436c16882ab1ca6010415442aba59642fc0b78cd685533f5412c8e5305522c340e8821f04f90aa607a80010f8a0a2c85f8c5d02c2335a133d27105a20aaa0ebc5dd01cd03fe08982ba815f499404840998552039a044c2e901fe3862043c47702ea0216081846e803b0074391833e803b00741768099019e02bc196809901120214043830f06c6075c13387c9100e1fc41a28fb51cb20c6440282b71fba0a7482543198112021c9338801214e200a133c32d03ae099c6f687fa84cf0cb40eb80870655075e3fe8267103102be0eb80af0ffa099e8d287f2815f00640eb80af0a620c643f4833d0fcd075e19687c2815f0cb43e1879f065a075c057868313a2021c1b187f306923ee20ebc32d06a214ec3e140af865a026404286f704ce42bc1b3825326be03440a7852d05d61a3c0a18fa50f7202bc0eb835306ae389c2de8e5686af1aac40c880706761fea1a9ce7109fe382a057c0990dee02bc3534351810e204c422832b11890cb600c869f06590bb604c82ec8503003c859409981320cfa0ebce2b1d0216f473640998112021404386a30d42026463e81d71909026652486a10d46028c140801504ae026406a84588503452404480871952341c66882811a150bb60448085010e) (q (ReplayFast.packedGroup 6 0x445c52d81b7259611320dbc019026607bc4d78783279a019c2ef8e09159d06562fe92a9027e145c073800313b64a6c8c28cd5103d04fe34f813f0df204fc0ca92a90d1a2f149e1851701ce144c00c822f103e25242ae84a108b64d2c73d81dd00224cf463381b6845f000c09f8195037a2f1412892730d1a445c0a092a90d7a0ce428b80e70a26003c0298019259608b4115845b0b5a15fc065807700ce08bc5ea88b6845f3a842ef88dc832b04fc954868d222e050435e85170a26000c007869f0af22c746fc8a8d140643b40ca835b0b1206ec0fe41958466169c353413f8d1a445c9548bc50d1a1af4289851724e604fc9da92a5236a0aa41ec837d1cf608ba09fd273178a4f0c34686bd2552145c07385130006003c00c869f027e212c2bc826f163a2a340ea821d0b960d6c3da81ef128a48bc12893cd15d606520ead1970466075426e413fa5524f0c34686bd0a2e039c00182470af206bc6fc813f245e4b2c8da881e848f4aa400c93c30d1a1af428b800f0d3e091c2ae81ed005a0d7c0ac4247a4e61a3435e837d045f2de42bc413f827e11c49ec92a683db12844ff40cb90f2491c43b405b9ece09847304013801e08c40ba815880074aa40018013045649ca009c0030a2e004c8da89450d3e1a343fc867907ea00b40079273043a089c1a390df04f209bc06b80fb035e0562009c0030d3e325c001869f001e1a3428989cf0a2e039c009881f00830f6402d831f0c0211f2009c1fb0007000c16992a9000601042a78012808309b434680d7052a2ec2009cbc527861a3435e869f0d4e1804810801301ae04fc5d84013a7861284009822d24e5004e28b851307b20422001c00f0d1a1a7c065827d0006004c2bb86bd178a144c19982568027003c2a882468007032c00793c1255207b407a8579045e40f400c92a90a26003c06593c103da03d42bc822f17ca14c46cb80c704fa014c346869f020a0a0412b92db24e608948bc829912162354001831b12d642c44b04003803204cc063869f04ae01041df80030b66392a001c0e701b2032419a80130ff215fc1d482f302fe4d9c0018293090a0dbc2d082b31e21010607380c9066a0efc3fc82f326ce01047f342998a6248cc02942939fd2102c7f2422f80fa144c1178aad0bfe2d4a117c601089907b6954851327820324065827d045e0a4c0f6831707b10a4e346869f043e1fe41978233155e44020f6d3c10213207c07340cb8d1a1a7c95485170a264b2c07380cb045e0f640f6810904de207c04d91b50d4e251414c827883db003c346829b03d9042695485170196144c965822f07b2039c084881f128a46d2117c00f0d1a16140f6c35b0465042600c813301ce4b2c1ec881f153e087c953823304e6172c0f680118022482c0848d6e802300446b941eda55a26bc0f691d50bc23c0210fc68d00321a7c4ff42118a2e039c0118cc9103d032e9548259264e2f3c0658a170032019c04886cb00ce144c28b92ad042226ba037c27d00de087c0ff887f0422221210fd2ad135e1e0c53393cc8077077401d4213893e467a102c0210046164a0c9ca7f09b9030e35381b1010d0256164809080a7025446b80530326030c07393391232213448b911706821a3448f4193a36e144c02980c301ce491c4834053832623e402982930d52081430c8a03122d08160d8832322f60d542f641e9a726039a0c9c193236e030c28c419380a6064c62a88f88327014c06180e711f22d8c99c832318a24f4c10990ab040a07a448e8c0f1836064c60c4205923e245c1028b29184a308400b89e6840b030c48f8127040a087c9798adf13c6307c59382e524e9087e48f82bd14ca1e32109c0c300a619cc34f916b123e155c3198083102e08bc4d94205840a283a061c3ff0186087c10991b70a2e0d060a08915123a27b448d421f812a087c28b91b711ad087e4568213236e145448b83ff018624548db8505120e087c6ac8090843f1304029861924d223e2109c09511ad08164c3889d24ee287204ac09500f506762ef80e6812b0674102891f018622b4954891b0a0a07a448b887b00a64cc404a80cf1406144c47c8bbd120d08160ce887b040a078c63388ac840b246c48b88ad02821fdc48e419d833a247c34f81e92042245a0cec19d1bc24a9c048419d8bf624741b588ac811f078c10940538032087c02988d7011e21ec0ce8205122e050448e885f115a0dac48f92a90a26241c1a08be4811f087c46b819d040a245c0a0891d056e0ddc47c808f0a26148c55180e7123212b4235408f90be0ddc47c808f043e235c10289170282247415b8259003204cc6f9800920be02ac94493bd015a031c064845b12360084011825108aa18dc74e4377833a081448b825910be00641bb89071be64e9442f8019033a081448b825906ee37cc2fe821f00a638ec8c943778a260f4492c85af09ea13345358c88840b087c00c8053115a4eac102891d1b2e21ea102c019043e014c46b88ad03d2081217ec3af01cd08161b5891e833b06740a0820503d2245a102c8ad123e08144d892e485c70dec0be419d923a0674102c21f11ad067648a819d00320b8c4a88a1d0336081406184b105f90b8e0ce891510be0b8c1bf42fd8a1615ca171c19b06d628c454a419d922a217c0ce821f11ae066c8828339068a247c061891d1b9612c493f419d90be) (ReplayFast.packedGroup 6 0x13cc28c405b9b2e073c346869f003206840a0805b010607bc1ad8003223208cc1368a330c5607220f7c9cf004e250417c85930dd9073e34686972232000c02d822d163e0726118826481d74f3407541ad83fe01dc3c185dd255904fe6ae82cb130a093a041c1a10d1a4454073805b00a605040418dcb0a624aa42828d97098e024409f910f125504fe00c8067221e499444040838d1a44540a081a100321a7c041897112b6450c65c909b040a04fa041d11919821a3488a805b035a020c00f8a50835b06843469115236a05041be40eb83fe03aa02dc68d222e00640018d970d1a016c88a81ad12b608c40e48fab020d07260d081410d1a365c4ad805b24e644541188c29094a073c11987d305e2072440a8434839f0064013822b276648c421a41ad8462016c4ad8d970d1a30a418681ad0cb22e7488c81a1000606e45ab41ad84621a346148651035a440202dc68d0d2a1a34614914f00b6440432c81ad859e486a02dc1a10d1a071c26481cb12b606ec8ad86b7229e18b4614814109be06b40b080d723da365c34f8193236a000c00c84a500b5072e34f911b05e1016e073823316ca3eac03e914300b60ea4179809710fe072c18a81cf0bba22020e7cf811c5a318c7a541cb933221344d041c7800614620ddc68d00321a7c1dc81ca8343068459741b79e9e387c12e8f5a83430b6c17689f3176e17d43128b11254a0cac00181a1065219e42c884a5093e4e6490d8435086e033c4be85150ea90686952832b0aa612920bdc2e300cd053e0a7805282bb13240294151838e31c209fc2f90cf903ce8c78052819728a433e40c38a5e014a007d1b701ce1a945e181b10186041400740bb80b6093c04b406f8756039a032c3232441015e28480e6808b1e4c503401382a2014a008c2b7039d003e2bc851307fe000c6d3881f00321a4c664849f269600440338013105627fc00791f5267a3d5c0ae834506462b3a009c7610e3a105c395400f82a22792001d2a90a2e039c03280cb103e004c0658065255204fc2ba854f0aa2145c07385130006003c00c86a90ac6335454f8cc919c616cc017802d269649cc008806f0b2a116c3ff821d0d6e3854318815d01b209440ac81610176011402b841f082e36841778d831af63ccc1b783150481015e1058057106e3c6499a8d92817703cc1058f3b01763e6a079c9c502f606843868c3f0ef639242f18d9b0c8e3702037c68d00064aa428b813f00de33542a79117062225bc10f401384da04fc2a8854f01ae03cc0658065255215d428b80e70a260064009881e819704fc2a78551019609b4a0140cb81964aa428b92cb027e15d4289801900273324016934b002503ae548887681974aa428b927304564b2c032806f01ce144c001805b019603ac4e381b71fe23de473e81bb0e2e08940e18fa2837701bc2328281210906de03792a90006145c073806510ee1014140906c81d7032c954851701ce019496592730456016c037813f0a62000c007805320ca416443b80eb07d21c0c4fe845b13ed04060a086590c4a0fa44fa40eb8bc2177444286590c4a1c0c4fe40cba552144c001851701ce019496592730456016c09f8575012e01bc065829301d621dc2058e6108c60a0482b40eba4e608ac96580e71cce3db482e80eb24e608948bc8f9b075205e41f340cb882e271c2008e6f1ee63fbc2338717038608947d0405b8196016c20b84011cde3dcc1308fee80b70a4c02d840b1cce09847b640cb819604042028fe71ed2098473241019fe23de41308e7c819739ac7f582611edd025e04b8f3f1e8e101479c4097812e3cec2058f34812f105c2008f4080cb4aa428b80972596000c954851700de144c8f283d900ca025c92880c704a20364346869f00aa34540798161027e165400c8b25001e4564418857501ce1aa42b1835703de20b419292a70b4e08cc0dd835b020216cc0bd81a10e1a1c4461f877b06ca39240658a550bc606dc1b782b5069906de6d0840b1b39032e39b843d1b3d025e03792a90a2e0064592851321da04fc2ba801280cb4aa409f85170a2601bc41885750a9e1544001868d00ca445c063928907b2050400c8b2523ca039c3468097280649cc1158225235e094406581ff00ee1e0c2ef89ae812f0504073868d01f649cc0db8221235d019609f854f0aa2035c03792a90a2e144c87683d9001e1a3400c869f173e437c2d2806503f901be04b806f001e1a345cf823c812f01bc95485130a2e04fc2ba854f01ce006404b8105103e33541ae821e812f1a34954813f0a26145c2ba80190d3e021c953809700aa08bc84783de845f01bc06392a90a2604fc2ba907d106209b4007868d00324db41ad8195846602760338de30121025e954813f0aea0064043800f089901be9548513027e15d42a78551001e006406b806f013a025c043844c812f027423d81752696433a037d2732552006428981950266145c09f85510a9e035c001868d0d3e0aa404b92cb045a08ac112807d045e20c43da8cdd04a24ccc037422fa4e60064346800f00064aa428b8513027e153c0ca82a9012e0894115822d259604cc2368a9f08ba4d1c01785d504a201ba04bc13301ce08bc00892ad135e4f348ea85e1012d08be09983a7106207bc95689af279a42840334195a55204fc28b80e70a26000c007868d028217f40ca883124e6))) (q (ReplayFast.packedGroup 6 0x1e2216cc2d9020646dc546818f1786490499c922516110a6e99c829a85b346dc28a818f02064ce43e384eb1786141488c852504060a3416c81d1069a24d4491926f11fd0b6675d8e6b02c63cfa146c86510d221ac6158860823f14cc493410386460a341c491170cda46dc28a82d9009a445c33684f3023e0c8c99c818f236e145409382c314d603f42d1810324390a3688b866d06464ce40c791b70a2a2f0c86e83fb051a07a208fd3390646063c5e182d12376047c86d43679eda3de41358f72859f0fd401682ce86cb19dc280418f8646063a0d3c1a7048207f41328dbe834f069c6e3826b1b9d0d7638e872b03fa1d821adc35b048207f46e2435b9baa07bc83141a7848e095c82e418f86b6069c0c7838286b749cc5e1835b0bda002c067435b86b61a5c336939a86b70c8c8db851524e231449c283578f8e0d561aa833385260ccc8084355852636a21a9c86f03c622c2043c175010e2e8a1a5c7c706963fda1a6c9230a7624da1a5c2471ff50d1e2a2853312510d06149901086733be412b8efc86670904806432f82da06e2195c43709423042194c74505be323469041a183424c0218dca9f04f10c5e1c2901a86230344885430f833a2f4a186c4c10d06199a176c50705fa0bb2179c56d05e6193429886c106e10c269ea811c85e715cc1b791a285df07440ce80e685db073c99541a583a241d2091c4f30196048c1ba81a51c190b7e690835307090b5e2a2920c85270a4c11e82651b550a4e1498dae85a709ac1238da883b307648aa42cf830a45520e9cd6f1d86074c76342b79ade3b1c11e8eba84c701bc26d40e180de34fa06fc2b717ae098a05ec10322a902b602b91108153038406f8e9e80cb02b42a1400f83462f0c99c8323003202a400791170cd608440818c90801f02f40d18bc30646006416781b100ca041462d86a7001e180a167c1a317864ce41918019015204cc108ceab04223a8c3e38ea504ca3a9a108c1fd1d4d02f60d18bc326720c8c00c80a902820b6c5ad81330fa218d475583d912ce3a8c0fc8ea481532f0c0548019267a02f40a082d7255a019c9d593cc817b02a400c8bc300064ce43c183230346243c4d7819d017902a60d8857901520c8c8bd40a982264584353801900ca2c0419191b70346314400792cb01524944108415b86ce3de412b8f7281df03bc79f8f47047a360a077c0ef04ae09946c240ef9b0209047a0406987964e1407a83d725960f0c7b580690062048c0ba406987964e14063822b01924c4431b936b0cd60f5c7b589c312ba03140ad80c322ee445c519855e80bf017c07782ce80bf0f2c9c280f5259617cc077817507960f0c1eb84e900be01a488d912881df089411583cb270a031c064895d018a0f5c8bb9117047e1a5416684eb0abe03bc69242cf87964e14064895d018a45dc939855f1a4904466e5913502ca0344690410f92e20f440889339059e1624347810f0cf90b3e9c38100821f04441e183d7176a19d434783cb235e043c0d241118d1e0f0c1eb83cb158e00c408785890d1e04444bf42c9910a073c43f42bd9ab608f403e42b582aa27ea159cd5d039e379209cc1f102710aa600c817a85370c8c31a42999162075c459429384ae4072140c18b1a4109e60ae80c284eb0ffc1da426f87fe179a073c42901cd09ae20080e684cb102c073425f894e039a12ec4b301cd095e20680e6848f10640734241884a039a11ec41301cd08be20e80e68437103c07341fd882e039a0fcc40501cd07be20f80e683a7109c07341d187d2039a0e7c5e101cd056e28d815a82bf146c0af4053889e014a0a9c15300a507362298052836f155402941ad8aa6014a0aac15500a506863508052813f07e404f419183a2074a0b2c0431c9505660a081fc8287000c1354035807e00d209fc003143d0486021830881db0ac4076410d80063152006c69f0019040634f830e81d7385408640e995962aa2060c6cf01cd02ee0218956815b165409040a58b7227aa04bc3a30b3902061a280e906e501f60db807d1c6a096c721407d81821f3202dc03925a2096c0e2821a809b2eec279404380b6365c3468043015a196a021c0a505ea02e40d0867b0396000c06780190bf244640e781b90086013403e8651039a440203ec2750cb1010e34b883f0c5608ac1168003019e461405282f50172073c17b8143223206e42fc85f7034219ec0e58b9d00fa02040188ee701ce0e2c09f80bb012e20e407580431c26385c2058e18808718fc0218f191e163d1c794853d1e89010e43b80431e7e118c79e4043881604047668f091e2a3a2479085dd008503ae03b80eb08163c2470b825f1e4103ae70980c11e4902ee0738019270e1f1c2f281ad01d5029605280b903420bc43328003019e006434f80bb03b20cdc0ac8c29094a035c32c86b7011a14bc268816500fa465c1be40bb8bee0f8c056c2dd069607ba052c0a50bee3daa052c02f0042000c06781a1014a196c32c85f90c5602b40c8822f010203d40738cb907ee4b6c34b822b017508be07d9119037106460f78191173902960d0869f05ba0594052822f045a1a5a117c02f00420df465c83e10417145421b40a58042000c06780a5003200bc102c0b524f507f601780211b0e32e20f7c6b90d7a0d7c5ce41cf86be06443ee41c9a136354a0acc159214a043c16f40839776) (q (ReplayFast.packedGroup 6 0x8b464f80a52356051487e91ad02ee00ac7628ead1b96007414b82a1091e2c3c349801702163afc2d99394814b002c04282211d2a089c7488ec700e61b4c8be931b1d92070c7428d471d5a1d04005808500e61b4c74282211d2a089c74881c322fa351c75680a50d263b1c06c80e30e8a479c1988e99281a16cc2dc82c11d75038e00c808504423a541138e9103861b4c8be8d471d5a0d7c15d40d9801602141108e95044e3a440e180730da645f46a383511d59029600592a91d8604940b484f91d8901ce01c8085045a35bc113813b1d2100e60058085045a35bc06c80e31d124b145658e40800f002c21b8515002e3b1c21a8ebb1ade0ac407280071d2a08cc1458a470b7227bc7628495091a43f47648ebf1d0a1d041ca8ead27660c54239820f187601ca003cec71d76001c0728085043a3a4401c8df10da633d4036805b0b66085409e8d490c863afc7648395014a3a648c590f7179e3e7a052d1512405016e042821d00b63a42036c085043a3a44763826f0b66016e03689b70d9604a474c4017810a3b1c6b785950282005c74f82bf1d760adc003826f014a16cc74a821d136e016a003c0e5010a1de43be917d0dba37c40038039191e3a4410e8e94857f005c74f82bf010a1a4c2ca8ec703de3adc3e391af0b0a087487b805b9d22016c74c42bf8032019c282852324be444445542a180163b0c0a390fd235a3a24762857b1d5a159c24d40179d8e021400b868f05420afc1168d6f03de46bc75b42bf84420212150c017010a02ce3478221044e161496a845b058e10ac1f790ca802f16547638085002e0a846b78221044e3a54748803903860afc16393d11d9216dc059826e858f002c23f42bf810a088474a82271d22070c01c8259058e07ac38d877d04de02942db8ebb18be3b22150c22d0109005e042822d002d0a7e115833e847f0884113823e8537063c4b44245831e2172117c00b065d086e0058d22820b15e40618105153e40ca109c085208e08b496592351fbe396c01a8f62820b411c0fc823d20562a346db40db83a2183c0ce90948127067483a40858016021485f927305421a7428a801900ce024c1148ffb017e004c0dc81331e5a3a9c7a6933d068a2b3a049c0850126403485f927305421a7428a901b01b6053c0a284ff1dc5036e005801900ce021493990bf037204cc7968ea7048a3d3429d8e368127021485f927305421a5c336868f1f4a030c0429273217e084a042c0852032024c806821b2039024e04980db12ce36aa06dc093010a406411787c7200d024e34d8085801600640428ea7053604140498e0124e20fec0c6900c8127024c8038105053640740fc81ef201a36ac965934301b60afc03240db9a2216b2049c105053602147538a8d1b5600dc5468dab02c20ccc1c9809302de3942049c00b01b6331c63786d504b24774049845f07b233a40a0829f0471041614d8019059e49c4168857919aa4034082829285a30b3c14d80851d4e0064938818d0af2335480642cf8a320a6e00580851d4e144c938829b201a0b3c07981e905424b2c0a18e511e5a058c0ba81d110c90b3e938829b201a144c9398293270a47dc80d81d106990a861a38316810b0214150927105350a8600c934b24e20fe4042429b953e144c66a91b525be406a042d00d003240740fc8085200d06f6665831a8363002c0ba882915962afa0d1c2fd09c1067e2988278831f063c0cf800b11aa24249ea88aa833f002c0c7891311aa26fc484418f8006003c56c801914c20b948fa82fe81cf145c13480c92475003e00588d5001e050403d88ab05c6242a007c01900ce2444455800b06d62352006ca9f07ea0e7416780c280170c8c0c7800f001601ec00688611ce622ba006c18f267249cc03d84c1001a22e449b82e5035500360c79339001646dc2828019001a039c3c1911081cf30ac073418f81ce0034007933924e624244868c2b1225039e0c7800d1222003c0058019001a26bc8e18926802f0adc7638d6f0f8e07bc75b400ba232002c00b923f01cd005e00b80e703620b6200bc00b01ce06c403d84c1033e024417381a3002e35640d5d27d1275005e43e8929002e24920d1c0e7036246dc28288b90e8622ba0cfd27101ce06c404889231166356449b41078f6a06f2073c0e707120b440d58013001a2e348f681a30536058400c836d020e0e141a38dad1e5e3b94071943d19ca067a0d5c38307120a840d5429b87060e2415080e7034631540d5d2732305063e073804303464f4c0c7829b03560b6600691b70a0a24243a189128537050402191b70a0a24c43a18920835726ec8db418f801a49c40a0807b11ee23fc47e88a9025b13043804103a4e204b480840e7801a46dc007851881671de43be917d0dba2c3c0598df0801b0c8c8db800d0a2a4b2c14d400da36e145408184eb031e2f0c073800d2156408484d91bb21b6437488c843f03121f3c0d5429b820646dc28a8127a4e20d5a073c12701ce4ce408191b70a2a221402182db0cb20a6c4ea938481cf049c8db851502064ce45e1863f01ce445c1e8868d04062204187888681cf18fc08183a7236e14545e18505110221f416481d103c2039a093c2d927a6040c16c83d1236e1454093806726720e9c5e1836f24e60dc477f8921125630ac49843719dfe24ba1b7c36f125e075c49a436f839e) (ReplayFast.packedGroup 6 0x3c0988103116e22cc61588ae826300e40368c2b00c1040e00780710d3a1454938836f025a1aa41a292e51ffe0d342a28125195a05741a88361026101c6096800f00e222c405dc0d927aa2482038c69d0a2a04b43549271001e01c414c81d700720d34972407180e2006434e80670a2a04b4938800f0176248c45781d12756040c43e40bb9e621a7428a86a9034e335411480bb20223ffc1658bf3065d069e29d902281771a7428a8cd503a24042038d2710d3a1454007820f07f6039409686a904360c740d3808503d201c454680bb06c6080c62a80be83d31a7428a800f24e2083c1fd81a7063a07a41b7834083d31a7428a83fb066602ea0d3c69d0a2a006442591e903d102ee34e851507f61a5c05d866d05ba13cc1d3938505260d5a096d2730259063606382cc825b01ec007812d125206340e889311172075c9d588870206069c49e41038bf6040a0d3c1e1010904b600c80670d3a1454939818d122624c409688b8831b49cc938893680df0474455403d807a12bc33480e300ce059c390403d80ce24f4390817d00d900de34e8515005f080c042400fa4e2069c34e85170006003c4b383fb024a0d2c6d2400f8d3a144c00c802f0422000c8fa81a70a2e158c01e806f00ea06346d48ff9006e089c1918f2b266a0464007406f842200bc34e85130a2e00640c68ee0807b1a742898019005e08440d38517031a00bc34e85130a2e000c2b18ee1259601c47fc8e4d044e00f419183571e56058c0bc885d00de185a108c0190d3a144c01781330a2e08420d3c0190d3a144c01781330a2e000c1088127a3ea4cf41a282db00cd00be1b4812724e21a7428b8369005e07a428b8fbe805f0da434e808524e2145c00181a7005e04941fd402f8d3a02140d781a924e2145c34b81a70cda19bc1fc83fb054e0d44017802d01aa1f1411a815f254e0cdc13b825086d31a7428b92cb0a2600641b48a8d14550da634e851724e2259c9658513003228ac0d7808506d209ac0fe901086d301c434e851706ae099480443639fee09ac7fc41278d3a145c093436182d206445864311862246721abd003270a36a210dc22704350d4654f8cd5018504be8f8812e867f0abc069812083e31a3c96a410783e2041a156c68f158d0a5e14b82fd05590ca6723827d019d002e00583288567002c159432f80160e02165c00b05950c8e0058cf68453002c114431d80162b2a18dc00b1051050e00581428203002c08040f7801603da097c00b025d093e005824e862f002c265413f801604fa0c8c00b03210c560058a3281d3002c074431380163302187c00b09350b3600582cc860b002c90442e980162ce2170c00b06390496005812483ef002c0fb42db80162b3a16cc00b18ad0b460058d5c859f002c70042c1801642ea15fc00b131d0aee0058de4856f002c3e042af80161d12156c00b134902fe00580be8543002c4c9429780160c1213ac00b1e9909be0058faa844f002c404420f80164b12103c00b14ad07ae00591e683a7002c5b541c180162dc20dcc00b11a906d60058b5082d3002c1b1414580160b8209ec00b06c104ee00583688217002c0da40e5801606e2071c00b11a5036600588da8153002c42b406d80162382030c00b11b1016e00588de80b3002c471404780162df201cc00b11b9009e00588a4803b002c43940179f463d1c77e8def208d00260058a18800f3b1c01c8085000e3aec004822b015210b4748842f09e23adc89d859b1216470c4904009800e3aec01c8d6f0012074c0f785191d6e06f41c988310aba3b149e183468013002c6b78061000e3aec01c801d1d3e011c00492a91822120c25092c5024a3b247448ead0c860162004c047003a3a7c6b780071d760214349801708563adc6a286d30db633d48be877100b6002474a821d00da166c7484009803a3a7c6b78d450daa47740038ebb1f4a3afc00c8c9f040e16dc1198ec926c2009c12c8d43192e002202dc0071d76007474f8019193e09bc09e859b0c7e190c748805b1d923a542509361239e2cdc01389f91d31011e005801d1d3e35bc0728061000e3aec0428c9f0b661a3c1f78aa308563adc6a286d30db645f43b8826f027a166c3218e911d9208742e08e9502160a2c95891cf1d0a083c0e08e99062a3ab43a08ec50302492475f8f9f224e2f3c8c54007803a3a7c1f28047000e0ada023c01d1d3e0214112822b01523a54748828b0b723d64393877d04de166c75b843101b23b0a01cc0390152145c76180471d76036627d84f71d0a43f47624047807202a41348085044a3a541158e9103863b1c7d291091d7e3adc2cd838f008e036438f87150d9a09d40f5845f279209645b240d9807202a41348085044a3a541158e9103863b1c001801d26363b249b084a1284a3a146a38ead055e02ec65640a9810a089474a822b1d22070c00e8e9f05163b1c96580090152098465b8ec9014a4c8464785b324723aea052c03f04c21c7c68e86cd0e6a07ac0e791c68073002c001801d1d3e35bc03080e5014a145c76382b703de3adc3e38393106232ec2d9855d1d8a04947648ead0c860ba200ec085045a007401c80a583a601ce55182ac8073002c042801d0f3208b46b78ec7002e145c15b81ef153e3adc1c98cbb07b20c4c06a80c90bf24c0a00ec08504423a541138e9100e61b4c8be80390386)))) (q (q (ReplayFast.packedGroup 6 0x2a7c156810903664b2c112822d045643642eb85d50046127433b80a700c60a5c082826b03fa40e2031c00302d2018c0388265020a3f047b48fe704b60a82038c16900ee0a84817406382d201f41509028807b3e5c7cc82651f3500ce007802d001206a434785d9000600cc54f8109040e08942eb85d526660d92019c00f00124a9c347802d004a05b40b7814d08f6180c5b48ab70c4e20fc32c81e50442017491e402d80121a3c2ec9177004a00b49be83d92156028c0208282805b1a3c0049177004a17641ec8033005a018a019c68f001245dc2ec8025063e4df45518a8d0352448401990f704a20a740ea4033801e1a3c0049177004a17641ec831f0352448467c8aa3035e000c0cc803304420b1c075936280670c7c00c83d926fa38bc1d385050066004c07e403382be34fc30c890a805b321c0804009805a2a8c28c800901ee08bc18b84f280130214551802d00e2083c18e8019004a1a3c5468cb92136354405d8033031600245758d2100261a9c84781b31042180a019caa3041e00b418e8071151a02ec28c84e51072009465c808502c21a3c0618033027e272c15782951b9600f404d833103d6072413e4033801e2a8c107831d151a02ec6a88025213620e465c81470d1e16cc10d863912b20dd42eb8b61039208840198055068e294c04a806f212e274c8288ff520fe05fc18c4095811639b47f680352101022e132823d1ba90216551802d00e21464107802500862fcc10d8441010a20e484d84e5018606140af40859546146410780190d1e03dc39489ff021247a407a8317010501c603885f9010a03dc2404085841e01c4021821b23c633e2038caa318aa00b428c820f063a009434780710d3e050c09f89cb17360c5410f80f900160df40ea815d0b86021203fc2bd00ed01c60168aa318aa1464107831d0d1e086c31c807101ee1ca403f815d024501fe00c872908f60ee405340719546083c18e821b005a315428c80250d1e06648f184e52156018c0c982eb058203f201ec9cb01d200ba016caa3063a14140cc802d139617bc01e813d267e004a01ed1231b9500b60168071043600f42fd930105aa195a01ecaa3041e110410d802d00e20c7428285b3033218e403f842b07de00f400c8505006e019c494808b118a03c404f811324a6004a045cde100c101fe00785050d1e173c2eb86770b1e089422b843501860e9c8f88d3f006d01c604590aa805b00b404b8071011633e2038c00f1546006462a820f012a0c74282868f03320b0431c80710ade027403f89590ba210ac217821d042a00c407f80a080ff00645b083c900fe10d42e28194813b14cc0a74097805a2a8c62a85050d1e066404e4095801e022c00c868f0b1e423c1f793228117003c107831d0d1e19c4080916314820e6c2ea822525d100b6007820f063a1a3c01686750202458c04b8a40805b2a8c28a820f00320094347808b12821d540168143052a0df411985c521fd00b6016801f00562a8c2828199179a053c99f8094813b272c15785310ade17ba04ac1f70129022e5518019004a14540cc86a701160084011809d27662a3c02a831b0c06010c05c80cf01f90276045807f013901c600c8070807b006401e409d8032033c117816f013a0172045caa30d4e006401285150d1e0614174826f0116196406780b3086a20540ca40b38032423c1f0408b804a180a01ec03d0ae500960078aa30d1e16240128269041e022c35290ff0166061413740b3801e08040a080b302722e449718030804b161455180250006272c07280cf0ffe000c34f80190b121a3c28c800b03da05740f88085a1fe09ea012c1411546162434780dd0aea0094167800d12b10096551868f01ba45dc0128505020600640a085b30026038422d83a71a7e0212070c5fd003207740b980e1030d0096012816b12fd040e00780dd0d1e45dc083858504aa06bc14f823f03321a9408181f10212087491180fc8207003c35281070b0a095400c823f0d1e2cdc52e845b241e03f60b480bf134e0dcc00e40dd801e161400c858902822a8c34780e5041e022c35280cf13fe256205dc00f06ba458c8f1409586e60182042c1b900ce22ac4898167122101c6030806700e2249c1b5892880e32bb483d899e80df0ce46be406b8c5e127c9e1402f800600ba01bc5170a2a2422017c2df1b95003e8f6806f00d60064007802f028200dc93881dd00e2037404a40718d3a14540ee9273003201c2035c00f00de00bc01b92710d3a14540ee814124e60064035807180ce0a341818119031d01ae007806f005e00dc1de921d03ba49cc00c814f00ce0d1c41e4037a4e200dc035807100de00bc0fd8141054e0fec163823680e30a4c04282d306660d5a035c03701920fec1aa40378d3a003c28c806f02824b2c19e8036805f01bc938806b005e3dac2d880fd00e24322017c06b00de003c0a085fd005d01ae037927124e60504007869d003214541e3806b0bfe1a5c33585ad079e10c411a823901fa0b848ef802b032207d418d815680d701bc938869d1ed601ac2d840718432031c9c2406f801e01c4938812d017601bc45740bb8d3a141408180bb055201840dc90ef076214fc2fc80e28207040c0d381310175069e03693d5124d04c600c80670d52176c307836b204e018418881a682070064033817d007101c6038812d24e2) (q (ReplayFast.packedGroup 6 0x3c8f48286801f002c351866d0cf625c48bb86950a2a003c00480e50c3e05241378014801f19b4007815d22ee12fc1a3851e801f19b434a84e70a2a005c00792cb046205d48b940178cda1a5428a867b00161a8c8da806b0ff1003e33686950a2a25c4084400b801601d4001869f002e025c37c800f0a46010c354808b00c1005e03a80030bde003e03a868d00321a7c00b800b0a4627fc0248075000600c4072868d00321a7c00b800b0a4627fc021809501de026c00785a500bd0256005807500061a7c01880190d1a005c29189ff00860aec04a82cb03c2069204bc0750016005c021868d03f617fc0f98be5012e0cfc178800f036e052a04ac075008600c400182bb0d1a006434f80170016148c4ff819d059601262c492d5021e00942d640318062002c03a80430d3e40845b1852300061aa4024808b840621f44938343033a427a024c031001601d434f902116c60124454809110ee4cc448040498062002c03a80430d3e408403d8049116e01de0488055808a2212024c0491bda0242024cbbf10dd00c603a80030086002c5b192a90a0a0184071806d108249bc0dd819e801700640058066802f0354069813d2269002e024808b00ea1a7c00c868d211e02540278017001216cc021800305f64aa4965802d21464e1402a804109ca03141898ac70642002c018814f00ee0acc13e809105920b9c39e8849134e495c6d1409580ea1a34045801700aa012495484eb0012010c00180ef012217bc050809d1b961aec5dc9135036e181406b809504460aec4978aab24ca221204ac0ef0086000c1598aab059202540e7892d11624cc406c409d80ea292c118813c812b49944974049802e022c03a804906fa015603a806b043d012600b8075003200242d9808b00061a7c3468035259600b4020804916da032c190805500ef09f403b824f00f3386478c8f29022a3c2a02ac0750d1a005c00c804101162db419080490d3e032c01692cb006a00242d98043000601e415981fd1e2a385c7938f0900aa3c8203cc0750d1a006404580170082012401692cb006a00242d9804300061a7c065832105663c4478d8f051e46384402ad1cf0512071405240498cf24d6441a40178116027404d80750086000c04a92a922f2006434f868d00f2423c4b8804907ba072c8cb804f00aa09b40d882c1028a0c4c1b78203002e375a04ac07500861a7c3468095215625c41e980a709ba072c119826d05c20b3204ec09d00ea4aa48bc8505011646d402180030d1a028c04a89710396029c07280ef06de0b4416582bb00de07443c682ef02f2373c7d081e104be097410488ae814f01d4021868d270a031c06282cc812b01d48da810925960252051c0752552022c05184eb0135028e03a808b00321a7c34680a102ba03cc0e5908f21360f7465c8491232e0be4136867d255e0c52050c07500061a3404fc231001502761d3808b013701d48da81092552010c001868d067e025c0ae81b7031a020a04bc0750d1a0cfc001800b032e044204ac07500321a7c346847b0772112c19f408b931201d2042c085011641cc1208dcc810b42446ef825720fd01d605f80910032468c03a407d80ee093a034c97501bd019628b8efb00ba0c2a023c0470c2a22d2023c0470c2a2602023c06900ca18543078605008e41c400e4065a756185403481c100d2183c30a806480d30b9434093b90b7628dc1bc866680cb05040234023a64a0eec004802307fa336c4aa820e8047008c07a82be801f01a4007406382b6003a02ec83f001d0106112800e807b1a4c0074035845a003a019c221001d00b6115800e804b08740074023a56e008600491e90131007e34792ec802b10d4084400d801a09941208d6a801b008c6b940099546002415b80e50006008434791770bb2009400a831f151a0b3c2ba800d055a487c01680c112b2007c02a8b60803f0f6400c801f008238ba016c00901f204d4085401f800600640608639003e2f3c13f401f9af204cc128801f024e07fc003888706920904011c2571d7900860c4813a803f04cc4d393cd1d663abc74d80071d063ac424b8641051e060407682aa802b1a3c551800901ca17641678575001a0adc08480f51c810026007802515461a3c2d98009000645dc2ec802d00664bfc6cb805d25960894116822b21b209f40118a1b0cee005454f8f9f0bad005600792cb21b20084116822b04fa005400f82251b2e4bfc12c8575035e06a490f800302c2030c0af8249156e00d4250807100c60d9c032803d1cce04547f4407180fa01c40fe81f9206501c68158265205100d6007822b045a0894965807100fa02140fe8e551ec240c401a8fd8810b084c824407d9f2a397c7b281151fc101c6032806320ca41a48358fe91dba060c15c4063860a073c49e88b7068a01b202ec03315461a3c00485d90aea00b40d48003004a1414084816d02de018c0df814d00e20fcc8698df700b901c634785d90006018c00992ff22ee006473d8de9042e08cc0ee818700ca34fa031c169017e01f403181fd048e36ea031cdb703de411a019c68f00121764016917700060094019816900c601c40b780bf08f6019403ed02b1b6609048174071801e018c004803303522a8c2ba868f0bb2089486c801f004620d433b812a80c7003c0048003006605a40168aa30aea1a3c2ec9177004a) (ReplayFast.packedGroup 6 0xd644fd802b270a031c1288023005e005c79382651e4900f60108001005a1974007800d09e61a3c00586a3179e090c5bb803f259600d400c8007050a0d644fd802b270a031c128802308be005c192803d0dc61cb441781291c1d00f60178021000200b432e800f001a13cc347800b0d462f3c1218b77007e4b2c01a8019000e0a141ac89fb00564e1406382510046005c01e91ab056a45dc69080410b6634749908eca8093002c007800d005a0d64000868f16ee0064003828509e627ec015803f004219743518bcf04864b2c01a9385018e094401180410b66005c03c403f805e003c006802d09e60004347865d00161a8c5e782430042001c8bb8b77002e03bc168807b0566093c0f18f791ee6095c6c6403d805e003c006802d09e60004347865d00161a8c5e7824306b22ddc00c8007050a008400b80d501920b1c4fd93850f6e00ac0778251004500be007800d005a13cc000868f0cba002c3518bcf06b21a545bb8019000e0a140108cbb01920b1c5da938528420752016c00d00022ddc347800f00161a8c279802d072600bc8d783d7176a5082017c00116ee003c00684f3005a001c0de909b22a900b6007800d09e60e9c010800700021a3c5bb9177002e002c351802f2042426c01680ef05a20acc94e82d88063003c00684f300021a3c00586a30326169c9b6402f801e0034279802f021e0002017c02112de002a016c0010d1e003c00586a3009e2e8400080412665008e00380010d1e45dc5bb82b300f9008601080230282003400380010d1e2ddc00c8017001e002c2798973213632e4016802f0cb2189c31482a301ae03ec027804125c100be0008b77000e002c32880330bae38340ec81bc805b0004347802100462ddc007800d09e6010c003801922ee196c32980350c4e0a8c2af8839069d008e003801900160a141024021801a001c007800b00422f3c27985f923fa1eda010c007001600844b992888043003400784f2801b001c000868f0d2a00642759365009600540008b770032001c1618a9f07ea332413c80d30179001e000868f0042002c006814d0292001c198802e801b002c0a68007066200043478b7722ee00841c2800b17e631541a38203208a47c4187400780021a3c34a800b002e003c35180cb09d647845d04001802e42a400080350002003401692cb00460fec003800b007a0b2c343803103a23dcc7378fef04c2093c4b982d90576181c09b403d8002003401692cb00460fec00b8049007e3c247938f3f1c2e010401e403f8002003401692cb00460fec00b800b064a09947098f071e4a43d401f82610c8e0104789820d0516070c0948dff195e32dc78e845f1e7a1e9c7a140498002003401692cb00460fec00b8f411e523c2c70c80411e32074408a403d9e2a0a2c0e180a527d100c60ce81d7057605041684023801a000400780c9270a0132006c00f0a2a13bc5e0800700324d92003c00100164a9c003804f001a1454327869525520bd4125866b006a089c092802d008209340ed832901a209cc129400d8002001c884802100162fcc00b92cb270a05d402080c5019213ac3778d21255218ec11380cd025e0d1c7d440078042003c00084ed0a2a020c06280c91a42048400784ed0a2a000404180c50042032469084f3001601044b3802d0032014401a8bf30c76089c0038fa9025e01c2003c34700410006007800b0d4600040038019004600f4006861f236a2a7c3e3923919aa0fec17b80d3024a0a9c8aa833502c213cc02880cf04b20d1c1ad8fa71fa241bc73f8ddf05220542006c007000200341c28030801b008c01e800100160034029835f022100360038023002a13ac00b80ef007a0034000800f0016454c1eb8a690cbe080c0248085023e017c16581d10125017e5e6800a8093008c006800b179a0122029c00d004600f400781cb002a0064000805f1a4203240358053009101ae275801700164a9c043817518d208ca02fc007001a008c01e82fb06de01bc0428053040613fc83a4053801a001c00a801706de006403383a701de002c5e7810d049e3bfc1684023800e0262006c00700162fcc0118017001a03ba011c019129900360008043070a002c5f98141000e0b2c168834703a2075c83f40078002003c0058515255213b45e084ef07763044069812501e202f2000c02304f23e941058053004609e47d28021002e005404280ef013213ac16581d101620004090800c8003001c6e480011cd5003604c802304f23e9400b80ef004209d400a84eb010a14ec43082cb008e07441d380190876002c006816300be023423987d880bf218400588fb04064e844b9824e80a7006401182791f4a008400b800b00a6073423880ef016a0aec13a82cb0406036a011c021002e008c24f81ad0946017c077827505960744023908320ee09046e8405f8a2a0c2a011c021001605540a9879b0abe010c954851519aa008c024c51519aa005c07782bb059607440ce820320e9008e9548515001e1a340e580430016055401080170d462f3c37c8193046609b49e8816501de490c15982cb05b207447e340218026002a00bc00b0046004c0108513041e002414081210042145428980170012083c1fd828100630d1c0424021801e0082011c00f0062008627684ef00460082018c51301c9005e00780170a2a008c276401781ea))) (q (ReplayFast.packedGroup 6 0x1604033800f05ca004c186800b0086019c6cb93ab110d004e000800b0022003c0218067122600042c08c6716fe078c26381a110f10046007800b0086003449880d9008e4d3a007c00d1162003c00088aa801f16cc00883a705fa0ec400788a88023002c6cb8067011e21ba007c00b0fa200d42fc863c801b0504005c0010032002c007800d0022004c48984c1002a22e403382e50b0a06ac49b40158002244c2608067110e22e4172893b266202445018905004a49f413489368027000400c800b001e003400880150036019c009801700424cf40b880ad0cd61762010c01705ca38e43fb88668027004c04880bf05ce0dac43783271169004e010860912be004a012c4c100ae098a010c36b1169006e50b800e8023004400ac00b127a003400c8067116e0d1449c924f02f90046000800b0032003c0068011002a09643df891300ce165445c8be50b0a0b941d3893712761384849927d0236045c262801b18cd005603388b90002221c48980451ce60244067886a80230034005801900ce00441b5886f115e3a8450280bf019e214a008c01900ce0034008860906d6260c4574011801e16144998925008e260a006c00f001600442ff92a700b2009c05f85850d0a003401c40118032002c02c800f00ce009c000801d037239cc054805b24ee024435186f900264c64071400f8032019c00880d9001e00740f18c67004d003e00a800f0032019c01080910076281a008c011002a003c005801900ce009404880bf132900960088021979e0052008c011001600640338021012200940158931275622e2015c36b06a601a2012c87f110e0b8c437402180ce281c1a9836b008a221a00ac011001e002c00c8067002a0084012802b06d622c2015c56302c200ac45487a505ca0202015c00106d622ac78b938b116609a402b40258002244c45c893100471a2c26084d3127500860058021126224a4000891322ae2412010c0010032019c008801506d622ac18488ae802b00040dc80d901c60ec400a8e1b00c1007e047801c802b00040dc83b11e2e00e413481cf253a016a008c00b0032019c49e88b7125e0b8c036400f8032003c000801700ce0464099801124be22c2008c0170232068c9ce801101ca38cc92f859b004e22bc0cd8e8a8023206c77d80e70316042a007c869001621ac054801900ce0dac429400d808e1aba005c0012552141400c800f0016005c88884c1003e0084956800d0002006495480030a0a019c00b80152222046442d832d0d1a004442740218002005c2608019267a1a2c0108066803f000495480070016005c00c80670a0a4444260933d0d16007c956802189a60c1a00fc00105ca005c08c83c5226649f443240158002005c03082db2385002e00080192552001c033800b0a0a004c04882e7002a06e4013868b0982007c0719269140e136c333883301b1007e00c80671736007450381dd03c60f1c06c401580024aa4003800b0026024400c800f00ce141400a8b9b003e0cec3458ea110f213040008879140e1e5426d81dd0b320f1c43f401f85ce21bc5c58a07228a22c200ac00f2552002c00980910032019c28280030d1a37b4457872105e5003e00080192552019c005850500062444493806d116e13048e189af001e240c009809124d224bc0068054801f01b400188b70032019c5cd8c5500ed002e00080030032002c00a8911124e470c00789ae802b000400c806700160054013800f05b6497a00ac0010032019c0058003002a22bc92f832d1736315400f887c802b4aa4003800b0a0a0054007937710a500560008003002a005c5cd8c5510f2007e1808090802f000412240158002006403382e50986497c08c868b001e005450b92ad1a7e26f463340158002019c42793ab18ce4514956400f80061a3462a809e80174aa4282800300160004488811f124e1474481400b801647c400080190006019c48484c3255214142f78923115e1a24172866718ce20cc69f400d96aa2f92005c01900ce000495485050016000c006800f108223da007c4c31a7e49a4454868b18ce16643ca400d80022424261926911f5002e0018921108223f2003c001038e4aa2000c00116ee0064003802101a60a8c01080d301a20004005800f001a00cc99d801e801b003401080d300021a3c8bb8b770086005c00a8839233e0d3a00bc0070032002c5e78285016a4722007c0230fa2008c843800116ee05040068021018a001c3479177002e003c00586a30156005407781590486093c05c807e804700340108177018a001c000868f22ee2ddc00b800b0d460054077807b0576008c85590211a9e0b4415982d90112009411d802b0fde079c7d7860d0c160b12012c00d0002008400a80c5000e002c35180232156353c9d3827d004a4cca015c0010d1e45dc003800d002e2ddc077800b05b21a8c81082d1254e08ec13887ef1ef219140314023801a005c0008b770d1e45dc01080ef002a03140688007001e002c35187b70062093c03f924d04a1003601080c5001a00045bb800f050d0086000868f16ee003c006802d09e600fc9c280c7259600d4017865d00161a8c5e7824306b2006400382850042005c4fd802b04a2008c0248041007a3c1c1328f08808301240108001005a1974007800d09e61a3c00586a3179e090c5bb803f259600d400c8007050a) (q (ReplayFast.packedGroup 5 0x2a8c0128036800b001c0018011126e001428b800b0bb215dc33781df00ca15f425181990e0e28c49728a9a800b248c000c00b001a00840078043000e0014000801900ce008c5518936801f00340218028800b0034010801900ce00140158000800b001400688b0800b00349ea80208003002c02180310002260c302805c800300340008019001e001400a8016801f003c0058043003a0016006800500020064004806700462a8a007c00b008624ec345801900ce0b94002800b0086134c5c584c7098206840134005801a0004551802500350006002800d000e00044918039125600cc015807a800b00b40014001800e006403380130022007c002800122210016005800300ce004c0178011001e001401a8c35005b145c01640358022007c2b180351402078c1338a0707622cf462a8be2806b158c00f90ab03422f8c16b851c805f00340088c4080274f7c282802d005d003e00c800f00261414551802d1246141c019402f8a0a2a8c00f8507186900b6039800280270034009800b008600640078025002e00c400a8032804b000c00680250a2e002c00c80670086008c4908029860a26d2011c00b008600a40158023117100ae171811c8053000c00580430a2e24a417188ae804b0034010c0190011004e001800b1546004c3028065000e1a543368043086e0c2c7d28dd905ae030a009c00315460cac6ee40078032003a001c019001a000c00580430012001c05b87d1056224c48f58090800f001c001802511f9000e0058d970012004c0018aa30a0a001c17e806704ce019c007817d10dd004e001800b1546141400980290086019c0578886800f001c001801300620056005868f0d2a14140338009001e00ac6cb8029004205f40f18a0700290086033800f02fa0082015c00900ce003c0be802a8007000c003800f003e00b4004806705c600ba001c00f006a24ac02180030d52003c49a82ed068500d6007892b001e22cc01a817b001100d6007893680030004152403380022432018c001122500be0008ad2805b00045fe402b80022b42013c00113bd0086000899a803f0004603401d80022b6200dc001121500560008a92802700040098067002a063c17e939c802b002c02180130012019c43582e310a5004e43180010536019c08c800f22221414551892a80130024033800105b60bfc172802680130054004801301b2186400d8067015e007200dc0010b91005600780388027000400980d9002a06e4007801b003e06d48ab81d2803f00040dc8e691545006e00080d903720ec40714015801e09a401c4013801603646cb800103720bf400f80668023010c005400f8022) (ReplayFast.packedGroup 0 0x64000800d001100060018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39697 : (runProg 6 (evenMask 217) (s39697,get4 s39697 0) p39697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h104 h107 h110 h116 h117 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s39697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4399,(R Z7740 u28 28),(R u1 Z3 1)⟩,⟨(R u84 Z906 84),Z5306,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,Z5778,Z1819,Z1819⟩,⟨(R u126 Z2818 126),Z6903,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4779 u12 12) u76 76),Z7831,(R u84 Z186 84)⟩,⟨(R Z1126 u94 94),(R Z5408 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6064 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z3029 57),Z7035,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5507 u91 91),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R u43 Z2210 43) u171 171),Z6460,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨Z3425,Z7398,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),Z5196,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5651,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3818,(R Z7586 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4494,(R Z7763 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),Z5339,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1835,Z5829,Z1835,Z1835⟩,⟨Z2850,Z6953,Z2850,Z2850⟩⟩,⟨⟨Z291,(R (R Z4798 u12 12) u76 76),Z291,Z291⟩,⟨(R u71 Z1163 71),(R Z5431 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z6168,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7127,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z472,(R (R Z4883 u12 12) u76 76),Z472,Z472⟩,⟨(R u124 (R u84 Z1435 84) 124),Z5548,(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R Z6536 u28 28),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3501,(R Z7429 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z780 u12 12),(R Z5217 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),Z5684,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6834 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z3998 u12 12) u76 76),(R Z7616 u116 116),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4658 u117 117),Z7784,(R u1 Z42 1)⟩,⟨Z1038,(R Z5359 u117 117),Z1038,Z1038⟩,⟨Z1885,Z5856,Z1885,Z1885⟩,⟨Z2884,Z6983,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4816 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1206,(R Z5453 u91 91),Z1206,Z1206⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6300,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3263,(R Z7161 u116 116),Z3263,Z3263⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4926,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1558,Z5588,Z1558,Z1558⟩,⟨Z2411,(R Z6648 u116 116),Z2411,Z2411⟩,⟨Z3610,(R Z7472 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z811,(R Z5254 u117 117),Z811,Z811⟩,⟨Z1744,(R Z5713 u117 117),Z1744,Z1744⟩,⟨Z2651,(R Z6858 u104 104),Z2651,Z2651⟩,⟨(R (R Z4046 u12 12) u76 76),(R Z7662 u104 104),(R (R Z4046 u12 12) u76 76),(R (R Z4046 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4744 u12 12) u76 76),(R Z7808 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5381,Z1088,Z1088⟩,⟨Z1925,(R Z5992 u28 28),Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z7009,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4835 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1232,(R (R Z5484 u91 91) u117 117),Z1232,Z1232⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6380,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3373,(R Z7250 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z652,Z5002,Z652,Z652⟩,⟨(R Z1600 u91 91),Z5625,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2453 u107 107),Z6725,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3670,Z7531,Z3670,Z3670⟩⟩,⟨⟨Z873,Z5285,Z873,Z873⟩,⟨Z1763,Z5744,Z1763,Z1763⟩,⟨Z2678,Z6884,Z2678,Z2678⟩,⟨Z4243,(R Z7703 u116 116),Z4243,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4422,(R (R Z7746 u28 28) u116 116),(R u1 Z7 1)⟩,⟨Z935,(R Z5315 u91 91),Z935,Z935⟩,⟨Z1823,(R Z5783 u117 117),Z1823,Z1823⟩,⟨Z2827,(R Z6912 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4784 u12 12) u76 76) u91 91),(R Z7840 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5414 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z6096 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z7077 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4861 u12 12) u76 76),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5514,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u43 Z2244 43),(R Z6476 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3469,(R Z7406 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),Z5201,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5660,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z6795,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3825,(R Z7591 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4522,Z7769,(R u65 Z27 65)⟩,⟨(R u84 Z1008 84),Z5344,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1839 u164 164),Z5836,(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨Z2858,Z6965,Z2858,Z2858⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z4802 u12 12) u76 76) u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1171 71),(R Z5436 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2038,Z6188,Z2038,Z2038⟩,⟨Z3211,(R Z7134 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z484,(R (R Z4888 u12 12) u76 76),Z484,Z484⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z5563,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u77 Z2334 77),(R (R Z6564 u28 28) u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3517,(R Z7442 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z788,Z5227,Z788,Z788⟩,⟨Z1718,(R Z5694 u117 117),Z1718,Z1718⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6841 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨(R (R Z4010 u12 12) u76 76),Z7631,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4683,(R Z7790 u104 104),(R u65 Z62 65)⟩,⟨Z1051,Z5365,Z1051,Z1051⟩,⟨Z1895,(R Z5863 u117 117),Z1895,Z1895⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z6990 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4821 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,(R Z5458 u91 91),Z1212,Z1212⟩,⟨(R u121 Z2115 121),Z6316,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,(R Z7166 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u77 Z628 77),(R Z4933 u117 117),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1566,Z5595,Z1566,Z1566⟩,⟨Z2425,(R Z6668 u116 116),Z2425,Z2425⟩,⟨Z3633,(R Z7491 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),Z5260,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,Z5727,Z1751,Z1751⟩,⟨Z2657,(R Z6864 u104 104),Z2657,Z2657⟩,⟨Z4199,(R Z7673 u104 104),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4748 u12 12) u76 76),(R Z7815 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5393 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6008,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2954 121),Z7016,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4841 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R Z5489 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2171,Z6404,Z2171,Z2171⟩,⟨Z3380,Z7258,Z3380,Z3380⟩⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5015,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R Z1604 u91 91),Z5631,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2463,Z6740,Z2463,Z2463⟩,⟨Z3692,(R Z7541 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R Z885 u20 20),Z5291,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u43 Z1773 43),Z5761,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R Z2691 u20 20) u60 60),Z6889,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,⟨Z4259,(R Z7710 u116 116),Z4259,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4438,(R (R Z7752 u28 28) u116 116),(R u1 Z13 1)⟩,⟨Z943,(R Z5320 u91 91),Z943,Z943⟩,⟨Z1827,Z5818,Z1827,Z1827⟩,⟨Z2832,Z6938,Z2832,Z2832⟩⟩,⟨⟨Z268,(R (R Z4788 u12 12) u76 76),(R (R Z7846 u104 104) u116 116),Z268⟩,⟨(R u7 Z1141 7),(R Z5420 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6120,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),(R Z7090 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4865 u12 12) u76 76),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1353,Z5520,Z1353,Z1353⟩,⟨Z2279,(R Z6496 u28 28),Z2279,Z2279⟩,⟨Z3473,Z7415,Z3473,Z3473⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z5205,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u1 Z1672 1),Z5666,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6813 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z3895 u12 12) u76 76),(R (R Z7595 u28 28) u116 116),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4543,Z7775,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5348 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1859,(R Z5843 u117 117),Z1859,Z1859⟩,⟨Z2869,Z6973,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R Z5440 u91 91),Z1182,Z1182⟩,⟨Z2047,Z6204,Z2047,Z2047⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7143 u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4893 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u77 Z1485 77),Z5571,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2401,(R Z6584 u104 104),Z2401,Z2401⟩,⟨Z3545,(R (R Z7451 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z800,Z5239,Z800,Z800⟩,⟨Z1729,Z5699,Z1729,Z1729⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6847 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨(R (R Z4022 u12 12) u76 76),(R (R Z7647 u28 28) u104 104),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4735 u12 12) u76 76),(R Z7794 u116 116),(R u65 Z66 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5369 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1902,Z5956,Z1902,Z1902⟩,⟨Z2908,(R (R Z6996 u28 28) u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4826 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1219 84),(R Z5467 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),Z6340,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,Z7204,Z3328,Z3328⟩⟩,⟨⟨(R u77 Z635 77),Z4944,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1579,Z5603,Z1579,Z1579⟩,⟨Z2437,(R Z6688 u104 104),Z2437,Z2437⟩,⟨Z3642,Z7506,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z849 65),Z5267,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z5733,Z1755,Z1755⟩,⟨(R Z2661 u116 116),Z6868,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4211,(R Z7685 u116 116),Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4770 u12 12) u76 76),(R Z7823 u104 104),Z141⟩,⟨Z1109,Z5398,Z1109,Z1109⟩,⟨Z1956,Z6028,Z1956,Z1956⟩,⟨(R u121 Z2958 121),Z7021,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),(R Z5494 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2186 u122 122),Z6424,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3386,Z7265,Z3386,Z3386⟩⟩,⟨⟨(R u77 Z683 77),(R Z5038 u117 117),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5639 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6745,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3729,Z7549,Z3729,Z3729⟩⟩,⟨⟨(R u84 Z894 84),Z5295,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1797,Z5765,Z1797,Z1797⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6893,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4315 u91 91),(R (R Z7725 u104 104) u116 116),(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4467,(R (R Z7759 u28 28) u104 104),(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R Z5326 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1831,Z5823,Z1831,Z1831⟩,⟨Z2840,(R Z6944 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z272,(R (R Z4793 u12 12) u76 76),Z272,Z272⟩,⟨(R u7 Z1148 7),(R Z5425 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z6136,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),(R Z7113 u104 104),(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4878 u12 12) u76 76),Z459,Z459⟩,⟨(R (R Z1363 u28 28) u155 155),Z5532,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6516 u104 104),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3495,(R Z7421 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z758,(R Z5211 u91 91),Z758,Z758⟩,⟨(R u65 Z1695 65),Z5671,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,(R Z6827 u116 116),Z2570,Z2570⟩,⟨(R (R Z3986 u12 12) u76 76),(R Z7607 u104 104),(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4627,(R Z7780 u116 116),(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5353,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5849 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2875 u117 117),(R Z6977 u104 104),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1198,(R Z5447 u91 91),Z1198,Z1198⟩,⟨Z2054,Z6224,Z2054,Z2054⟩,⟨(R Z3258 u128 128),(R Z7150 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4898 u12 12) u76 76) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1553,(R Z5577 u117 117),Z1553,Z1553⟩,⟨(R u43 Z2406 43),Z6608,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3550,(R Z7463 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z807 u76 76),Z5247,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1739,Z5706,Z1739,Z1739⟩,⟨Z2623,Z6853,Z2623,Z2623⟩,⟨(R (R Z4031 u12 12) u76 76),Z7657,(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4739 u12 12) u76 76),(R Z7798 u104 104),(R u65 Z70 65)⟩,⟨Z1076,Z5376,Z1076,Z1076⟩,⟨(R (R Z1921 u69 69) u117 117),Z5976,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7003,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4831 u12 12) u76 76),Z334,Z334⟩,⟨(R u84 Z1225 84),(R Z5472 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2151,Z6360,Z2151,Z2151⟩,⟨Z3355,(R Z7217 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z4960 u91 91),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1588,Z5612,Z1588,Z1588⟩,⟨(R Z2449 u107 107),Z6713,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3651,Z7513,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),Z5272,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,Z5738,Z1759,Z1759⟩,⟨Z2665,Z6878,Z2665,Z2665⟩,⟨Z4223,Z7697,Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4774 u12 12) u76 76),Z7827,(R (R Z165 u12 12) u20 20)⟩,⟨Z1118,Z5403,Z1118,Z1118⟩,⟨(R (R Z1971 u104 104) u110 110),Z6048,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2962 121),Z7026,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4851 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u91 91),(R Z5500 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u43 Z2196 43),(R Z6444 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3413,(R Z7276 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),(R Z5047 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,Z5644,Z1637,Z1637⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6757,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3793,(R (R Z7559 u104 104) u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u84 Z902 84),Z5300,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1815 u107 107),Z5771,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2812 126),Z6897,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4350 u91 91),(R Z7734 u28 28),(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4407 u117 117),(R Z7741 u28 28),(R u1 Z4 1)⟩,⟨Z910,(R Z5307 u117 117),Z910,Z910⟩,⟨Z1820,(R Z5779 u117 117),Z1820,Z1820⟩,⟨(R Z2821 u117 117),Z6905,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7832 u116 116),(R Z189 u76 76)⟩,⟨(R Z1127 u94 94),Z5409,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7044,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4856 u12 12) u76 76),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5509,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R u43 Z2212 43) u171 171),Z6464,(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,⟨Z3427,Z7399,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z5197,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5655,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6788 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3821,(R Z7588 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4502,(R (R Z7766 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),Z5340,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1836,Z5831,Z1836,Z1836⟩,⟨Z2851,(R Z6957 u116 116),Z2851,Z2851⟩⟩,⟨⟨Z293,(R (R (R Z4799 u12 12) u76 76) u91 91),Z293,Z293⟩,⟨(R u71 Z1165 71),(R Z5432 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z6176,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z473,(R (R Z4884 u12 12) u76 76),Z473,Z473⟩,⟨(R u124 (R u84 Z1438 84) 124),Z5550,(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R Z6544 u28 28),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3503,Z7436,Z3503,Z3503⟩⟩,⟨⟨Z782,(R (R Z5218 u91 91) u117 117),Z782,Z782⟩,⟨(R u65 Z1704 65),(R Z5689 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6837 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4002 u12 12) u76 76),(R (R Z7625 u104 104) u116 116),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4669,(R Z7785 u116 116),(R u1 Z43 1)⟩,⟨Z1044,Z5360,Z1044,Z1044⟩,⟨Z1888,(R Z5857 u117 117),Z1888,Z1888⟩,⟨Z2885,Z6985,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4818 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u20 20),(R Z5454 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2089 57),Z6304,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R Z7163 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4927,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1559,Z5590,Z1559,Z1559⟩,⟨(R u43 Z2412 43),Z6652,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3611,Z7473,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z814 1),Z5255,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5714,Z1746,Z1746⟩,⟨Z2652,Z6859,Z2652,Z2652⟩,⟨(R (R Z4047 u12 12) u76 76),(R Z7665 u116 116),(R (R Z4047 u12 12) u76 76),(R (R Z4047 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4745 u12 12) u76 76),(R Z7809 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5390,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1928,Z5996,Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z7010,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4837 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R Z5485 u91 91),Z1235,Z1235⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6392,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3375,(R (R Z7252 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z663,Z5004,Z663,Z663⟩,⟨(R Z1601 u91 91),Z5627,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2454,(R Z6726 u104 104),Z2454,Z2454⟩,⟨Z3689,(R Z7534 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z882,Z5287,Z882,Z882⟩,⟨Z1764,Z5746,Z1764,Z1764⟩,⟨(R (R Z2688 u20 20) u60 60),Z6886,(R (R Z2688 u20 20) u60 60),(R (R Z2688 u20 20) u60 60)⟩,⟨Z4249,Z7704,Z4249,Z4249⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4423,(R Z7747 u28 28),(R u1 Z9 1)⟩,⟨(R Z938 u20 20),(R Z5316 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1824,(R Z5785 u117 117),Z1824,Z1824⟩,⟨Z2828,Z6916,Z2828,Z2828⟩⟩,⟨⟨Z247,(R (R Z4785 u12 12) u76 76),(R Z7843 u104 104),Z247⟩,⟨(R u7 Z1135 7),Z5416,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6100,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7080 u116 116),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4862 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5515,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u43 Z2247 43),Z6484,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3470,(R Z7409 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),Z5202,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z5662,Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6803,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3854,(R (R Z7592 u28 28) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4530,(R Z7771 u104 104),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),Z5345,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1846,Z5838,Z1846,Z1846⟩,⟨Z2859,Z6968,Z2859,Z2859⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z4803 u12 12) u76 76) u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1172 71),(R Z5437 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z6192,Z2041,Z2041⟩,⟨Z3231,(R (R Z7135 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z485,(R (R Z4889 u12 12) u76 76),Z485,Z485⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z5565,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u77 Z2336 77),(R Z6568 u28 28),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3519,(R Z7446 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z794,Z5234,Z794,Z794⟩,⟨Z1723,Z5695,Z1723,Z1723⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z6843 u28 28) u104 104),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨(R (R Z4011 u12 12) u76 76),Z7634,(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4691,Z7791,(R u65 Z63 65)⟩,⟨Z1054,Z5366,Z1054,Z1054⟩,⟨Z1897,(R Z5865 u117 117),Z1897,Z1897⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6993 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1213 84),(R Z5463 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2117 121),Z6324,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3324,Z7189,Z3324,Z3324⟩⟩,⟨⟨(R u77 Z629 77),Z4936,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1571,Z5597,Z1571,Z1571⟩,⟨Z2430,Z6672,Z2430,Z2430⟩,⟨Z3635,(R Z7499 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),Z5262,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,(R Z5728 u117 117),Z1752,Z1752⟩,⟨Z2658,Z6865,Z2658,Z2658⟩,⟨Z4203,Z7675,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4750 u12 12) u76 76),(R Z7817 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,Z5394,Z1103,Z1103⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6012 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),(R Z7017 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4842 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R Z5490 u91 91) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,Z6408,Z2177,Z2177⟩,⟨Z3382,Z7261,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5017 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1605 u91 91),Z5633,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2472,Z6741,Z2472,Z2472⟩,⟨Z3694,Z7543,Z3694,Z3694⟩⟩,⟨⟨(R Z887 u20 20),Z5292,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,Z5762,Z1788,Z1788⟩,⟨(R (R Z2692 u20 20) u60 60),Z6890,(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩,⟨Z4266,(R Z7713 u104 104),Z4266,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4443,(R Z7753 u28 28),(R u1 Z14 1)⟩,⟨(R u84 Z944 84),(R Z5321 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1828,(R Z5819 u117 117),Z1828,Z1828⟩,⟨Z2834,Z6939,Z2834,Z2834⟩⟩,⟨⟨Z269,(R (R Z4789 u12 12) u76 76),(R Z7847 u104 104),Z269⟩,⟨(R u7 Z1143 7),(R Z5421 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6124,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u124 Z3107 124),(R Z7097 u28 28),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z440,(R (R Z4867 u12 12) u76 76),Z440,Z440⟩,⟨Z1355,Z5521,Z1355,Z1355⟩,⟨(R u124 Z2280 124),Z6500,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3475,Z7416,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z748 71),(R Z5208 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5667,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),(R Z6816 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7596 u28 28),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4551,(R Z7777 u104 104),Z35⟩,⟨(R (R u84 Z1019 84) u116 116),Z5349,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5844,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2872 u117 117),Z6974,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1184,(R Z5443 u91 91),Z1184,Z1184⟩,⟨Z2049,Z6208,Z2049,Z2049⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7144,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u77 Z1487 77),Z5572,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u43 Z2402 43),Z6592,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3546,(R Z7456 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z804,(R Z5243 u117 117),Z804,Z804⟩,⟨Z1734,Z5701,Z1734,Z1734⟩,⟨Z2613,Z6848,Z2613,Z2613⟩,⟨(R (R Z4023 u12 12) u76 76),Z7652,(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4736 u12 12) u76 76) u91 91),Z7795,(R u65 Z67 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5372,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1908,Z5960,Z1908,Z1908⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z6999 u28 28) u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4827 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1220 84),(R Z5468 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2131 u107 107),(R Z6344 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3351,Z7207,Z3351,Z3351⟩⟩,⟨⟨(R u77 Z641 77),Z4946,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1581,Z5609,Z1581,Z1581⟩,⟨Z2441,(R Z6704 u116 116),Z2441,Z2441⟩,⟨Z3644,(R Z7507 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z851 65),Z5269,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z5734 u117 117),Z1756,Z1756⟩,⟨(R Z2662 u116 116),(R Z6874 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4215,(R (R Z7692 u28 28) u104 104),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4771 u12 12) u76 76),(R Z7824 u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨Z1112,(R Z5399 u117 117),Z1112,Z1112⟩,⟨Z1957,Z6032,Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R Z7022 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4846 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),(R (R Z5495 u91 91) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6428,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3388,(R Z7267 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z689,Z5042,Z689,Z689⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5640,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6746 u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3750,(R Z7550 u116 116),Z3750,Z3750⟩⟩,⟨⟨Z897,Z5297,Z897,Z897⟩,⟨Z1803,Z5767,Z1803,Z1803⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6894,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4319 u91 91),Z7729,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R (R Z7760 u28 28) u104 104),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),Z5328,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1832,(R Z5824 u117 117),Z1832,Z1832⟩,⟨Z2842,Z6947,Z2842,Z2842⟩⟩,⟨⟨Z287,(R (R Z4794 u12 12) u76 76),Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z5426 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z6144,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u124 (R (R Z3121 u116 116) u122 122) 124),Z7119,(R u124 (R (R Z3121 u116 116) u122 122) 124),(R u124 (R (R Z3121 u116 116) u122 122) 124)⟩⟩,⟨⟨Z460,(R (R (R Z4879 u12 12) u76 76) u117 117),Z460,Z460⟩,⟨(R (R Z1364 u28 28) u155 155),Z5536,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2295,Z6524,Z2295,Z2295⟩,⟨Z3496,Z7426,Z3496,Z3496⟩⟩,⟨⟨Z774,(R Z5212 u91 91),Z774,Z774⟩,⟨(R u65 Z1698 65),Z5681,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6831,Z2576,Z2576⟩,⟨(R (R Z3987 u12 12) u76 76),(R Z7610 u116 116),(R (R Z3987 u12 12) u76 76),(R (R Z3987 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4638,Z7781,(R u1 Z39 1)⟩,⟨Z1023,Z5355,Z1023,Z1023⟩,⟨Z1871,Z5851,Z1871,Z1871⟩,⟨Z2876,Z6979,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4813 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1202,(R Z5448 u91 91),Z1202,Z1202⟩,⟨Z2055,(R Z6228 u116 116),Z2055,Z2055⟩,⟨(R Z3259 u128 128),(R Z7153 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u43 Z509 43),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1554,Z5578,Z1554,Z1554⟩,⟨(R u43 Z2407 43),Z6632,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3551,(R Z7466 u116 116),Z3551,Z3551⟩⟩,⟨⟨Z808,Z5248,Z808,Z808⟩,⟨Z1740,Z5709,Z1740,Z1740⟩,⟨Z2626,(R Z6854 u116 116),Z2626,Z2626⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7658 u116 116),(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4740 u12 12) u76 76),Z7800,(R u65 Z71 65)⟩,⟨Z1077,Z5377,Z1077,Z1077⟩,⟨(R (R Z1922 u69 69) u117 117),Z5980,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7004 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4832 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),(R Z5481 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6364 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3357,(R Z7222 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z4962 u91 91) u117 117),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1589,(R Z5613 u117 117),Z1589,Z1589⟩,⟨(R Z2450 u107 107),Z6717,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3661,Z7515,Z3661,Z3661⟩⟩,⟨⟨Z859,(R Z5273 u117 117),Z859,Z859⟩,⟨Z1760,(R Z5739 u117 117),Z1760,Z1760⟩,⟨Z2667,(R Z6879 u116 116),Z2667,Z2667⟩,⟨Z4227,Z7698,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4776 u12 12) u76 76),(R Z7828 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨Z1121,(R Z5404 u117 117),Z1121,Z1121⟩,⟨(R (R Z1972 u104 104) u110 110),Z6052,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2963 121),(R Z7028 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4852 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1288,(R Z5502 u91 91),Z1288,Z1288⟩,⟨(R u43 Z2198 43),Z6448,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3415,(R Z7284 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),Z5050,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,Z5646,Z1638,Z1638⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6759 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3795,(R Z7564 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u84 Z903 84),Z5302,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1816 u107 107),Z5773,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2813 126),Z6898,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4367 u91 91),(R (R Z7736 u28 28) u104 104),(R Z4367 u91 91),(R Z4367 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4411,(R Z7742 u28 28),(R u1 Z5 1)⟩,⟨Z915,(R Z5309 u117 117),Z915,Z915⟩,⟨Z1821,Z5780,Z1821,Z1821⟩,⟨Z2825,Z6906,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4781 u12 12) u76 76),(R (R Z7835 u104 104) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),Z5411,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1981 7),Z6080,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R Z7048 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4858 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z5511,Z1322,Z1322⟩,⟨Z2242,Z6468,Z2242,Z2242⟩,⟨Z3428,Z7403,Z3428,Z3428⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5198,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5656,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2515 57),(R Z6791 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3823,(R Z7589 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4510,(R Z7767 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z1004 84),Z5341,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1837,(R Z5832 u117 117),Z1837,Z1837⟩,⟨Z2856,(R Z6961 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z4800 u12 12) u76 76) u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1167 71),(R Z5433 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2024 u104 104),Z6180,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3197 126),(R Z7130 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z476,(R (R (R Z4885 u12 12) u76 76) u117 117),Z476,Z476⟩,⟨Z1447,Z5559,Z1447,Z1447⟩,⟨(R (R (R Z2321 u13 13) u61 61) u173 173),(R Z6548 u28 28),(R (R (R Z2321 u13 13) u61 61) u173 173),(R (R (R Z2321 u13 13) u61 61) u173 173)⟩,⟨Z3505,Z7437,Z3505,Z3505⟩⟩,⟨⟨(R Z783 u12 12),(R Z5221 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1706,Z5692,Z1706,Z1706⟩,⟨Z2592,(R Z6839 u28 28),Z2592,Z2592⟩,⟨(R (R Z4005 u12 12) u76 76),Z7627,(R (R Z4005 u12 12) u76 76),(R (R Z4005 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4671,(R Z7788 u104 104),(R u1 Z44 1)⟩,⟨Z1046,Z5362,Z1046,Z1046⟩,⟨Z1893,(R Z5859 u117 117),Z1893,Z1893⟩,⟨Z2888,Z6986,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4819 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1208 u20 20),(R Z5456 u91 91),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2091 57),Z6308,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3318,(R Z7164 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4931,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1560,Z5592,Z1560,Z1560⟩,⟨(R u43 Z2413 43),(R Z6656 u104 104),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3613,(R Z7477 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),Z5257,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,Z5716,Z1749,Z1749⟩,⟨Z2655,Z6860,Z2655,Z2655⟩,⟨Z4190,(R Z7668 u104 104),Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4746 u12 12) u76 76),(R (R Z7810 u104 104) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5391,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1931,Z6000,Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z7011 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4838 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z5487 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,(R Z6396 u116 116),Z2164,Z2164⟩,⟨Z3376,(R Z7254 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R Z5008 u117 117),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R Z1602 u91 91),(R Z5628 u117 117),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2459,Z6731,Z2459,Z2459⟩,⟨Z3690,(R Z7537 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z883,(R Z5288 u117 117),Z883,Z883⟩,⟨Z1765,(R Z5747 u117 117),Z1765,Z1765⟩,⟨(R Z2689 u20 20),Z6887,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4251,Z7705,Z4251,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4427,(R (R Z7749 u28 28) u104 104),(R u1 Z10 1)⟩,⟨(R Z940 u20 20),(R Z5317 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z5787,Z1825,Z1825⟩,⟨Z2829,Z6933,Z2829,Z2829⟩⟩,⟨⟨Z265,(R (R Z4786 u12 12) u76 76),(R (R Z7844 u104 104) u116 116),Z265⟩,⟨(R u7 Z1137 7),(R Z5418 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6104,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7083,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4863 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5516,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2253,(R Z6488 u116 116),Z2253,Z2253⟩,⟨Z3471,Z7411,Z3471,Z3471⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5203,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u1 Z1663 1),Z5664,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z6804 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3866,(R Z7593 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4531,Z7773,(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),Z5346,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1848,(R Z5839 u117 117),Z1848,Z1848⟩,⟨Z2860,(R Z6969 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4805 u12 12) u76 76) u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1174 71),(R Z5438 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,(R Z6196 u28 28),Z2042,Z2042⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7140 u104 104),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z486,(R (R (R Z4890 u12 12) u76 76) u117 117),Z486,Z486⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z5566,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u77 Z2339 77),Z6576,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3521,(R (R Z7448 u28 28) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z798,Z5235,Z798,Z798⟩,⟨Z1724,Z5697,Z1724,Z1724⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6845 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨(R (R Z4018 u12 12) u76 76),Z7636,(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4711 u117 117),(R Z7792 u116 116),(R u65 Z64 65)⟩,⟨Z1060,Z5367,Z1060,Z1060⟩,⟨Z1898,Z5867,Z1898,Z1898⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z6994 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4823 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1215 84),(R Z5465 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2119 121),Z6328,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,(R Z7197 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u77 Z631 77),Z4941,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1577,Z5598,Z1577,Z1577⟩,⟨Z2431,(R Z6680 u104 104),Z2431,Z2431⟩,⟨Z3637,Z7503,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z845 65),Z5263,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,Z5729,Z1753,Z1753⟩,⟨Z2659,Z6866,Z2659,Z2659⟩,⟨Z4206,(R Z7676 u116 116),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4768 u12 12) u76 76),(R Z7818 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z5396,Z1105,Z1105⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6020,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),Z7019,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4843 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1254 57),(R Z5491 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6412 u28 28),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3384,Z7262,Z3384,Z3384⟩⟩,⟨⟨(R u77 Z679 77),Z5031,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1606,Z5635,Z1606,Z1606⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6742,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3696,(R Z7544 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u84 Z891 84),Z5293,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1792,Z5763,Z1792,Z1792⟩,⟨Z2735,(R Z6891 u28 28),Z2735,Z2735⟩,⟨Z4274,Z7715,Z4274,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4447,(R (R Z7754 u28 28) u104 104),(R u1 Z15 1)⟩,⟨(R u84 Z947 84),(R Z5322 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1829,Z5820,Z1829,Z1829⟩,⟨Z2836,Z6940,Z2836,Z2836⟩⟩,⟨⟨Z270,(R (R Z4791 u12 12) u76 76),(R (R Z7848 u104 104) u116 116),Z270⟩,⟨(R u7 Z1145 7),(R Z5423 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6128,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R Z7102 u104 104),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨Z446,(R (R Z4876 u12 12) u76 76),Z446,Z446⟩,⟨Z1358,Z5529,Z1358,Z1358⟩,⟨(R u124 Z2282 124),Z6508,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3489,(R Z7418 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z749 71),(R Z5209 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5668 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6818,Z2560,Z2560⟩,⟨(R (R Z3982 u12 12) u76 76),(R Z7603 u116 116),(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4563,Z7778,(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5351,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5846,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2873 u117 117),Z6975,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1186,(R Z5444 u91 91),Z1186,Z1186⟩,⟨Z2052,Z6212,Z2052,Z2052⟩,⟨Z3254,Z7146,Z3254,Z3254⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4895 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u77 Z1490 77),Z5574,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2404,(R Z6596 u116 116),Z2404,Z2404⟩,⟨Z3547,Z7461,Z3547,Z3547⟩⟩,⟨⟨(R Z805 u76 76),Z5244,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1735,(R Z5702 u117 117),Z1735,Z1735⟩,⟨Z2619,Z6849,Z2619,Z2619⟩,⟨(R (R Z4026 u12 12) u76 76),Z7654,(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4737 u12 12) u76 76),(R Z7796 u116 116),(R u65 Z68 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5374,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z1919 u69 69),Z5964,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7001,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4828 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1221 84),(R (R Z5469 u91 91) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2136,Z6348,Z2136,Z2136⟩,⟨Z3352,(R Z7210 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u77 Z644 77),(R Z4948 u117 117),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1582,Z5610,Z1582,Z1582⟩,⟨Z2443,Z6708,Z2443,Z2443⟩,⟨Z3645,Z7509,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z853 65),Z5270,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5735,Z1757,Z1757⟩,⟨(R Z2663 u116 116),(R Z6875 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4221,(R (R Z7695 u28 28) u116 116),Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4772 u12 12) u76 76),(R (R Z7825 u104 104) u116 116),(R Z163 u12 12)⟩,⟨Z1114,Z5400,Z1114,Z1114⟩,⟨Z1960,Z6036,Z1960,Z1960⟩,⟨(R u121 Z2960 121),Z7024,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4848 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z5496 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6432 u104 104),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3390,(R Z7270 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5043 u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5642,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2487,Z6747,Z2487,Z2487⟩,⟨Z3753,Z7554,Z3753,Z3753⟩⟩,⟨⟨Z899,Z5298,Z899,Z899⟩,⟨(R Z1813 u107 107),Z5769,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6895,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4322 u91 91),(R Z7730 u116 116),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4490,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z998 84),Z5332,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1833,Z5827,Z1833,Z1833⟩,⟨Z2848,Z6950,Z2848,Z2848⟩⟩,⟨⟨Z288,(R (R (R Z4795 u12 12) u76 76) u117 117),Z288,Z288⟩,⟨(R u71 Z1158 71),(R (R Z5427 u91 91) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z6148,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),Z7122,(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4880 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1431 84),Z5539,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6528 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3498,Z7427,Z3498,Z3498⟩⟩,⟨⟨Z778,(R Z5214 u91 91),Z778,Z778⟩,⟨(R u65 Z1700 65),Z5682,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6832,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R (R Z3990 u12 12) u76 76) u91 91),(R Z7613 u104 104),(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4639,(R Z7782 u104 104),(R u1 Z40 1)⟩,⟨Z1025,Z5357,Z1025,Z1025⟩,⟨Z1879,(R Z5853 u117 117),Z1879,Z1879⟩,⟨(R Z2877 u117 117),(R Z6980 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4814 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R (R Z5450 u91 91) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2056,Z6232,Z2056,Z2056⟩,⟨(R Z3260 u128 128),(R Z7156 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u43 Z512 43),(R (R Z4902 u12 12) u76 76),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1556,Z5580,Z1556,Z1556⟩,⟨(R u43 Z2408 43),(R Z6636 u104 104),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3606,Z7468,Z3606,Z3606⟩⟩,⟨⟨(R Z809 u76 76),Z5250,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1741,Z5710,Z1741,Z1741⟩,⟨Z2632,Z6855,Z2632,Z2632⟩,⟨(R (R Z4039 u12 12) u76 76),Z7659,(R (R Z4039 u12 12) u76 76),(R (R Z4039 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4741 u12 12) u76 76),(R Z7801 u116 116),Z87⟩,⟨Z1079,(R Z5378 u117 117),Z1079,Z1079⟩,⟨(R (R Z1923 u69 69) u117 117),Z5984,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z2939 57),Z7006,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4833 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1227 84),(R Z5482 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6368,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3359,(R Z7225 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z4987 u117 117),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1594,Z5614,Z1594,Z1594⟩,⟨Z2451,Z6719,Z2451,Z2451⟩,⟨Z3663,Z7519,Z3663,Z3663⟩⟩,⟨⟨Z864,Z5274,Z864,Z864⟩,⟨Z1761,Z5742,Z1761,Z1761⟩,⟨Z2669,Z6880,Z2669,Z2669⟩,⟨Z4231,Z7699,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4777 u12 12) u76 76),Z7829,(R u84 Z179 84)⟩,⟨(R Z1123 u94 94),Z5405,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6056,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7029 u104 104) u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z387,(R (R Z4853 u12 12) u76 76),Z387,Z387⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5503 u91 91) u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2202 43),Z6452,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3417,(R (R Z7285 u104 104) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z714 7),(R Z5051 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5647 u117 117),Z1640,Z1640⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6762 u116 116),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3799,(R Z7568 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R u84 Z904 84),(R Z5303 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1817 u107 107),Z5774,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),(R Z6899 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4371,(R Z7738 u28 28),Z4371,Z4371⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4419,(R (R Z7743 u28 28) u104 104),(R u1 Z6 1)⟩,⟨Z917,Z5311,Z917,Z917⟩,⟨Z1822,Z5782,Z1822,Z1822⟩,⟨Z2826,Z6911,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4783 u12 12) u76 76),Z7839,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5412 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z6084 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7051 u116 116),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4860 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,Z5513,Z1328,Z1328⟩,⟨(R u43 Z2243 43),Z6472,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3430,Z7404,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z736 71),Z5200,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1657 u128 128),(R Z5659 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2518 57),Z6794,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3824,(R Z7590 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4514,(R (R Z7768 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z1007 84),Z5342,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1838,(R Z5834 u117 117),Z1838,Z1838⟩,⟨Z2857,Z6962,Z2857,Z2857⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4801 u12 12) u76 76) u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1169 71),(R Z5435 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2036,Z6184,Z2036,Z2036⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R Z7132 u28 28) u104 104),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨Z483,(R (R Z4886 u12 12) u76 76),Z483,Z483⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5561,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2332,(R Z6560 u28 28),Z2332,Z2332⟩,⟨Z3506,(R Z7439 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z787,Z5222,Z787,Z787⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨Z2605,(R Z6840 u28 28),Z2605,Z2605⟩,⟨(R (R Z4006 u12 12) u76 76),(R Z7630 u116 116),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4679 u117 117),(R (R Z7789 u104 104) u116 116),(R u1 Z45 1)⟩,⟨Z1049,Z5363,Z1049,Z1049⟩,⟨Z1894,Z5861,Z1894,Z1894⟩,⟨Z2897,(R Z6987 u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4820 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),(R Z5457 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6312 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3319,(R (R Z7165 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4932,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1563,(R Z5594 u117 117),Z1563,Z1563⟩,⟨(R u43 Z2418 43),Z6664,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3632,(R (R Z7481 u104 104) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z823 1),Z5258,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,Z5725,Z1750,Z1750⟩,⟨Z2656,(R Z6861 u116 116),Z2656,Z2656⟩,⟨(R Z4194 u91 91),(R Z7671 u116 116),(R Z4194 u91 91),(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7813 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5392,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1937,Z6004,Z1937,Z1937⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7014 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4839 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z5488 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,Z6400,Z2166,Z2166⟩,⟨Z3378,(R (R Z7255 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),Z5013,(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1603,Z5629,Z1603,Z1603⟩,⟨Z2461,Z6739,Z2461,Z2461⟩,⟨Z3691,Z7539,Z3691,Z3691⟩⟩,⟨⟨Z884,Z5289,Z884,Z884⟩,⟨Z1771,(R Z5749 u117 117),Z1771,Z1771⟩,⟨(R (R Z2690 u20 20) u60 60),Z6888,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩,⟨(R Z4255 u91 91),(R Z7707 u104 104),(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4437,(R Z7751 u28 28),(R u1 Z12 1)⟩,⟨(R Z942 u20 20),(R Z5319 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1826,Z5817,Z1826,Z1826⟩,⟨Z2830,Z6934,Z2830,Z2830⟩⟩,⟨⟨Z267,(R (R Z4787 u12 12) u76 76),(R Z7845 u104 104),Z267⟩,⟨(R u7 Z1139 7),(R Z5419 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6112,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7084,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5517 u117 117),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6492,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3472,(R Z7413 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5204 u117 117),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u1 Z1666 1),Z5665,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6808 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3868,(R Z7594 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4539 u117 117),(R Z7774 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z1017 84),Z5347,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1853,Z5842,Z1853,Z1853⟩,⟨Z2868,(R Z6972 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R (R Z5439 u91 91) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2044,Z6200,Z2044,Z2044⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7142,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4891 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1484,Z5569,Z1484,Z1484⟩,⟨(R Z2342 u110 110),Z6580,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3524,(R Z7450 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z799,Z5237,Z799,Z799⟩,⟨Z1726,(R Z5698 u117 117),Z1726,Z1726⟩,⟨(R Z2611 u122 122),(R (R Z6846 u28 28) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨(R (R Z4019 u12 12) u76 76),(R Z7641 u116 116),(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4734 u12 12) u76 76),Z7793,(R u65 Z65 65)⟩,⟨(R Z1070 u69 69),Z5368,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1899,(R Z5870 u117 117),Z1899,Z1899⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z6995 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4825 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,(R Z5466 u91 91),Z1217,Z1217⟩,⟨(R u121 Z2126 121),(R Z6332 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z7203,Z3326,Z3326⟩⟩,⟨⟨(R u77 Z632 77),Z4942,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1578,Z5600,Z1578,Z1578⟩,⟨Z2435,(R (R Z6684 u104 104) u116 116),Z2435,Z2435⟩,⟨Z3641,Z7505,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z847 65),(R Z5264 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,Z5731,Z1754,Z1754⟩,⟨(R Z2660 u116 116),(R Z6867 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4207,(R (R Z7680 u104 104) u116 116),Z4207,Z4207⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4769 u12 12) u76 76) u91 91),(R Z7821 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5397,Z1108,Z1108⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6024 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),(R Z7020 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4844 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),(R Z5493 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6416,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3385,(R Z7263 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u77 Z680 77),Z5037,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1614,Z5637,Z1614,Z1614⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6743 u104 104),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3727,(R Z7547 u104 104),Z3727,Z3727⟩⟩,⟨⟨(R u84 Z892 84),(R Z5294 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1794,(R Z5764 u117 117),Z1794,Z1794⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6892,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4282,(R Z7716 u116 116),Z4282,Z4282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4453 u117 117),(R Z7758 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z950 84),(R Z5324 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1830,Z5822,Z1830,Z1830⟩,⟨Z2839,(R Z6941 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z271,(R (R Z4792 u12 12) u76 76),(R Z7852 u116 116),Z271⟩,⟨(R u7 Z1146 7),(R Z5424 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z6132 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),Z7107,(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨Z450,(R (R Z4877 u12 12) u76 76),Z450,Z450⟩,⟨Z1360,Z5531,Z1360,Z1360⟩,⟨(R u124 Z2285 124),Z6512,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3491,Z7420,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z751 71),(R Z5210 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5669,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2563,Z6823,Z2563,Z2563⟩,⟨(R (R Z3983 u12 12) u76 76),Z7605,(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4567,Z7779,(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5352,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5847 u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2874 u117 117),Z6976,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1197,(R Z5446 u91 91),Z1197,Z1197⟩,⟨Z2053,(R Z6216 u104 104),Z2053,Z2053⟩,⟨Z3257,(R Z7147 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z491,(R (R Z4897 u12 12) u76 76),Z491,Z491⟩,⟨(R Z1495 u94 94),Z5576,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2405,Z6600,Z2405,Z2405⟩,⟨Z3548,Z7462,Z3548,Z3548⟩⟩,⟨⟨(R Z806 u76 76),Z5246,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1736,(R Z5704 u117 117),Z1736,Z1736⟩,⟨Z2620,(R Z6851 u104 104),Z2620,Z2620⟩,⟨(R (R Z4030 u12 12) u76 76),Z7656,(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4738 u12 12) u76 76),Z7797,(R u65 Z69 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5375,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5972,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7002,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4830 u12 12) u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1223,(R Z5470 u91 91),Z1223,Z1223⟩,⟨Z2145,Z6356,Z2145,Z2145⟩,⟨Z3353,Z7216,Z3353,Z3353⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z4956 u91 91),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1583,Z5611,Z1583,Z1583⟩,⟨(R Z2448 u107 107),(R Z6712 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3649,(R Z7510 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),Z5271,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5737,Z1758,Z1758⟩,⟨(R Z2664 u116 116),(R (R Z6876 u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4222,(R Z7696 u28 28),Z4222,Z4222⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4773 u12 12) u76 76),(R Z7826 u104 104),(R Z164 u20 20)⟩,⟨Z1115,Z5402,Z1115,Z1115⟩,⟨Z1969,Z6044,Z1969,Z1969⟩,⟨(R u121 Z2961 121),(R Z7025 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4849 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5498 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2194 43),Z6440,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3412,(R Z7273 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z705,Z5046,Z705,Z705⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5643 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6756,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3756,(R Z7558 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z901 84),(R Z5299 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1814,(R Z5770 u117 117),Z1814,Z1814⟩,⟨(R u126 Z2809 126),(R Z6896 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4338 u91 91),(R Z7733 u28 28),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4491,(R (R Z7762 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),Z5335,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1834,(R Z5828 u117 117),Z1834,Z1834⟩,⟨Z2849,Z6952,Z2849,Z2849⟩⟩,⟨⟨Z290,(R (R Z4796 u12 12) u76 76),Z290,Z290⟩,⟨(R u71 Z1161 71),(R Z5430 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R Z6152 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7123 u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4882 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u124 Z1433 124),Z5545,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6532,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3500,Z7428,Z3500,Z3500⟩⟩,⟨⟨(R Z779 u12 12),(R Z5215 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5683 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6833,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z3995 u12 12) u76 76),Z7615,(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4651,Z7783,(R u1 Z41 1)⟩,⟨Z1032,Z5358,Z1032,Z1032⟩,⟨Z1883,Z5854,Z1883,Z1883⟩,⟨Z2878,Z6981,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4815 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R Z5451 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,Z6296,Z2083,Z2083⟩,⟨(R Z3261 u128 128),(R Z7158 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4921,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1557,(R Z5583 u117 117),Z1557,Z1557⟩,⟨Z2409,Z6644,Z2409,Z2409⟩,⟨Z3609,(R Z7469 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R Z810 u76 76),Z5252,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1743,Z5712,Z1743,Z1743⟩,⟨(R Z2634 u179 179),Z6856,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨(R (R Z4045 u12 12) u76 76),Z7661,(R (R Z4045 u12 12) u76 76),(R (R Z4045 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4743 u12 12) u76 76),(R Z7806 u116 116),Z88⟩,⟨Z1082,Z5379,Z1082,Z1082⟩,⟨Z1924,Z5988,Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z7007 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,(R Z5483 u91 91),Z1228,Z1228⟩,⟨(R (R Z2160 u58 58) u170 170),Z6376,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3372,Z7227,Z3372,Z3372⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z4998 u117 117),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1595,Z5616,Z1595,Z1595⟩,⟨(R Z2452 u107 107),Z6720,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3665,(R Z7520 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z869,Z5276,Z869,Z869⟩,⟨Z1762,(R Z5743 u117 117),Z1762,Z1762⟩,⟨Z2672,(R Z6881 u116 116),Z2672,Z2672⟩,⟨(R Z4239 u117 117),(R Z7700 u104 104),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4778 u12 12) u76 76),(R Z7830 u116 116),(R u84 Z183 84)⟩,⟨(R Z1124 u94 94),Z5407,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1975 u110 110),Z6060,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3018,(R Z7034 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4854 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5505 u91 91) u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2207 43),(R Z6456 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3422,Z7287,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R Z5053 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,(R Z5649 u117 117),Z1649,Z1649⟩,⟨Z2507,Z6785,Z2507,Z2507⟩,⟨Z3800,(R Z7578 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u84 Z905 84),Z5304,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,(R Z5775 u117 117),Z1818,Z1818⟩,⟨(R u126 Z2816 126),Z6900,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4379,(R (R Z7739 u28 28) u116 116),Z4379,Z4379⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39697 ok39697)
