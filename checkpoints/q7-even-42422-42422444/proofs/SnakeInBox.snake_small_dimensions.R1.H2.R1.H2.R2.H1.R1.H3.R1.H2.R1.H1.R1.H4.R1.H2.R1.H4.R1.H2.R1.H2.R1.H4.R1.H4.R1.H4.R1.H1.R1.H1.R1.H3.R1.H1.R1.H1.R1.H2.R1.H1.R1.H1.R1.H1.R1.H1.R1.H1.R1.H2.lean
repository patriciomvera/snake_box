import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s10928 : Store4 := (node (node (node (node (node (lf 1204357) (lf 62128917192781) (lf 116561923440716) (lf 1204357)) (node (lf 846763051944411276) (lf 57731139264549) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 132504104607917) (lf 16577781943) (lf 132504104607917) (lf 132504104607917)) (node (lf 1564735) (lf 8855392013067104190508) (lf 1564735) (lf 1564735))) (node (node (lf 112711552966797) (lf 9003002018649834291348) (lf 8855473099850629562452) (lf 112711552966797)) (node (lf 15235063971) (lf 62129454243941) (lf 15235063971) (lf 15235063971)) (node (lf 12550824099) (lf 17249018081) (lf 12550824099) (lf 12550824099)) (node (lf 15235326147) (lf 116560312827956) (lf 15235326147) (lf 15235326147))) (node (node (lf 10537312403) (lf 15101305045) (lf 136354743648356) (lf 10537312403)) (node (lf 15369281669) (lf 62129856913457) (lf 15369281669) (lf 15369281669)) (node (lf 9076653869361651925158) (lf 1867876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295801989) (lf 8265096208204882935862) (lf 14295801989) (lf 14295801989))) (node (node (lf 12349259924) (lf 53332622901328) (lf 972858889278324756) (lf 12349259924)) (node (lf 12483657899) (lf 2056419) (lf 12483657899) (lf 12483657899)) (node (lf 2039993) (lf 8412724189696705167388) (lf 2039993) (lf 2039993)) (node (lf 13826097355) (lf 136351656640566) (lf 13826097355) (lf 13826097355)))) (node (node (node (lf 1597603) (lf 116562394103954) (lf 8855464088253328293964) (lf 1597603)) (node (lf 8117414155484147122316) (lf 134155788370116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1080969475564863632) (lf 8121139288) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 105565935583390) (lf 136350985551916) (lf 105565935583390) (lf 105565935583390))) (node (node (lf 918828892453707908) (lf 8120967257) (lf 136353669906516) (lf 918828892453707908)) (node (lf 8338730055520019054755) (lf 7449698347) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 3557179428) (lf 17248821441) (lf 3557179428) (lf 3557179428)) (node (lf 14161633475) (lf 123157382692916) (lf 14161633475) (lf 14161633475))) (node (node (lf 10537312389) (lf 14832803997) (lf 2056342) (lf 10537312389)) (node (lf 126456052375714) (lf 140753663541424) (lf 126456052375714) (lf 126456052375714)) (node (lf 12953526455) (lf 6715425576528734748700) (lf 12953526455) (lf 12953526455)) (node (lf 125907840311429) (lf 116560447045686) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 14497022100) (lf 123709958095064) (lf 972885277557686304) (lf 14497022100)) (node (lf 26391299309580) (lf 9224480056518695862450) (lf 26391299309580) (lf 26391299309580)) (node (lf 9224227824150620029082) (lf 125354795368476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121509793849541) (lf 8412724206189379584058) (lf 121509793849541) (lf 121509793849541)))) (node (node (node (lf 11074183301) (lf 5906276372) (lf 9150621000632472748108) (lf 11074183301)) (node (lf 12819095703) (lf 1892455) (lf 12819095703) (lf 12819095703)) (node (lf 3959873587) (lf 1121531563521802424) (lf 3959873587) (lf 3959873587)) (node (lf 4362584096) (lf 8412535051706494795828) (lf 4362584096) (lf 4362584096))) (node (node (lf 13825720464) (lf 1777877) (lf 125359358771296) (lf 13825720464)) (node (lf 12148056227) (lf 6577274922) (lf 12148056227) (lf 12148056227)) (node (lf 9002857885867424759972) (lf 3293521) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13758931139) (lf 136351522422836) (lf 13758931139) (lf 13758931139))) (node (node (lf 14295670933) (lf 15034212558) (lf 2056376) (lf 14295670933)) (node (lf 11812520100) (lf 974947) (lf 11812520100) (lf 11812520100)) (node (lf 16711622839) (lf 8412535038512355262492) (lf 16711622839) (lf 16711622839)) (node (lf 14497136836) (lf 123157516910646) (lf 14497136836) (lf 14497136836))) (node (node (lf 102814874558611) (lf 1859683) (lf 999906875724660804) (lf 102814874558611)) (node (lf 846773498580123812) (lf 2007221) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12953559227) (lf 6715425585324827770924) (lf 12953559227) (lf 12953559227)) (node (lf 990904631520952460) (lf 8265096213702441074752) (lf 990904631520952460) (lf 990904631520952460)))) (node (node (node (lf 42334217805837) (lf 119311307415701) (lf 8855446078252865290324) (lf 42334217805837)) (node (lf 158333969637404) (lf 1108016365720846502) (lf 158333969637404) (lf 158333969637404)) (node (lf 12148170899) (lf 2105533) (lf 12148170899) (lf 12148170899)) (node (lf 1153027620231119024) (lf 8412634130898297126964) (lf 1153027620231119024) (lf 1153027620231119024))) (node (node (lf 10403111059) (lf 6375956507) (lf 131956428636256) (lf 10403111059)) (node (lf 11611185285) (lf 131957436235982) (lf 11611185285) (lf 11611185285)) (node (lf 9002857885867424645268) (lf 116560447045686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295867589) (lf 105565330604086) (lf 14295867589) (lf 14295867589))) (node (node (lf 12282224791) (lf 53332690018385) (lf 765688907835981836) (lf 12282224791)) (node (lf 1400875) (lf 2007267) (lf 1400875) (lf 1400875)) (node (lf 16711622837) (lf 105563585773596) (lf 16711622837) (lf 16711622837)) (node (lf 1769668) (lf 125356540198966) (lf 1769668) (lf 1769668))) (node (node (lf 18143888236565) (lf 15369789635) (lf 18143888236565) (lf 18143888236565)) (node (lf 1450033) (lf 7986798647) (lf 1450033) (lf 1450033)) (node (lf 12953559221) (lf 9150404810258172526636) (lf 12953559221) (lf 12953559221)) (node (lf 13893198023) (lf 123158187999296) (lf 13893198023) (lf 13893198023))))) (node (node (node (node (lf 1597573) (lf 184725470445649) (lf 8412724216084984234060) (lf 1597573)) (node (lf 990878240020267148) (lf 57731139018789) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953460881) (lf 2039929) (lf 12953460881) (lf 12953460881)) (node (lf 35738356244535) (lf 116559775957036) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 774704907479523460) (lf 1777753) (lf 126458065109076) (lf 774704907479523460)) (node (lf 11476983971) (lf 66527500755045) (lf 11476983971) (lf 11476983971)) (node (lf 12550824083) (lf 17249018049) (lf 12550824083) (lf 12550824083)) (node (lf 13624729795) (lf 8412724202890844700724) (lf 13624729795) (lf 13624729795))) (node (node (lf 12147925139) (lf 15101305037) (lf 131956831289446) (lf 12147925139)) (node (lf 8412526040113556504708) (lf 62129856716849) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9076626847213796245654) (lf 2031736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369543813) (lf 8412670160794827784246) (lf 15369543813) (lf 15369543813))) (node (node (lf 14496743572) (lf 53332622901280) (lf 999880487445200916) (lf 14496743572)) (node (lf 12483649698) (lf 1859795) (lf 12483649698) (lf 12483649698)) (node (lf 1531963) (lf 123155772080156) (lf 1531963) (lf 1531963)) (node (lf 13691871426) (lf 105565599039546) (lf 13691871426) (lf 13691871426)))) (node (node (node (lf 106663500726404) (lf 1744981) (lf 9150611993433217990732) (lf 106663500726404)) (node (lf 990895282651824268) (lf 134155788370084) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1466419) (lf 8121024600) (lf 1466419) (lf 1466419)) (node (lf 105565935550622) (lf 7527091336166825705524) (lf 105565935550622) (lf 105565935550622))) (node (node (lf 1302673) (lf 66526963769429) (lf 8486529217773582450784) (lf 1302673)) (node (lf 1351717) (lf 7382777930) (lf 1351717) (lf 1351717)) (node (lf 3557179412) (lf 3195163) (lf 3557179412) (lf 3557179412)) (node (lf 15235375299) (lf 125356405981236) (lf 15235375299) (lf 15235375299))) (node (node (lf 12147990677) (lf 14832738461) (lf 16845586458) (lf 12147990677)) (node (lf 11879637157) (lf 16175186096) (lf 11879637157) (lf 11879637157)) (node (lf 12953526455) (lf 98966515908636) (lf 12953526455) (lf 12953526455)) (node (lf 15503777987) (lf 8412724203990356328502) (lf 15503777987) (lf 15503777987))) (node (node (lf 1269787) (lf 140752589668572) (lf 999906875724562464) (lf 1269787)) (node (lf 26391299260428) (lf 2040053) (lf 26391299260428) (lf 26391299260428)) (node (lf 9224227824150619963546) (lf 126454307012636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 112713566560397) (lf 123157785346106) (lf 112713566560397) (lf 112713566560397)))) (node (node (node (lf 13221666949) (lf 5704810516) (lf 9150666036628746534988) (lf 13221666949)) (node (lf 14966579351) (lf 127008828350631) (lf 14966579351) (lf 14966579351)) (node (lf 12282405043) (lf 2056379) (lf 12282405043) (lf 12282405043)) (node (lf 4362469408) (lf 8855256909476329340980) (lf 4362469408) (lf 4362469408))) (node (node (lf 11879456909) (lf 16711885013) (lf 8855473106447699329120) (lf 11879456909)) (node (lf 15369281699) (lf 1957999) (lf 15369281699) (lf 15369281699)) (node (lf 9002857885867424759956) (lf 3318163) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802051) (lf 8855274924974350483510) (lf 14295802051) (lf 14295802051))) (node (node (lf 117110136348821) (lf 15034212510) (lf 16845979722) (lf 117110136348821)) (node (lf 12349391012) (lf 974899) (lf 12349391012) (lf 12349391012)) (node (lf 12953526453) (lf 8855256896282189807644) (lf 12953526453) (lf 12953526453)) (node (lf 1622212) (lf 8486529194683838267446) (lf 1622212) (lf 1622212))) (node (node (lf 86871888846994) (lf 827491) (lf 8191327254005001420868) (lf 86871888846994)) (node (lf 846773498580123788) (lf 8121147495) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12685107381) (lf 8264961094718503436332) (lf 12685107381) (lf 12685107381)) (node (lf 112713499443340) (lf 8412670166292385923136) (lf 112713499443340) (lf 112713499443340)))) (node (node (node (lf 112711552868493) (lf 9003002018649834406084) (lf 123159530176596) (lf 112711552868493)) (node (lf 11208532131) (lf 1071983720075411622) (lf 11208532131) (lf 11208532131)) (node (lf 12550856883) (lf 1810621) (lf 12550856883) (lf 12550856883)) (node (lf 1153027620096901296) (lf 112162266251316) (lf 1153027620096901296) (lf 1153027620096901296))) (node (node (lf 14161207443) (lf 770122) (lf 136354475212896) (lf 14161207443)) (node (lf 15369347237) (lf 16108085454) (lf 15369347237) (lf 15369347237)) (node (lf 64875347238962) (lf 1490998) (lf 64875347238962) (lf 64875347238962)) (node (lf 15369609413) (lf 8412634131997808754742) (lf 15369609413) (lf 15369609413))) (node (node (lf 100066162565266) (lf 53332690018337) (lf 972854491232206860) (lf 100066162565266)) (node (lf 3959791659) (lf 2023651) (lf 3959791659) (lf 3959791659)) (node (lf 16711622837) (lf 8265096193911231774748) (lf 16711622837) (lf 16711622837)) (node (lf 1663051) (lf 8855473083357955145782) (lf 1663051) (lf 1663051))) (node (node (lf 15944730714125) (lf 15369789603) (lf 15944730714125) (lf 15944730714125)) (node (lf 62126769446957) (lf 974903) (lf 62126769446957) (lf 62126769446957)) (node (lf 12685058221) (lf 100067101294636) (lf 12685058221) (lf 12685058221)) (node (lf 16040714443) (lf 9150611986836148224064) (lf 16040714443) (lf 16040714443))))) (node (node (node (node (lf 1335443) (lf 14295916739) (lf 123158993305676) (lf 1335443)) (node (lf 990895282651873428) (lf 55531914428452) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16174817457) (lf 66528440295513) (lf 16174817457) (lf 16174817457)) (node (lf 106115691405495) (lf 123156845821996) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 918828891648401540) (lf 6510288981) (lf 9150666041026793046100) (lf 918828891648401540)) (node (lf 12013887651) (lf 66528037642343) (lf 12013887651) (lf 12013887651)) (node (lf 1482805) (lf 17248952545) (lf 1482805) (lf 1482805)) (node (lf 14161600707) (lf 8855446060660679245876) (lf 14161600707) (lf 14161600707))) (node (node (lf 14295408787) (lf 15101304989) (lf 136354877866086) (lf 14295408787)) (node (lf 15503515811) (lf 62129454063665) (lf 15503515811) (lf 15503515811)) (node (lf 9076653869361651826838) (lf 6715389547731715719196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 125908377247941) (lf 8486457137089800208438) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 118759605059732) (lf 53332220182560) (lf 999880487445594132) (lf 118759605059732)) (node (lf 24741897609229) (lf 1859763) (lf 24741897609229) (lf 24741897609229)) (node (lf 34088820293674) (lf 8486529180390187106332) (lf 34088820293674) (lf 34088820293674)) (node (lf 13826089154) (lf 8855392020763685584954) (lf 13826089154) (lf 13826089154)))) (node (node (node (lf 10000375941) (lf 48933972254741) (lf 125358016593996) (lf 10000375941)) (node (lf 10671579287) (lf 1099004218327990436) (lf 10671579287) (lf 10671579287)) (node (lf 3691421747) (lf 1153058410315284696) (lf 3691421747) (lf 3691421747)) (node (lf 1581121) (lf 7822239241346715402292) (lf 1581121) (lf 1581121))) (node (node (lf 1695889) (lf 15101272277) (lf 8855464099248444571744) (lf 1695889)) (node (lf 55528894341157) (lf 7382777898) (lf 55528894341157) (lf 55528894341157)) (node (lf 29140413874196) (lf 3293467) (lf 29140413874196) (lf 29140413874196)) (node (lf 1613893) (lf 126455917625396) (lf 1613893) (lf 1613893))) (node (node (lf 14295474325) (lf 1826911) (lf 2056358) (lf 14295474325)) (node (lf 12416589991) (lf 140753663541424) (lf 12416589991) (lf 12416589991)) (node (lf 136902151184567) (lf 7527091322972686172188) (lf 136902151184567) (lf 136902151184567)) (node (lf 15503843527) (lf 8855446061760190873654) (lf 15503843527) (lf 15503843527))) (node (node (lf 3959660571) (lf 140752589668568) (lf 972878685991010346) (lf 3959660571)) (node (lf 97318390292645) (lf 2007269) (lf 97318390292645) (lf 97318390292645)) (node (lf 9224218816401005428890) (lf 131951865233436) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121509793849485) (lf 125356808634426) (lf 121509793849485) (lf 121509793849485)))) (node (node (node (lf 13221798021) (lf 48384216432660) (lf 136353133035596) (lf 13221798021)) (node (lf 999903581552459926) (lf 131407143297191) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12550840499) (lf 2105595) (lf 12550840499) (lf 12550840499)) (node (lf 869299194305118384) (lf 100067638165556) (lf 869299194305118384) (lf 869299194305118384))) (node (node (lf 10134659219) (lf 1843417) (lf 126458870415456) (lf 10134659219)) (node (lf 125905692565667) (lf 7584211047) (lf 125905692565667) (lf 125905692565667)) (node (lf 9002839869819446395028) (lf 3309935) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15369543875) (lf 102266795671606) (lf 15369543875) (lf 15369543875))) (node (node (lf 7822230220957683957892) (lf 14966964382) (lf 16846143582) (lf 7822230220957683957892)) (node (lf 12349472934) (lf 811059) (lf 12349472934) (lf 12349472934)) (node (lf 12953526453) (lf 100066027552796) (lf 12953526453) (lf 12953526453)) (node (lf 14497136836) (lf 8855464076158700388406) (lf 14497136836) (lf 14497136836))) (node (node (lf 102265185853586) (lf 843875) (lf 1071975465952673872) (lf 102265185853586)) (node (lf 846771849111306380) (lf 991351) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12685107373) (lf 8412535047308448284716) (lf 12685107373) (lf 12685107373)) (node (lf 120960038027404) (lf 8855392024062220468288) (lf 120960038027404) (lf 120960038027404)))) (node (node (node (lf 112710479093893) (lf 9003002018649834406036) (lf 8855464092651374805076) (lf 112710479093893)) (node (lf 11476967587) (lf 1108012517094375590) (lf 11476967587) (lf 11476967587)) (node (lf 12282388643) (lf 1153058959936684220) (lf 12282388643) (lf 12282388643)) (node (lf 13356277955) (lf 8265096207105371308084) (lf 13356277955) (lf 13356277955))) (node (node (lf 1220629) (lf 770074) (lf 126459138850916) (lf 1220629)) (node (lf 12148056197) (lf 16040902862) (lf 12148056197) (lf 12148056197)) (node (lf 7919296562) (lf 123159530176596) (lf 7919296562) (lf 7919296562)) (node (lf 13758931077) (lf 8486421108292781178934) (lf 13758931077) (lf 13758931077))) (node (node (lf 12416376981) (lf 53332689952801) (lf 101165002129428) (lf 12416376981)) (node (lf 102815948431523) (lf 2023635) (lf 102815948431523) (lf 102815948431523)) (node (lf 1581241) (lf 8855392004271011168284) (lf 1581241) (lf 1581241)) (node (lf 630859) (lf 126456051843126) (lf 630859) (lf 630859))) (node (node (lf 17594132365324) (lf 15504007363) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953460909) (lf 16712130791) (lf 12953460909) (lf 12953460909)) (node (lf 12685058205) (lf 105564659515436) (lf 12685058205) (lf 12685058205)) (node (lf 16040714439) (lf 125357211287616) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 1597587) (lf 14295916691) (lf 8486529206778466173004) (lf 1597587)) (node (lf 990895282651873420) (lf 125909316706469) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16174686353) (lf 8121139304) (lf 16174686353) (lf 16174686353)) (node (lf 105015911309471) (lf 126455380754476) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 918828892453732493) (lf 8120901717) (lf 131955623329876) (lf 918828892453732493)) (node (lf 15235113123) (lf 66528037642341) (lf 15235113123) (lf 15235113123)) (node (lf 29140480991253) (lf 17248952513) (lf 29140480991253) (lf 29140480991253)) (node (lf 15235342531) (lf 9150593965840568942644) (lf 15235342531) (lf 15235342531))) (node (node (lf 117108525670547) (lf 14832804045) (lf 136355548954736) (lf 117108525670547)) (node (lf 15503646887) (lf 17181843694) (lf 15503646887) (lf 15503646887)) (node (lf 12416639157) (lf 94568469331996) (lf 12416639157) (lf 12416639157)) (node (lf 117111747289221) (lf 8855392018564662329398) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 14497022102) (lf 1153045214564942040) (lf 107757508788256) (lf 14497022102)) (node (lf 26391299309604) (lf 1728691) (lf 26391299309604) (lf 26391299309604)) (node (lf 9224227824150620029098) (lf 9150611967044938924060) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 42336164282380) (lf 116560715481146) (lf 42336164282380) (lf 42336164282380)))) (node (node (node (lf 13221601413) (lf 5906276420) (lf 8855473095452583051340) (lf 13221601413)) (node (lf 12819095707) (lf 134155788124324) (lf 12819095707) (lf 12819095707)) (node (lf 3959857203) (lf 9445854497302812229816) (lf 3959857203) (lf 3959857203)) (node (lf 4362584112) (lf 8264961099116549947444) (lf 4362584112) (lf 4362584112))) (node (node (lf 1695903) (lf 15101272277) (lf 9150612004428334268512) (lf 1695903)) (node (lf 11611185315) (lf 7382581290) (lf 11611185315) (lf 11611185315)) (node (lf 3557064724) (lf 3211553) (lf 3557064724) (lf 3557064724)) (node (lf 55531042086981) (lf 131953475846196) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 14295408773) (lf 794719) (lf 16845717546) (lf 14295408773)) (node (lf 12416589989) (lf 17181843632) (lf 12416589989) (lf 12416589989)) (node (lf 1515703) (lf 7822239228152575868956) (lf 1515703) (lf 1515703)) (node (lf 126457663250626) (lf 9150593966940080570422) (lf 126457663250626) (lf 126457663250626))) (node (node (lf 155035032059931) (lf 140752589652184) (lf 972874282441506864) (lf 155035032059931)) (node (lf 95119232770189) (lf 2007253) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224227823600260169882) (lf 136349911810076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120960038027460) (lf 112163071557696) (lf 120960038027460) (lf 120960038027460)))) (node (node (node (lf 1155085) (lf 117112149942421) (lf 8412724220483030745172) (lf 1155085)) (node (lf 53330676293661) (lf 135805189808295) (lf 53330676293661) (lf 53330676293661)) (node (lf 12148170915) (lf 2105565) (lf 12148170915) (lf 12148170915)) (node (lf 1153027620231151800) (lf 105565196386356) (lf 1153027620231151800) (lf 1153027620231151800))) (node (node (lf 10403094675) (lf 2040025) (lf 9150666047623862812768) (lf 10403094675)) (node (lf 12148121765) (lf 201218144985190) (lf 12148121765) (lf 12148121765)) (node (lf 9002857884217955877012) (lf 3219847) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 125907840311491) (lf 8412580088802280210486) (lf 125907840311491) (lf 125907840311491))) (node (node (lf 12282159251) (lf 1843297) (lf 16846274670) (lf 12282159251)) (node (lf 12349472932) (lf 7919648818) (lf 12349472932) (lf 12349472932)) (node (lf 1515701) (lf 102265050841116) (lf 1515701) (lf 1515701)) (node (lf 1769670) (lf 9150611981338590085174) (lf 1769670) (lf 1769670))) (node (node (lf 1286173) (lf 15504023779) (lf 1286173) (lf 1286173)) (node (lf 846773498580074636) (lf 8121147447) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12685107357) (lf 8855256905078282829868) (lf 12685107357) (lf 12685107357)) (node (lf 120960037978252) (lf 116561118134336) (lf 120960037978252) (lf 120960037978252)))) (node (node (node (lf 112711552835717) (lf 9003002017000365523092) (lf 125358553464916) (lf 112711552835717)) (node (lf 12013838499) (lf 1108016365720617126) (lf 12013838499) (lf 12013838499)) (node (lf 12282388627) (lf 17249018097) (lf 12282388627) (lf 12282388627)) (node (lf 13624713411) (lf 8855392017465150701620) (lf 13624713411) (lf 13624713411))) (node (node (lf 46732801187861) (lf 606234) (lf 131956697071716) (lf 46732801187861)) (node (lf 15369412773) (lf 1974385) (lf 15369412773) (lf 15369412773)) (node (lf 7010591510958326464662) (lf 131955623329876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369674949) (lf 112162400469046) (lf 15369674949) (lf 15369674949))) (node (node (lf 14564139159) (lf 53332287299617) (lf 81369229426708) (lf 14564139159)) (node (lf 11544125602) (lf 2023603) (lf 11544125602) (lf 11544125602)) (node (lf 16711688377) (lf 116558702215196) (lf 16711688377) (lf 16711688377)) (node (lf 113813212455107) (lf 131953610063926) (lf 113813212455107) (lf 113813212455107))) (node (node (lf 86322065875085) (lf 15504007331) (lf 86322065875085) (lf 86322065875085)) (node (lf 16174686381) (lf 16712130743) (lf 16174686381) (lf 16174686381)) (node (lf 12684992669) (lf 112161729380396) (lf 12684992669) (lf 12684992669)) (node (lf 16040845519) (lf 136352327729216) (lf 16040845519) (lf 16040845519))))))
set_option maxRecDepth 524288 in
private def p10928 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12640394075833e01d204ac233043901d6119821a8007000c125817f0042072404a849500ea021a04ac02f0129072600180dd0956012402081c9001509760d5828884b30bac190831c83d301ac11f41c9833e07fa0dbc17f004207fc12581b70392002c03880410111038e19282c68007000c06c81db01c60ccc0f4823f00da0fb2071c0a701c5070e0d5825c814f029c276409581c600240f240038006096406c81db012a109c1f984f2812b070c001809504b203640ed825f04e20abc15882b505aa0fcc233836a84e311541b6425f81b2076c158836f04e20b5401f825e8387076c0018259075e070c1f9c1bb09790d9e01f82b104e20b5412fc12d042602ac0d6823884bb067c1444259812a03640ed84eb08b907a6199836882030ccc158836705a2128a07bc2a70615025604a80f70376117a07bc32101b2076c26e847108ba0ccc273407d812e01f204ac2eb02ea0c4c204831d03d20252077c03f0425025611b81d08007017c001401b8036106a02fc1fb00ab03fc165401b887611541b1400381fe07940cf81ab0512000c07784f88007076c08081e5033e001c001805509ee05d427d80f703da006c01884f501b2017c0c384e080bf037406c84c3012a13741f983330862107c12c825f00be09741b443f3882e0fcc12c8333076e11fc1fd425f84be0da21f9c33307e513ee18f82ce89f307940cf84f8894b0bac25244f983ee0c5c16744f780d6076c11f44f5864a09aa080c32702020b3a26cc4d900cd13ce15782b5084513c617a8310813b027411c44ef807e11a2276c09d051513ae19b84e98666110222ac03f08a9139e254803f06d1139623f835089c700fc23944e18666107c220843108d60f6226fc03f0421137619983aa8193040406444d1839207da238c3330861105e19982b1082e0d8416a8467807e04aa231c03f025d118605d82388387070c1d6445f81760a3222ec333083d097e01f809708b9097601f809708c1096e07f82ce84b3088c12d825904be0974106846284b7117c238825b08cd119623f839488bf0834232825b08bd132615184d0866f0bd419b44b1848212c2098c17d026107fe12584c882bf057c0ff41138096044a26dc04d043d136601a806889af004402a44d5835e12ba269c2410439032619382cc8137026c06444d185e60c1a267c10d05ad1336253821e82cb036c0b24265812e0992265c0ad025d12fe13b828a853f0c9c25f429b853e0b6c14d44c9804207da263c10d05f112ae0bf84aa898b0b8c17380a88987038c06f811b02ea05a2243c22906c10af601682bc814705dc243405b8146037a01dc03b00b512b60b884ac8983076c15544bf862605c418e414785aa04b2089c147022512f613b828883870ad413a82aa836b05fc01080f280cb06d40e1800a8053055c032400f801e00a20ffc323046607fa17cc2f904ea0b5a25dc0f901cd09861008260897306bc10744b783ba11da25ac0bf051512ce01e8468896308b410d4473821a04aa235c22b08fd11a61158210814b029405382e884bb097412c825f08d50976239825d08d112be1398284811b023401c805a8227044c0be8132895b061408d81668957092c010808a895308941084131809604ca05bc0b70261129e1718288894b0c7c18e42c9864e041416444a384560c22250c1bf04411226192826e84cf088c1334457854e0c1a22ac2270421114e18c82c683370c9c082819a88a309ec13c800a889f0bd4184444d845e099a224c223009a087219bc22706110cd605f8130866709cc158426d846a09a6136831704d10cbe0a7805a834f06e40f741a5834e0694174432b812200c218dc189031605dc187431583160c3e08d848a81330cac1978098806b00d402d430d833a073a0a2c10d025104fe09f82df02890bc6199833485530924246428f85d61152145c2ed051504d61788134826f0bc409b4169862605a210ec2ef04390a36176828e84730bb4146422185de088210dc2ef0435087e177821e82670bc4099413985e204e2098c2f1026107fe175830e82df0c4c0b7416b862605aa0b3c31302cd066617e830c81070bc4244407980f201ba040c083063602020cac19906320652066c0cd062a1122066c0cd089a0cdc15481ff04710aa61548452819b113406684508553115c154844e893f00b401142fb85f60b5a24ec00f00451246127823c880f0774203410f821e04aa225c14f02810c560468490847308e422541ff862a07fc16782ba8937043c0944499805e079224bc00f0049125600280e2866f0c4c05180e286570cdc195449384e60aaa248c313007201d2247c0f9031d0c461148308861b0bac18f830c82a30bac0a88310813f027c005415b82ee012c175811502b604ca246c04d0109104e0b984128323025c0c8441382ae0bbc08a805102651046189816902d6048406f428985da0a22207c48b0817027406f440983f2068c0f242a18812102c15082a70821102e20982a3081d10262058409054a101a0b6c31302ea05b2245c31302d912260b981150261027e04f80a105d1115617e83108473114c11c845484a70bc405f828e84a3094c0178250890f092c18e448583ba08ea241c1dd055d12060ee823e883308a4113841888ff0bdc184447d840a081c005447b86120b4c09441658222060c0b244798146032223bc24f0475) (ReplayFast.packedGroup 6 0x5ac06c84e9001a07840fd8021019200bc0f1800702ea05ac0cf81ab0352000c0ed8239015603b41668317043e00f40a3817e80430034001802103c606a40cf81ea804702b40654021801a01540f181c303b6110420a838907da0dba006c055001a0e9c00fc1db08ed003600680230042000c00f8247008e07fa011c00d02ee000c02a802300de0b9c0bb81db00f901be173800300aa076c22081c500de1262011c24700fe01cc22082730176008c06540bb821a0f82039c101024201ca03fc17703b6046c039844100fb0ccc06c849880e705dc12381c500de087c0fb807f091500360018169048e015405d800d038e05b4079821f03ee00f400b807c801b05a40ed849306660acc06c800d040a081c0db81e4801b0034039824703b6087c01e8477062900360ed833301b2124c159800d00e706b42578023815a0e22006c247043e01cc18c81f7059a003401980228177015400180df038e05b40798175048e087c01e807301760f5a03ec36f087601f41ff40df800605a402a81db025a11dc217405581ea07840fd82c901ea07840fd805501ea078c0cf81a9000e00240f0800301be077c0f5c24909b507a613d828880e7046c03980370915072606f848a820305dc0b48247038a070c03781c903ee079408d801d020107260bb8247038a070c03781f709160074038800a82df11fc1ec416985de091c14f40f5800606e417a840901e9011e02380dd02d105b6173820702de07240b64089809a1332023c1770112011a0bfc16b01b20ac20b7c2e7040a081c0bf816e830f09040c341df83f606de017825e81e705d40f580f2817705d405d412d848e114c0e281c3063207dc0f2802d005e01bc011800102d5032e09680cb050906d601e8472816709ec059828a83330fbc00c837c830f0c9422640cb835a00f410f40b584620872051c47308fe00f4111821c8007000c05180b480df01bc06f4003800602d40c38429000610240e181e503f6032c21182f3037603d20c3c1c303c502d60c38325082e02d20c3c00303b60962080c02f03be002c0c5812302cd03d6184822303a102d6001841e813b09cc267837280df09ec04e40038006040403780a383860c840f2406f863e0bac0ed801b00be0dac1b4405f8626028a00dc31f0035000e001805f048613d202fc003064a006e15781e08007040402f8003038607940fd82c9038607941578319081207ec0f180cb005e076c00d836f088a09d415880d9047e01ac0c3401b8812006c11181bb03a1006e0ed830905a20bcc17b82b103320f72001c05f000607b40f14003803605d40db8003004202d407a405f80be04040ed81b500de0dbc220838909d205dc05680d9028a08fc1f0806b061d01be15f816303d2124c11f806f065a0bc426482b683d30da4218817704560c2416882f7047e0ac41ec806b01b20c3a0dac34b07560ec40bb833308ba066606c811b0931061e18d841080bf061c02f81e0830f006c001816981fe06d2080c21900ee040400d8187064e05a4229803f03b60b2415984930556110413a8211033210f20b4c1e9064e114c0b441e9864e09aa0b4c1db007e084c23984cb07b207a40b4421388d20e120c3c1db030e09740e181e506420abc192821284bb061c08081db04ce105c13581db04b9099e192831f042711dc21d41878202086401f8213030e07ec0f281c30956099a0c3c219007e084c0ed81870386079401782af063201dc1b380d902d6048c24c418789560b1a039c11b0916061c0394267807e0db4108824304cd12ae192836c820307840f181fb0012001c08080df059207ec017807704bd04060f1800703c207ec017821900ee05d4064816b01b2040416381db063e0d9c274410180ee07840fd80c903c6001c017817502d6038c06c81db06ce0c0c06c833300ee0402135c24304d5086610c81db09560eac24982b3058e0c7c1d844ab8386079419083b0893307a4245449584560ea2229c1c3055e079210cc1db04320ccc24980d9056608fc163806b06320c94245811b08b9097e229816b80e605aa10cc3ab038607941578325043105ae12f816a829b046c256818505fe053402d814087af11cc1eb447185ca103a230c0ab05150b4e08382ca842704bc09582d304260a0c183445f820e00c222ec3a90456119220bc1db06d50fee056812887db0064056849301d60acc07c82ca8333088c0cc43cf815a051214dc20d095d03960d7833303ce039426a40cb897e0a6c06582ca86db13bc218436b89260acc163417181f20b3a0b4c171023606140b44361815a1352190c31f055d0c760868270862b11cc1e742b5864a096a05dc0ff01750abe0fd82c684e302ac09441018202089c112842e8203036426f810106c107b60d581ec817702ec07841ed833e118200dc00302ea006c0f680f284bf01cc18a401b89ea006a12cc4770835006e0ba8313094a076c10c84770035061e08d818702cd08660ed847707510726047807281e703fc079404788fa086c10e819f008e002a044c19f0432002c0388088838f037400f847d048e071c0e2821f008a07220e3c247062605d406e80d903b6097c12c81c7044609c212fc0d904bd071e00f847d048e086c157821c82a30bfc0a8401f848e071c00f81f6855f067c022800a84e3113c274425f83b60ccc12ec4770861072612e800a82ff)) (q (ReplayFast.packedGroup 6 0x5b60fe82b881af0bc4198409b8136035a0b5c3f707f208ac1ff4169871208a41c24163849607ba0afc38f06e602b41e5415b87920f9c0c183f6826b017c09a4017848a005a0acc069065e018a0a9c0c701a9053611881bf03b1052e1168488828306fc25384b08277090411684a08273031c14e82e5028104de18c825a82630a8c210412d8492087a092c247044104861958066802b0a1c00a411d83f2068c0e740c3829205040a180d502060caa00ac0150185004e0ab8012823705cc09b4013817e02cc129828b026a068400980430015044e113835a816b092402680b48223057403341018222060c09d40fb837e12f2039c17d00e5006e0bc801a81ef091c0d340a782e6029a05bc17b016d03ce14480b300c9039e11784d281cb09dc25a40cd80ae050a05dc319059d022e1248497011502c6180829c814f0454099409d83ca0332004c02b001102660ce8095822e0464005408981920c2203ec11d023e002a03cc3e709360e82039c04b027101c6111802280d70c2402ac2f707bd008e192824504dd006e0a9819a802f08d4244400d846a0762004c02d04a9000e0018094800b06b40ea400380060b9c00482490892006c002400980d6008c00b80090006046c006837305ee0272006c055001901ae00b82730012000c08d811502160e3c17b82d68047005c00dc0090006046c0b4400980120014001811b022a08a42324009800a000c08d810b07f608a400d4007844611fa002c005000e09cc001811b004600241bc4023800e005c12482730006042c1738022800f000c08a806a800701e40398071024a000c124817704a201f417a8457000e10e203cc005000610ea039c00300e201cc00b407784fe04b2039c41b01320e12038c00300de0ea2001c00302ee0222003c007034d01ae00283b080bf02c405e800a80b70c04063827d03960a7200dc47f06f5000e00b801b0456016c03c820f097206b41cd824b000603dc1d74003800607bc12681db0475016e00d8113045605dc039806b00ee11fc1df820f047e092c02f401b8706006c1d080ad045211ea00dc16b02ee029a00bc005003611040028389002e01c400283b1015a05141f084ad030a052c06c84bb0329005e0028389000a01c400b811b07620f3c1f04017800a02ec038817707620ffc05680e5095e10540d6824b00b601ac11e823f049a005c001844680b702b4245840f01b2016c07380f901a102ee0028428813302b4043c4cb053611ea03cc22b08f6083c141830a80ef06bc26a80bb0429015605684af041a04ba002c055000a006c2184055800a01540a6807680ab00140bb805500f2046c03ec40503ba01f203cc00500ef056c03b4055800a056c0bb824b00ee046c18984a507f20e1402a807c80ef0e141e883cf075101561d48439015a005a006c3cf0781001600d8005029a00340ad816300ee06341d583d9049e043417c843d09220bf403c815f083d003602a8005010e09240064087829a058c0c6807704e6093c043823d00f308942548263013201e2043c009079101560bb815b049e12141cd8491049603cc0358084801b057c16e8086800b006c02a8005096e1032002c05502b612dc175817707360dfc0568491028a12bc03583bf035a046c17f800d000903960ee80e4817700f40558136802f076c07d80eb002e12bc0d681f080ab05ac02a809580360d0202ac15b049601540804087809a025202ac31302ee092c25282eb00aa046c17f848d0009015605d8087021a0152043c3df06f603ec05680eb002e021a05dc0bb077104060bb808501e700f402684a90741017602e8084819706e403a40bb84e6002608682fa800b0c4c0e4848b000a0022052c1a5039d00260048209014901ce2078072814f103c025813680e712cc09b401b80e6006a038c11500df055c098401b80de10ec00d8071075101be05d8177014e03cc035806e814f006c03884b7073501c60bb811502b20cd202fc1db035a07ba00dc177003605ac02f401b82ee006c065807107a2046c053407188c2051202fc0cb014e0a2c08582708037040400d832300be01ac038401b80d6006c038c4810809006e08081770626092c2528439003a092c03583f9070a03ec038823f03b607d414580170035015602a812a80df029c037812102460192080c0bb00e60402096c0c50539040621d84b7082901ce05d8101025a01cc25b822b08fe0efa039c11b0456083c0d6807302d701ac248407382ee01ca096c12d044e05a623f83d0828f089c23f412d82361014240806b02ee029a080c12d096e0402096c07f0801040603f841a81eb11fc1e44073819601ca079c23f03ba1052076c0c1051901c613d827900e1037e17b82f307890076125801d09a1032e172827b039102ee0dd80ba8007000c0f740c985ee0bcc1ee40bb817609e414440bb849607dc00e81e900e1029e0e480a7091501c60bb80bb001601c40e440bb8242048c005407f837e01fa006c24900190226124849100d6123203fc249011101d6124804d04620882039c40f047101be14484710519017e176805e801b08cc0064055807a0212023c237051d008617a8306803702ac075400d809a0882003c003000e006c123832103ca06a403a40078006061c02a83b1001a078c0cf81a9000607ac00681e103f60084064817503c6001c017805503b6) (ReplayFast.packedGroup 6 0xeaa029c059070d00ce0be80530065005e0058003001e005c0384059887a0f3c1d6400b80060164005814d0016023c001803f0012032403982a3075609d42674073800600fc21e80c7075900fe00483d905460f72011c2bd05a5002e00180090016003c050804900e201940598023007e08ac27183a88047048c0114071806e0a8c037c227083d00de211822b0869008e0b980bf039200dc08d400b80120c0c005800f014201240b4816b01c606440b283ea8017000c004815d0015003e00480030111002e082809a8007003c0058003045a008a001c00b089e088c0078003001201d402680b5038211f403480c501c2131403180cf011a02ec15440338116066a008c05302fa04b409981c103660252005c00f001601c4227400b801e002c00884bf015602fc1828009000600cc03c814509290046007800b0022088c0ab80f280930f4411583c880670f4425183c88017002400584bd035a083c07a400b8016002423f83d9077e12e41e4400b801e00cc0378073022e046405e800b0362072c0e9403387e6004600780030012004400dc47f002b089c01f4011872a0ed4043849a801f0044072801b001e00440048359068e0d540b2804906ad003e019801b002200240078049002a0024076833702b5003e00d80110012012400d803304ae0a4407080d30446064c00783e307fa0df40cc827301b603a422c80d70559034e01980e1003600441f1837d01b6055c11a846c8067006c0088009006601260ab8048806700cc0478010806700cc00d800901a611fc071819102f20faa071c18302b608ac1f540d380120cea019c01b00220024019808f82ae023a019c3b905ee00cc184408f80a208c40344049822a05cc0418049011e103a024c11502e6020c20581668037006c008c009002203ec0248395019b0bdc060c18d0611012600884bf01560024024814506a9012600884bf015603ec0a280ab0012118c1e44011802203040a580488183030408682f70279031e08682f7018704a414082d6818300241ec800906f6002400880ad025e04a401e82d5050a06b40ce84f107a102c627883ca802300441d08011083e00440048339079e0e0a008c0b1002200240a3838b02ee0e42058c45500220024058814508aa0d1c056836881630d341a883610689021e1bd80ad07b1004600881b9016203da008c011009e11fc1118193007d013e00483c88023051c0048011009e0d241a880870689013e0088009009e06b422a84af0721013e02781d880230024008837506e20d1414180ee802300240088349015a0d42008c00900220a0c1ec401181de0e44139801102be08ac10740b18812074a02dc1b900b603da009c0bf05160b94009406b801201aa052c31d097d027623f83d480c30a3410d8205040e018203ec23103b1019e0e9811d014a058c24f81f280c302cc060800a80b710240e84057808a039a004c00900ca015c0a78067009f088c227403f8452106a019c229044e0fc2008c0e3009e00ca004c0090022016401f400f801e076202cc325046a075c0ec830d03fa0b1a027c2b3098100fe0278431007e0bcc188404f854600fe00884f1086900c611881d6805707040ec401f84fe0b8c13e8045043900561928171031d004600480150022053c11a803103ae054c0e68107024100560a4803e802300ac0048031029e0044063805b02a6034c07c80ff015600541fb83f906b20df407583ef003e03da015c009006206040a7802a809313c41d440118012053c008803f820a054a018c14f018e0c042258139027e062c0fe805908be054a008c011001100ae24781528023082c02d80c70602053c066815301a603fc083805f0022060400a84d70056088c034402b81f200ac24783968057063c105803f042100561808003031201640a18061009201f2008c14f018e0c0409c813f039a00c2004c11f054e00241518442801300240d1801080130024008c11f05460a9c00884f10865004618080c700b6053c066815301a6013c00a8109005600b404e819505de08c40ac81d9042e004200ac05b0602053c06380cd01a6013c02f80b105ca005406181cd03a5065608f82a70606065422741a189e20e9208fc43f054a10f408f81a103470c040638149019a016c058823505c60b8416c80d3002201a208fc1a10013016c0638301029e03340a980d3009e0424004826c819b047c06641a189e210c2058c0c706020a6405881cd057500c602c803083270c94121826e81db08bc0764097812e09941628192833f03142624197822a055c05b417985ee04020aac15502f20ca40cb412d80a605f409682e70265052e120814a8337092411040d78336035c16182b6833b08b4120822083370b0c1014195883210dc1128424831b089c1d0418788ea0b042374033864a090c16781f50066061a0c5c2df05ca0a620c3c1f5093a07ba0c2c22d03b105b6118812481430d8c115835e809f02bc05c800a808b0114027800a813f0a540b640158142005204dc09b01a90046008809e82ff089c107403b83b20c340eb4035807600d410e417b8366086a01fc3f7007e0d62075c01901d504d60dd8288811f023c0c540f3809601a2076c1570482014410e82e7040a081c09a407382ae01ca032c0f30166114403280ec824b06e40924177844e12e208dc115023505d6149829705d1))) (q (q (ReplayFast.packedGroup 5 0x55c0aa84d901220442002c1570002007c0228227001e0fd4012838102ca00141f24025832e04041f24005814e020c02180ab00be12bc0e58004803f000419b8026803b00340728032802b000420c8024801b006400e80150282002400681ad019a05fc1c6401d802a007415383aa803b005400083ae802b007c00e82a7054a005400c800100120c0c0a0818506ca0f4c0d681b908e60a84203803e803f006400a822d003a0a9c0a0802b001200c40e683d9045a090400f800101460b7423e80c505760a6200ec039003200540008141003a01ba01cc01500320504000822d005606140d981ad001200c400b801d821a0024000814100aa051416b8281087d005e1168241003e015417783d504e612bc05580ad06ee00e4095801d02160c4c00b805702ea03740544017802e11f201cc12705ad005600a8039054a0cdc2114015889e005400c8009009e0294038404f801a06b407780a5009d00e600c8001001a06b401c833706b900e6077833e804f11fc007401980b6053400c805b00720a9c1d1807d037208a41cc824f04c1006602d814d0012016c01c82a700b200e41538019090e0064111800900720a9c01383cb080611cc0ec81dd035a00fe0f3807b047d009e11480198012016c01c82a709ca00fc03380fd0206009c23f83cb06ea0eec00c82010462116a033c2a70002002423f83cb07760804118803102ba061c04f80d480b7016c039805b0452019a02dc06b021a11fc114833d08ce044a005c00b08fd00e602d814d0071016e00081a100b6031c000800900ef13c41e6405b8002002402d405980b202c2039c00908c901c6113834e80cf12541ce40398002002401c8067072500e600080090072106423f406f80120f5415183da80d700241e4845506a9019e1cf846b074900e61e68039078d016623f822300b1016e029809c80b306d4092403f854e002401f4053845210b2022c227083900fe18482f707960edc04b8350807313bc1a94033800200240058025054e05ba012c00100d5008e16e807708f90076095810f021a0eca00bc0dd033d0056000844f044e109c153841e801f00241e382a70785002e20c82a700dd000600b800b0002002407f8137059e003c18b8014802f000407f82cb059e0c5c0058017002b02e4057847d0462005410e401781a20a540184015846205ec022400f81a211e4078400b8002113c15a801480070c2417b82f301be0ef425c83d28003002c00780170006002401180650002010401280890446018c01c8080802f002c00782ed000606ec09a801d05c20b9416d8066801f000c011803f0016005c007822300b600cc02982a3098e) (ReplayFast.packedGroup 4 0x2c0018049089d002e0a680078006000400482a707b1000e17b8309000e00440068075038202d423e82e305ba000c065800b00020a9415382290856031414c82b30746100c0a2848301560364262401185ee0c24003805102da000c0058001054e055c00884870452100c209848100da0fa2005c007001208b412080ed003e0032003c00300020a9c0a3841e8007000c07d80068007000c00d40078006004c00c800b037e09240038060801700041528003006e11fa001c013001a0504004800f007a0bdc23980c080030004004800300ee002c00b82f7000600040d0810d08fe030c029400b802e0054001800102ae00440054017802a01fc00e4015800600340478014800700040048025005200240008003001a0094013806f072601340ce80e7035a07040d980170045009e001800d00020094004802700530cdc1e34027809a04ea012c2350012000c0068245003a007e0268063006a024c134401d8002051c213400f848a08d40318069011a017418c826e800708d40048003009609140be8085011a00a2001c013001e08d4000800901da055c002800303b2075c01d81bd013200b405b81090135000e00280010012000c19b81310089003e11a8009001d001600680e5000a0a9c19b841e800b000400e8235001201540068005001f)) (q (ReplayFast.packedGroup 1 0x5840004003800208dc023803b005e054426c4001868600840048001054a000c0058005066e0f12002c00d000e002c0028009001e0104032400d8012) (ReplayFast.packedGroup 0 0x6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10928 : (runProg 5 (evenMask 217) (s10928,get4 s10928 0) p10928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h76 h80 h84 h87 h104 h107 h109 h116 h117 h118 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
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
  have u100 := (R (R (R (R u3 Z4509 3) u36 36) u63 63) u127 127)
  have u43 := (R (R (R (R u3 Z4617 3) u63 63) u107 107) u127 127)
  have u45 := (R (R (R (R u3 Z4645 3) u63 63) u109 109) u127 127)
  have u53 := (R (R (R (R u3 Z4717 3) u63 63) u117 117) u127 127)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s10928 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z2044,(R (R Z5716 u63 63) u127 127),(R u65 Z21 65)⟩,⟨(R Z699 u80 80),Z2564,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1223,(R u121 Z3059 121),Z1223,Z1223⟩,⟨Z1553,Z5274,Z1553,Z1553⟩⟩,⟨⟨Z293,Z2188,Z5780,Z293⟩,⟨(R u65 Z847 65),Z2667,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z1279 121),(R u126 Z3302 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u65 Z1695 65),(R (R Z5381 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨(R u76 Z467 76),(R u126 Z2386 126),(R (R Z5862 u63 63) u127 127),(R u76 Z467 76)⟩,⟨(R u84 Z906 84),Z2885,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1389,(R (R (R u3 Z4689 3) u63 63) u127 127),Z1389,Z1389⟩,⟨(R u100 Z1753 100),Z5466,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7078 u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R u121 Z2958 121),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5036,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R Z5508 u63 63) u127 127),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2131 u107 107) u109 109),Z5740,(R u65 Z33 65)⟩,⟨Z703,(R (R Z2607 u116 116) u118 118),Z703,Z703⟩,⟨(R Z1232 u87 87),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5312 u63 63) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩⟩,⟨⟨(R Z298 u69 69),(R u43 Z2248 43),(R (R Z5788 u63 63) u127 127),(R Z298 u69 69)⟩,⟨Z859,(R u53 Z2735 53),Z859,Z859⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u126 Z3306 126),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u65 Z1703 65),(R (R Z5402 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R u76 Z477 76),(R u126 Z2393 126),(R (R (R Z5964 u4 4) u11 11) u68 68),(R u76 Z477 76)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z2926 u116 116) u118 118),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u84 Z1425 84),Z4937,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z1757,(R (R Z5472 u63 63) u127 127),Z1757,Z1757⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R Z2502 u80 80) u104 104),(R Z7464 u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R u121 Z2964 121),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1496,(R (R Z5046 u63 63) u127 127),Z1496,Z1496⟩,⟨Z1955,Z5566,Z1955,Z1955⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z2159 u41 41) u46 46) u58 58) u170 170),Z5745,(R u65 Z69 65)⟩,⟨(R u71 Z748 71),Z2613,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 Z1248 57),(R Z3121 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5321,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R u100 (R u76 Z2283 76) 100),(R (R Z5842 u63 63) u127 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u84 Z892 84),(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1336,Z3694,Z1336,Z1336⟩,⟨(R u100 Z1739 100),(R (R Z5417 u63 63) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z5992 u4 4) u28 28) u68 68),(R u76 Z482 76)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R u57 Z2939 57),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u76 Z1430 76),Z4960,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5493 u63 63) u127 127),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩⟩,⟨⟨Z631,Z2507,(R Z7809 u104 104),Z631⟩,⟨(R Z1124 u118 118),(R u126 (R u121 Z2998 121) 126),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u126 Z1530 126),Z5193,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z1972 u104 104),Z5610,(R Z1972 u104 104),(R Z1972 u104 104)⟩⟩⟩,⟨⟨⟨Z267,Z2177,Z5771,Z267⟩,⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z2661 u116 116),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u121 Z1271 121),(R u126 Z3203 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1657 u80 80),Z5367,(R Z1657 u80 80),(R Z1657 u80 80)⟩⟩,⟨⟨(R u65 Z424 65),(R u45 Z2310 45),(R (R Z5851 u63 63) u127 127),(R u65 Z424 65)⟩,⟨(R u84 Z902 84),(R (R Z2874 u87 87) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1340,(R u3 Z4329 3),Z1340,Z1340⟩,⟨(R u100 Z1749 100),(R (R Z5442 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u76 Z525 76),Z2459,(R Z6977 u104 104),(R u76 Z525 76)⟩,⟨Z1023,(R u121 Z2951 121),Z1023,Z1023⟩,⟨(R u84 Z1435 84),(R (R Z4990 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R Z5498 u63 63) u127 127),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116)⟩⟩,⟨⟨Z653,(R u121 Z2541 121),Z653,Z653⟩,⟨Z1182,(R u57 Z3033 57),Z1182,Z1182⟩,⟨(R u126 Z1539 126),Z5220,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u71 Z2016 71),(R (R Z5637 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z2055 u8 8) u36 36) u39 39),Z5732,(R u65 Z23 65)⟩,⟨(R Z700 u80 80),Z2576,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u84 Z1225 84),Z3071,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1554,(R (R Z5276 u63 63) u127 127),Z1554,Z1554⟩⟩,⟨⟨(R Z294 u69 69),Z2242,(R (R Z5782 u63 63) u127 127),(R Z294 u69 69)⟩,⟨(R u65 Z849 65),Z2668,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z1280 121),(R u126 Z3303 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u65 Z1698 65),Z5397,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u76 Z469 76),(R u126 Z2388 126),(R (R Z5867 u63 63) u127 127),(R u76 Z469 76)⟩,⟨Z915,Z2888,Z915,Z915⟩,⟨Z1391,(R (R (R u3 Z4729 3) u63 63) u127 127),Z1391,Z1391⟩,⟨(R u100 Z1754 100),Z5467,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7079 u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R u121 Z2961 121),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1447,(R (R Z5041 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R Z5520 u63 63) u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2136,Z5741,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z704 u80 80),(R (R Z2608 u116 116) u118 118),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1235,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z1235,Z1235⟩,⟨(R (R Z1604 u87 87) u127 127),Z5316,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z2254,Z5838,(R u71 Z320 71)⟩,⟨Z864,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),Z864,Z864⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3443,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u65 Z1704 65),(R (R Z5407 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R u76 Z478 76),(R u126 Z2394 126),(R (R Z5968 u4 4) u68 68),(R u76 Z478 76)⟩,⟨(R u84 Z997 84),(R (R (R Z2927 u104 104) u116 116) u118 118),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u76 Z1426 76),(R (R Z4951 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u100 Z1794 100),Z5488,(R u100 Z1794 100),(R u100 Z1794 100)⟩⟩,⟨⟨Z599,(R (R Z2504 u80 80) u104 104),(R Z7465 u80 80),Z599⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R u126 (R u121 Z2992 121) 126),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1497,(R (R Z5050 u63 63) u127 127),Z1497,Z1497⟩,⟨Z1957,(R (R Z5571 u63 63) u127 127),Z1957,Z1957⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z2161 u41 41) u46 46) u58 58) u170 170),Z5750,(R u65 Z70 65)⟩,⟨(R u71 Z749 71),Z2655,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u121 Z1265 121),(R u126 (R u121 Z3157 121) 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5324,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u71 Z363 71),(R u76 Z2284 76),Z5844,(R u71 Z363 71)⟩,⟨(R u84 Z894 84),Z2825,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1337,Z3756,Z1337,Z1337⟩,⟨(R u100 Z1740 100),Z5428,(R u100 Z1740 100),(R u100 Z1740 100)⟩⟩,⟨⟨Z485,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z6008 u4 4) u68 68),Z485⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R u57 Z2941 57),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u84 Z1431 84),Z4963,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),Z5494,(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R u57 (R u53 Z2512 53) 57),Z7812,(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1126 u118 118),(R u57 Z3020 57),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u126 Z1533 126),Z5215,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5611,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩⟩⟩,⟨⟨⟨Z289,Z2183,(R (R Z5773 u63 63) u127 127),Z289⟩,⟨(R u65 Z840 65),(R Z2662 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z1274 121),(R u126 Z3209 126),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1658 u80 80),(R (R Z5372 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u61 61) u173 173),(R (R Z5852 u63 63) u127 127),(R u65 Z428 65)⟩,⟨(R u84 Z903 84),(R (R (R Z2875 u87 87) u117 117) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1363 u19 19) u28 28) u155 155),(R (R (R u3 Z4365 3) u63 63) u127 127),(R (R (R Z1363 u19 19) u28 28) u155 155),(R (R (R Z1363 u19 19) u28 28) u155 155)⟩,⟨(R u100 Z1750 100),Z5458,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z2461,(R Z7027 u104 104),(R (R Z545 u67 67) u107 107)⟩,⟨(R u53 Z1032 53),(R u121 Z2955 121),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u76 Z1436 76),Z5014,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z1871,Z5500,Z1871,Z1871⟩⟩,⟨⟨Z657,(R u121 Z2542 121),Z657,Z657⟩,⟨Z1197,(R u57 (R u43 Z3034 43) 57),Z1197,Z1197⟩,⟨(R u126 Z1544 126),(R (R Z5221 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u71 Z2019 71),Z5641,(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2117 121),(R (R Z5737 u63 63) u127 127),(R u65 Z31 65)⟩,⟨(R Z701 u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u84 Z1226 84),Z3079,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1580,(R (R Z5297 u63 63) u127 127),Z1580,Z1580⟩⟩,⟨⟨(R Z296 u69 69),(R u43 Z2243 43),Z5786,(R Z296 u69 69)⟩,⟨(R u65 Z854 65),Z2671,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1288,(R u126 Z3304 126),Z1288,Z1288⟩,⟨(R u65 Z1700 65),Z5400,(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R u76 Z470 76),(R u126 Z2390 126),(R (R Z5868 u63 63) u127 127),(R u76 Z470 76)⟩,⟨(R u84 Z947 84),Z2897,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1392,Z4922,Z1392,Z1392⟩,⟨Z1755,Z5468,Z1755,Z1755⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7164 u104 104),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1082,(R u121 Z2962 121),Z1082,Z1082⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5042,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5548,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2151,(R (R Z5742 u63 63) u127 127),(R u65 Z66 65)⟩,⟨(R u71 Z742 71),(R Z2611 u118 118),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u57 Z1239 57),(R Z3118 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1606,Z5317,Z1606,Z1606⟩⟩,⟨⟨(R u71 Z322 71),(R u100 Z2279 100),Z5840,(R u71 Z322 71)⟩,⟨Z882,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),Z882,Z882⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3447,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1712,(R (R Z5411 u63 63) u127 127),Z1712,Z1712⟩⟩,⟨⟨(R u76 Z479 76),Z2401,(R (R (R Z5980 u4 4) u19 19) u68 68),(R u76 Z479 76)⟩,⟨(R u84 Z1001 84),(R (R Z2928 u104 104) u118 118),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1427,Z4955,Z1427,Z1427⟩,⟨(R u100 Z1797 100),Z5491,(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z2505 u80 80) u104 104),(R Z7648 u28 28),(R u45 Z609 45)⟩,⟨Z1103,(R u126 (R u121 Z2996 121) 126),Z1103,Z1103⟩,⟨Z1498,(R (R Z5055 u63 63) u127 127),Z1498,Z1498⟩,⟨Z1959,(R (R Z5576 u63 63) u127 127),Z1959,Z1959⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z5752 u63 63) u127 127),(R u65 Z71 65)⟩,⟨(R Z754 u80 80),Z2658,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u121 Z1268 121),(R u126 Z3195 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1653 u80 80),(R (R Z5326 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩⟩,⟨⟨(R u65 Z415 65),(R u100 (R u76 Z2286 76) 100),(R (R Z5846 u63 63) u127 127),(R u65 Z415 65)⟩,⟨Z897,(R u53 Z2826 53),Z897,Z897⟩,⟨Z1338,Z3824,Z1338,Z1338⟩,⟨(R u100 Z1741 100),(R (R Z5430 u63 63) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩⟩,⟨⟨Z491,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z6020 u4 4) u68 68),Z491⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R u57 Z2946 57),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u76 Z1432 76),(R (R Z4965 u63 63) u127 127),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z5496,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R u57 (R u53 Z2518 53) 57),(R Z7845 u104 104),(R (R Z651 u69 69) u109 109)⟩,⟨(R Z1127 u118 118),(R u57 (R u43 Z3021 43) 57),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u126 Z1535 126),Z5216,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5614,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩⟩⟩,⟨⟨⟨Z291,Z2185,Z5776,Z291⟩,⟨(R u65 Z843 65),(R Z2663 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z1276 121),(R u126 (R Z3210 u118 118) 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u65 Z1689 65),Z5375,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨Z440,(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u61 61) u173 173),(R (R Z5856 u63 63) u127 127),Z440⟩,⟨(R u84 Z904 84),(R (R (R Z2877 u87 87) u117 117) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R u3 Z4561 3),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155)⟩,⟨(R u100 Z1751 100),Z5459,(R u100 Z1751 100),(R u100 Z1751 100)⟩⟩,⟨⟨(R u76 Z575 76),Z2463,(R (R Z7072 u28 28) u80 80),(R u76 Z575 76)⟩,⟨Z1054,(R u121 Z2956 121),Z1054,Z1054⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5018,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z5502 u63 63) u127 127),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u121 Z2547 121),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1219 84),(R u121 Z3046 121),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z1545 126),(R (R Z5246 u63 63) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u71 Z2022 71),(R (R Z5642 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2119 121),Z5738,(R u65 Z32 65)⟩,⟨(R Z702 u80 80),Z2596,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u84 Z1227 84),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1591,(R (R Z5306 u63 63) u127 127),Z1591,Z1591⟩⟩,⟨⟨(R Z297 u69 69),(R u43 Z2245 43),(R (R Z5787 u63 63) u127 127),(R Z297 u69 69)⟩,⟨(R u65 Z856 65),Z2677,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1296,(R u126 Z3305 126),Z1296,Z1296⟩,⟨(R u65 Z1701 65),Z5401,(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩,⟨⟨Z473,(R u126 Z2391 126),(R (R Z5872 u63 63) u127 127),Z473⟩,⟨(R u84 Z952 84),(R (R (R Z2925 u104 104) u116 116) u118 118),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u76 Z1423 76),(R (R Z4936 u63 63) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z1756,Z5470,Z1756,Z1756⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R Z2501 u104 104),(R (R Z7463 u80 80) u104 104),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R u121 Z2963 121),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1495,Z5045,Z1495,Z1495⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5550 u63 63) u127 127),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z2157 u41 41) u46 46) u58 58) u170 170),Z5744,(R u65 Z68 65)⟩,⟨(R u71 Z745 71),(R (R Z2612 u116 116) u118 118),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z1242 57),Z3120,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5320,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u71 Z331 71),(R u76 Z2281 76),Z5841,(R u71 Z331 71)⟩,⟨(R u84 Z891 84),(R (R (R (R u53 Z2743 53) u54 54) u61 61) u181 181),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3470,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1729,(R (R Z5416 u63 63) u127 127),Z1729,Z1729⟩⟩,⟨⟨(R u76 Z481 76),(R u45 (R u43 Z2402 43) 45),(R (R Z5984 u4 4) u68 68),(R u76 Z481 76)⟩,⟨(R u84 Z1007 84),(R (R (R Z2930 u104 104) u116 116) u118 118),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z4956,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5492,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩⟩,⟨⟨(R (R (R Z620 u5 5) u9 9) u15 15),(R (R Z2506 u80 80) u104 104),(R Z7723 u104 104),(R (R (R Z620 u5 5) u9 9) u15 15)⟩,⟨Z1108,(R u126 (R u121 Z2997 121) 126),Z1108,Z1108⟩,⟨Z1499,(R (R Z5056 u63 63) u127 127),Z1499,Z1499⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5607 u63 63) u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩⟩⟩,⟨⟨⟨Z247,Z2171,Z5768,Z247⟩,⟨Z774,Z2659,Z774,Z774⟩,⟨(R u121 Z1270 121),(R u126 Z3202 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1655 u80 80),(R (R Z5351 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩⟩,⟨⟨(R u65 Z418 65),(R u100 (R u76 Z2288 76) 100),Z5850,(R u65 Z418 65)⟩,⟨(R u84 Z901 84),(R (R (R Z2850 u23 23) u39 39) u63 63),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1339,Z3868,Z1339,Z1339⟩,⟨Z1744,Z5437,Z1744,Z1744⟩⟩,⟨⟨(R u76 Z522 76),Z2454,(R (R Z6028 u4 4) u68 68),(R u76 Z522 76)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61) u185 185),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z4978 u63 63) u127 127),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),Z5497,(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116)⟩⟩,⟨⟨Z652,(R u121 Z2535 121),Z652,Z652⟩,⟨(R Z1128 u118 118),(R u57 Z3022 57),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u126 Z1536 126),Z5219,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5616 u63 63) u127 127),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩⟩⟩,⟨⟨⟨Z292,Z2187,(R (R Z5778 u63 63) u127 127),Z292⟩,⟨(R u65 Z845 65),(R Z2664 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z1277 121),(R u126 Z3301 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u65 Z1692 65),Z5379,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨Z459,(R (R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61) u173 173),(R (R Z5861 u63 63) u127 127),Z459⟩,⟨(R u84 Z905 84),Z2878,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1388,(R u3 Z4577 3),Z1388,Z1388⟩,⟨(R u100 Z1752 100),(R (R Z5463 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R u76 Z582 76),Z2472,(R (R Z7077 u80 80) u104 104),(R u76 Z582 76)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R u121 Z2957 121),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u76 Z1439 76),(R (R Z5020 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z1898,(R (R Z5507 u63 63) u127 127),Z1898,Z1898⟩⟩,⟨⟨Z683,(R u121 Z2548 121),Z683,Z683⟩,⟨(R u84 Z1221 84),(R u121 Z3048 121),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z1546 126),(R (R Z5267 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u71 Z2023 71),(R (R Z5652 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10928 ok10928)
