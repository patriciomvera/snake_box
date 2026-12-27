import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39895 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080734260) (lf 7231916401692590342182) (lf 155653)) (node (lf 8338730055520019054755) (lf 7896044218846057807900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 963883583311200390) (lf 123158188048480) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856716849) (lf 7305649318299359805448) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155211) (lf 105565196288007) (lf 999917870841004094) (lf 1155211)) (node (lf 3959791659) (lf 1008898682353614888) (lf 3959791659) (lf 3959791659)) (node (lf 14966972615) (lf 1130491476527284232) (lf 14966972615) (lf 14966972615)) (node (lf 136905574121688) (lf 1044916486805815308) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14161191059) (lf 12886278184) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783081) (lf 8264961099116549947444) (lf 106114751783081) (lf 106114751783081)) (node (lf 8191327264458147414166) (lf 138004279771158) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227943) (lf 720657309608706068) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397517) (lf 131955086458956) (lf 88521223397517) (lf 88521223397517)) (node (lf 171527438237736) (lf 8855355989767643299894) (lf 171527438237736) (lf 171527438237736)) (node (lf 1585320401457250336) (lf 138000521101360) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3514795) (lf 7305631313796454940698) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 14227767307) (lf 1044946175365038118) (lf 1204363)) (node (lf 774711505958748292) (lf 9150503880653881835548) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1477229060987322376) (lf 9150593979034708475980) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 811059) (lf 7231916385199915925512) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 963870384875814966) (lf 8781623064364780814404) (lf 7527046280383705464964)) (node (lf 33538124898317) (lf 7896026213243641315372) (lf 33538124898317) (lf 33538124898317)) (node (lf 712787) (lf 1103463281961631756) (lf 712787) (lf 712787)) (node (lf 210014103650366) (lf 8781343810401557757964) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 99516339626117) (lf 123156845821996) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 1008911881727639604) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709622509781) (lf 1130534358689366042) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522869) (lf 909808493958610964) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 136354475212896) (lf 2080595991) (lf 2080595991)) (node (lf 137451504287898) (lf 1080963973644058678) (lf 137451504287898) (lf 137451504287898)) (node (lf 15235301538) (lf 1130525565414785092) (lf 15235301538) (lf 15235301538)) (node (lf 3285391) (lf 1071984264998666266) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 16107233392) (lf 1044942877098541098) (lf 9463472261)) (node (lf 819747502366670982) (lf 6715389554328785485864) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388921869) (lf 1080980466318475348) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 8191237149027105013768) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 112159246549068) (lf 1071978764487606352) (lf 1433739)) (node (lf 792728653582860428) (lf 1008911881190768684) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 1130525561656688652) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 792710504392294412) (lf 3178765) (lf 3178765))) (node (node (lf 118209782210711) (lf 102266795671606) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 9150539922645040398388) (lf 1482805) (lf 1482805)) (node (lf 190221015138330) (lf 1130500274499485732) (lf 190221015138330) (lf 190221015138330)) (node (lf 3408201) (lf 7453232285785140805654) (lf 3408201) (lf 3408201))) (node (node (lf 1297054836638056464) (lf 6641602571436743295004) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1581216) (lf 918836585410691130) (lf 1581216) (lf 1581216)) (node (lf 136355549880488) (lf 1103512765488545886) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424633) (lf 8191327234213792120864) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 819747500218302504) (lf 909834881834975294) (lf 1237127)) (node (lf 92919941079177) (lf 819747497869492264) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 1117015860944093280) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974951) (lf 1044957168468213768) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 963864884968865836) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 1130525562193559572) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 8191327223218675843084) (lf 3293463) (lf 3293463))) (node (node (lf 711654513434574986) (lf 12483084346) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4228309031) (lf 7527109351664846848054) (lf 4228309031) (lf 4228309031)) (node (lf 6376054815) (lf 138004279902246) (lf 6376054815) (lf 6376054815)) (node (lf 3408215) (lf 8781532967083465801750) (lf 3408215) (lf 3408215))) (node (node (lf 1008911880453062800) (lf 810733701544968220) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5704884293) (lf 112163071754316) (lf 5704884293) (lf 5704884293)) (node (lf 7584210991) (lf 7231790284410349322248) (lf 7584210991) (lf 7584210991)) (node (lf 3441023) (lf 882795692287361060) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548875) (lf 12214951990) (lf 891803990382592038) (lf 548875)) (node (lf 55528894308389) (lf 9150422815860589019164) (lf 55528894308389) (lf 55528894308389)) (node (lf 963883583311200390) (lf 131954281152612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507192107241) (lf 1044925282630533128) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155085) (lf 954862082686615559) (lf 891820483728162884) (lf 1155085)) (node (lf 102816082649251) (lf 6862999537914772619308) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223439) (lf 1130500272620437512) (lf 6510223439) (lf 6510223439)) (node (lf 2056429) (lf 7305586270103599759372) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 123156577386536) (lf 12013756563) (lf 12013756563)) (node (lf 97318390276241) (lf 9150404814656219037748) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798001593970114710) (lf 1130494776270176282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195179) (lf 7969732111551181389844) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682645) (lf 14227898452) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 954863183406465078) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 138001997414462) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457381) (lf 6272640667264605274138) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 14362435670) (lf 8191327237512327004198) (lf 1597587)) (node (lf 1368103) (lf 9150539909450900865052) (lf 1368103) (lf 1368103)) (node (lf 5167996995) (lf 1117004865827815500) (lf 5167996995) (lf 5167996995)) (node (lf 2056437) (lf 882780298319216648) (lf 2056437) (lf 2056437))) (node (node (lf 253969) (lf 100064887095350) (lf 972886377069412422) (lf 253969)) (node (lf 11068316686594672508964) (lf 9150404810258172526636) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14430134467) (lf 1130491476795719692) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 7305631306099873546252) (lf 3252619) (lf 3252619))) (node (node (lf 810733704834072708) (lf 136350985551916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 1116998272784728116) (lf 3691421747) (lf 3691421747)) (node (lf 123159866687700) (lf 1130500274231050272) (lf 123159866687700) (lf 123159866687700)) (node (lf 3359035) (lf 5903651740395191353366) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 16107044966) (lf 6375596055) (lf 6375596055)) (node (lf 4094124077) (lf 9150666024534118629430) (lf 4094124077) (lf 4094124077)) (node (lf 13134604253569890156580) (lf 1130525565549002822) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457393) (lf 87966299439136) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000375941) (lf 774704907143184412) (lf 1044953872214982698) (lf 10000375941)) (node (lf 26940786663461) (lf 774711501729923112) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104460) (lf 9150666041026793046100) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 991349) (lf 7969885227341442498568) (lf 991349) (lf 991349))) (node (node (lf 1695879) (lf 1008922874092453972) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 1116998272247857196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 1103466581033435156) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 76971183161356) (lf 3293453) (lf 3293453))) (node (node (lf 963870386419851398) (lf 117659958689846) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 33538661834773) (lf 9150548929844295155764) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101304989) (lf 1130525563267301412) (lf 15101304989) (lf 15101304989)) (node (lf 3391821) (lf 8781397859094644441110) (lf 3391821) (lf 3391821))) (node (node (lf 106113677910173) (lf 7822194192156302082076) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 9150539925943575281722) (lf 5033746499) (lf 5033746499)) (node (lf 199018987405386) (lf 5682227753418909384712) (lf 199018987405386) (lf 199018987405386)) (node (lf 3187075) (lf 7305658340891777351716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 92368037265448) (lf 127556502716478) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 1008911880922333224) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 1117024657037197412) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 5903624713299868942348) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 12886179868) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 8855446056262632734764) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 1130493676490096662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293467) (lf 8191029990041315360788) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 14228652116) (lf 1286173) (lf 1286173)) (node (lf 34638307581975) (lf 954868686333313078) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926440472734) (lf 138000118300714) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359067) (lf 1044943975268007958) (lf 3359067) (lf 3359067))) (node (node (lf 2886000675) (lf 6863008536317934354460) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 963886881375436884) (lf 117111747289283) (lf 117111747289283)) (node (lf 909415) (lf 7231799291609604079624) (lf 909415) (lf 909415)) (node (lf 10470088732) (lf 891802891542118436) (lf 10470088732) (lf 10470088732))))) (node (node (node (node (lf 1106053) (lf 1572871) (lf 127554489401382) (lf 1106053)) (node (lf 95119098552483) (lf 1008911880117026844) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973352519) (lf 1117024661869101168) (lf 5973352519) (lf 5973352519)) (node (lf 132507124990184) (lf 747672310303211528) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 81000833945388945089052676) (lf 1116991672695062580) (lf 8781541999571487998020) (lf 81000833945388945089052676)) (node (lf 837764100167843978) (lf 7896017206044386557996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192781) (lf 1130514566271811592) (lf 62128917192781) (lf 62128917192781)) (node (lf 137455329968348) (lf 6125012663782550487052) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 46732801122323) (lf 136350717116456) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833297) (lf 8264979113515059462196) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 137999044558874) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522861) (lf 7453367392674450538516) (lf 3522861) (lf 3522861))) (node (node (lf 990879889489084556) (lf 123159664394326) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33539064422427) (lf 963870382661222454) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709958095008) (lf 118755108257854) (lf 123709958095008) (lf 123709958095008)) (node (lf 3408231) (lf 765696603209416730) (lf 3408231) (lf 3408231)))) (node (node (node (lf 872488965) (lf 15033524320) (lf 882798990016888874) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1008892085283848220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 963886875335639124) (lf 614467) (lf 614467)) (node (lf 2056439) (lf 972852292208803848) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 102263910350906) (lf 1044953874094030918) (lf 647215)) (node (lf 97318390292621) (lf 8264979109117012951084) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 792710508083281932) (lf 46734814781461) (lf 46734814781461)) (node (lf 3416479) (lf 7231862344203410636812) (lf 3416479) (lf 3416479))) (node (node (lf 7822230220957683957892) (lf 112162266251316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 918833286875807796) (lf 12550840499) (lf 12550840499)) (node (lf 136354476007636) (lf 1130514567882424352) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522875) (lf 8191048005539336503318) (lf 3522875) (lf 3522875))) (node (node (lf 14966595743) (lf 6641584557038233780252) (lf 14966595743) (lf 14966595743)) (node (lf 4094009373) (lf 1008911882130292794) (lf 4094009373) (lf 4094009373)) (node (lf 13208400242012121219110) (lf 1130525565817438282) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391859) (lf 7305793446681575456800) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 918820090991050763) (lf 7305793455477668479024) (lf 13221666949)) (node (lf 26940786663433) (lf 7527082322370501181480) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 9150593984532266614870) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 909801896888844296) (lf 2040053) (lf 2040053))) (node (node (lf 7600842271574581133446) (lf 1008923970718318603) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 1130493676355878932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 7305793435686459179020) (lf 3260687) (lf 3260687))) (node (node (lf 3959660571) (lf 131953610063926) (lf 3959660571) (lf 3959660571)) (node (lf 33538661720085) (lf 9150593965840568942644) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008927826794610844) (lf 1130500274633703462) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244369) (lf 972859988790198294) (lf 3244369) (lf 3244369))) (node (node (lf 123705863938193) (lf 8855211860285916020764) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 1080966172667314234) (lf 15235326147) (lf 15235326147)) (node (lf 16175177933) (lf 630578718783406088) (lf 16175177933) (lf 16175177933)) (node (lf 3416479) (lf 7231889378995314442276) (lf 3416479) (lf 3416479)))) (node (node (node (lf 756683911430455428) (lf 810742500255236140) (lf 999907975236206654) (lf 756683911430455428)) (node (lf 128104984289417) (lf 7822338313941447966760) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989323) (lf 138000118751274) (lf 6375989323) (lf 6375989323)) (node (lf 16577650871) (lf 6493920523659648335884) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879587985) (lf 10469802012) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 1116987273641754668) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 137998776123414) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211553) (lf 693635710636474388) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 1572966) (lf 15944730714125) (lf 15944730714125)) (node (lf 135252212596886) (lf 105565330915382) (lf 135252212596886) (lf 135252212596886)) (node (lf 122609909481630) (lf 138000118448170) (lf 122609909481630) (lf 122609909481630)) (node (lf 3490139) (lf 1071939182068891670) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 7896026204447548293148) (lf 11476967587) (lf 11476967587)) (node (lf 112163408068740) (lf 1080980471687282772) (lf 112163408068740) (lf 112163408068740)) (node (lf 7449927727) (lf 1044917586049024008) (lf 7449927727) (lf 7449927727)) (node (lf 11275395112) (lf 972867685371740196) (lf 11275395112) (lf 11275395112))))) (node (node (node (node (lf 1597573) (lf 13691314252) (lf 7969876236634862157862) (lf 1597573)) (node (lf 95119098552453) (lf 1116998271174115356) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436383241) (lf 8855392030659290234956) (lf 5436383241) (lf 5436383241)) (node (lf 132506990739632) (lf 765686707604766728) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 112711552835717) (lf 105565330522119) (lf 999906875724660804) (lf 112711552835717)) (node (lf 33538393350187) (lf 8855247897879028072492) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553901350691461298487312) (lf 127552476585992) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7449862207) (lf 7305604284502109274124) (lf 7449862207) (lf 7449862207))) (node (node (lf 10182981059645083369476) (lf 12886310956) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132504104607889) (lf 9150422829054728552500) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288981) (lf 137999044706330) (lf 6510288981) (lf 6510288981)) (node (lf 3309873) (lf 1044942875622146068) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 136353804124246) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455804051498) (lf 1008906378935009334) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6913040483) (lf 138004682096702) (lf 6913040483) (lf 6913040483)) (node (lf 3391851) (lf 999883785980477466) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409392645) (lf 1138788) (lf 999892582073352234) (lf 1409392645)) (node (lf 100616656707747) (lf 1080949679992897564) (lf 100616656707747) (lf 100616656707747)) (node (lf 112163810721930) (lf 1008922871609426004) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056419) (lf 7305793433487435923464) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 136352327729163) (lf 1071984267951456326) (lf 1302673)) (node (lf 97318390243469) (lf 9150422824656682041388) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974708232082422267924) (lf 1130512367516958732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211529) (lf 1044926382410612748) (lf 3211529) (lf 3211529))) (node (node (lf 10256777031044682629126) (lf 12080414772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 8265096207105371308084) (lf 12282388643) (lf 12282388643)) (node (lf 5570650139) (lf 1130534359092019232) (lf 5570650139) (lf 5570650139)) (node (lf 3547567) (lf 1044925283570057238) (lf 3547567) (lf 3547567))) (node (node (lf 999887088878043286) (lf 7527028272577902870556) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4228309039) (lf 1116998273187381306) (lf 4228309039) (lf 4228309039)) (node (lf 16644964585) (lf 16846225488) (lf 16644964585) (lf 16644964585)) (node (lf 3539315) (lf 891800692518862880) (lf 3539315) (lf 3539315)))) (node (node (node (lf 188423) (lf 963856091493089308) (lf 7969885249331675054128) (lf 188423)) (node (lf 2751766537) (lf 810740298614734888) (lf 2751766537) (lf 2751766537)) (node (lf 1062970472097464516) (lf 123152148234336) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 991351) (lf 127552476282888) (lf 991351) (lf 991351))) (node (node (lf 5435957261) (lf 131948912345099) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 954857685848326188) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 137998641905684) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 891789697402585100) (lf 3162391) (lf 3162391))) (node (node (lf 102815008792731) (lf 116560715481146) (lf 102815008792731) (lf 102815008792731)) (node (lf 134152566751380) (lf 1080962874132447284) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510338135) (lf 1130514568285077542) (lf 6510338135) (lf 6510338135)) (node (lf 3473749) (lf 7305793441184017317910) (lf 3473749) (lf 3473749))) (node (node (lf 1008894837821505680) (lf 864790094971043868) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161633475) (lf 9150666026733141884986) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 1044912088490803208) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 7969786163542802956324) (lf 3539325) (lf 3539325)))) (node (node (node (lf 106507) (lf 954857688331354156) (lf 118753162035262) (lf 106507)) (node (lf 1044931881915957384) (lf 8855355982071061905448) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449862223) (lf 1130480481410842632) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456473) (lf 7453151215494289850380) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1812127763) (lf 94569274638376) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 6863008549512073887796) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804250415255) (lf 82471224475670) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227941) (lf 6051252713483388846100) (lf 3227941) (lf 3227941))) (node (node (lf 10478020867438799962132) (lf 117661435084876) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 3691421737) (lf 7896125297933001785398) (lf 3691421737) (lf 3691421737)) (node (lf 53332689952801) (lf 1130534359763107882) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408225) (lf 6051252716781923729434) (lf 3408225) (lf 3408225))) (node (node (lf 12013854883) (lf 8855256896282189807644) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 117660629909590) (lf 1630279) (lf 1630279)) (node (lf 131957436039342) (lf 1044919785072312328) (lf 131957436039342) (lf 131957436039342)) (node (lf 11543830572) (lf 1071984265669754916) (lf 11543830572) (lf 11543830572)))))) (node (node (node (node (node (lf 286725) (lf 12214255623) (lf 792724799251415078) (lf 286725)) (node (lf 1351717) (lf 8264979100320919928860) (lf 1351717) (lf 1351717)) (node (lf 113263053914246) (lf 1080987068757049440) (lf 113263053914246) (lf 113263053914246)) (node (lf 202317723713616) (lf 738665111048454152) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1269899) (lf 105565196288011) (lf 127557845057598) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 8855446054063609479208) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 1130493675550572552) (lf 16040714439) (lf 16040714439)) (node (lf 2056379) (lf 8781316788803793485836) (lf 2056379) (lf 2056379))) (node (node (lf 10403111059) (lf 112161460944936) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 819754094939258932) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798002144061571222) (lf 1130534358420930582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260711) (lf 7969714097152671875092) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 136353133035596) (lf 86322065875085) (lf 86322065875085)) (node (lf 1405189058061565992) (lf 7896161326730020814902) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 12986944728738332016672) (lf 1130525564072607792) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375461) (lf 720660608143589402) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335435) (lf 14228217940) (lf 972868784883367974) (lf 1335435)) (node (lf 810740302977712260) (lf 8265096193911231774748) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1477229061658427400) (lf 112157031956556) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 679987) (lf 7305703361494888349704) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 100062269456395) (lf 8781650085962545086532) (lf 7527046286980976582794)) (node (lf 33538393350181) (lf 8264961094718503436332) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430150867) (lf 1130484879725854732) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 6051252709085342334988) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 11543543852) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855301943827497287824) (lf 105565196681268) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 136903762043093) (lf 1130493677161185312) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178809) (lf 999880487445594132) (lf 3178809) (lf 3178809))) (node (node (lf 4228112411) (lf 835684) (lf 4228112411) (lf 4228112411)) (node (lf 137451504222362) (lf 1116992771199893558) (lf 137451504222362) (lf 137451504222362)) (node (lf 55531981545509) (lf 1130534361507938372) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375473) (lf 7231862355198526914592) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000343173) (lf 16644104312) (lf 891806190077001770) (lf 10000343173)) (node (lf 819750800968704134) (lf 6862963506918730334248) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 42336231399437) (lf 1117009263874310228) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 1044942874816839688) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 112156897542155) (lf 130857453862992) (lf 1695883)) (node (lf 1062946280693907620) (lf 105564659810348) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330785989) (lf 127552745021452) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195149) (lf 7305703363693911605260) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 12886392886) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074931) (lf 8265105214304626065460) (lf 4094074931) (lf 4094074931)) (node (lf 1558297153620230170) (lf 137999715647524) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3424585) (lf 7969741119849947774998) (lf 3424585) (lf 3424585))) (node (node (lf 10625756950164884652048) (lf 6715389547731715719196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953452704) (lf 8265096210403906191418) (lf 12953452704) (lf 12953452704)) (node (lf 7449894987) (lf 1130534363252768862) (lf 7449894987) (lf 7449894987)) (node (lf 3449251) (lf 6494001601647080685604) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 819747500486737960) (lf 107757508788286) (lf 1368199)) (node (lf 128104447402149) (lf 819747498003709992) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472097415308) (lf 9150666047623862812768) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974935) (lf 1071984263790706696) (lf 974935) (lf 974935))) (node (node (lf 5436088337) (lf 98966515908636) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 9150548925446248644652) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 1130534358286712852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195163) (lf 1071984264059142156) (lf 3195163) (lf 3195163))) (node (node (lf 837756402579759242) (lf 131953878499386) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228309015) (lf 7896044233139708969014) (lf 4228309015) (lf 4228309015)) (node (lf 123710025162959) (lf 1130534359494672422) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424599) (lf 891795194960723990) (lf 3424599) (lf 3424599))) (node (node (lf 1335331) (lf 810733701679185948) (lf 1335331) (lf 1335331)) (node (lf 6778626117) (lf 112163071770700) (lf 6778626117) (lf 6778626117)) (node (lf 7584211047) (lf 7305577260705321746440) (lf 7584211047) (lf 7584211047)) (node (lf 3473791) (lf 7969876235535350530084) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286739) (lf 12483354682) (lf 909818389160509478) (lf 286739)) (node (lf 55528894341157) (lf 918839887569453084) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399685) (lf 136352327729252) (lf 5436399685) (lf 5436399685)) (node (lf 132507192107185) (lf 6494001586253917896712) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 24740152582149) (lf 98962757812231) (lf 7969885260326791331908) (lf 24740152582149)) (node (lf 6862972516324592599178) (lf 864790096044785708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 137997836599304) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056413) (lf 7453160222693544607756) (lf 2056413) (lf 2056413))) (node (node (lf 14161240211) (lf 11275108392) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 864793395116589108) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 765696606900404250) (lf 1777753) (lf 1777753)) (node (lf 3244331) (lf 7305658332095684329492) (lf 3244331) (lf 3244331))) (node (node (lf 121506572181645) (lf 14227914836) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638710399019) (lf 8855392018564662329398) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709890961569) (lf 138002265882686) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506533) (lf 747682204699901978) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 15033171975) (lf 1044953871946547238) (lf 1597603)) (node (lf 30239321546787) (lf 8265105201110486532124) (lf 30239321546787) (lf 30239321546787)) (node (lf 5167996995) (lf 9150666036628746534988) (lf 5167996995) (lf 5167996995)) (node (lf 2007267) (lf 891787497708175368) (lf 2007267) (lf 2007267))) (node (node (lf 385041) (lf 1080963975456096310) (lf 999907975236288582) (lf 385041)) (node (lf 11068316684945203691532) (lf 864793394579718188) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430134419) (lf 1130493675819008012) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 720652911562194956) (lf 3260675) (lf 3260675))) (node (node (lf 954848892909928580) (lf 100067638165556) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959857203) (lf 7822338320538517733428) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454570708) (lf 137999447212064) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391803) (lf 6051225692985136201750) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 16643981414) (lf 6375858207) (lf 6375858207)) (node (lf 4094124061) (lf 918839889582719034) (lf 4094124061) (lf 4094124061)) (node (lf 1603345245796859940) (lf 138004280164422) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3482023) (lf 972865486348337184) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 837755296490422283) (lf 1071984266072408106) (lf 11074117765)) (node (lf 2751782949) (lf 9150359772062875484200) (lf 2751782949) (lf 2751782949)) (node (lf 1495237412451287052) (lf 1008923970986836054) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958565) (lf 8191246156226359771144) (lf 958565) (lf 958565))) (node (node (lf 1433759) (lf 116557293060180) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 7822338316140471222316) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 1130488178797658132) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 999876089398935564) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074917) (lf 1008905279289163828) (lf 4094074917) (lf 4094074917)) (node (lf 14832804045) (lf 138004279885860) (lf 14832804045) (lf 14832804045)) (node (lf 3457357) (lf 7453250300183650320406) (lf 3457357) (lf 3457357))) (node (node (lf 123705863954589) (lf 8264916049926136627228) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 1008908577824047162) (lf 13356277955) (lf 13356277955)) (node (lf 199018987405354) (lf 5903588682303826657288) (lf 199018987405354) (lf 199018987405354)) (node (lf 3219847) (lf 747687703466000420) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454789) (lf 92368305700904) (lf 1071964470836232254) (lf 92918464454789)) (node (lf 97318121808009) (lf 105564391374888) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 137997837049864) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 6051198665889813790732) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 116558702215196) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 9150593961442522431532) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038389123694614) (lf 1130494776001740822) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3490077) (lf 6051225691885624573972) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236565) (lf 14362869846) (lf 18143888236565) (lf 18143888236565)) (node (lf 65425170161703) (lf 963875885588070454) (lf 65425170161703) (lf 65425170161703)) (node (lf 123160269340830) (lf 1130511270018580522) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391835) (lf 909809593470238742) (lf 3391835) (lf 3391835))) (node (node (lf 3422871587) (lf 864791194482688028) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289221) (lf 1008922877649223764) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927759) (lf 7305586267904576503816) (lf 7449927759) (lf 7449927759)) (node (lf 10469212171) (lf 7969885242734605287460) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 1138821) (lf 1572999) (lf 1071947978161766438) (lf 1138821)) (node (lf 99517145063587) (lf 105563586068508) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436399625) (lf 8265096220299510841420) (lf 5436399625) (lf 5436399625)) (node (lf 1085498367919587504) (lf 7969741112153366380552) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 81000834017446539126980612) (lf 1116991671687872523) (lf 7969903274725300846660) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 8264952087519248678956) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7584096337) (lf 137997836746760) (lf 7584096337) (lf 7584096337)) (node (lf 7986864223) (lf 6272586616372495335436) (lf 7986864223) (lf 7986864223))) (node (node (lf 46732801187861) (lf 98967589650476) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751733905) (lf 837768493448773684) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510288983) (lf 1130511268944838682) (lf 6510288983) (lf 6510288983)) (node (lf 3178801) (lf 882786896194338836) (lf 3178801) (lf 3178801))) (node (node (lf 990878240020267148) (lf 14362116182) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34638576115755) (lf 8855401025763917086774) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709958062240) (lf 138003205521470) (lf 123709958062240) (lf 123709958062240)) (node (lf 3424615) (lf 999883785980330010) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409359877) (lf 819207) (lf 909820588183765034) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 8855446047466539712540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455107) (lf 8855401042256591503444) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 999873890375680008) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 1080966174479351866) (lf 8781623065464292442182) (lf 81605370723245044590002182)) (node (lf 130304007577771) (lf 837764095402262572) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972254741) (lf 1130500272888872972) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 7969732107153134878732) (lf 3482023) (lf 3482023))) (node (node (lf 954862087519248516) (lf 116560312827956) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12148170915) (lf 8855355988668131672116) (lf 12148170915) (lf 12148170915)) (node (lf 6376022091) (lf 137999447359520) (lf 6376022091) (lf 6376022091)) (node (lf 3244351) (lf 6125057705276382412822) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 6715371533333206204444) (lf 10671579287) (lf 10671579287)) (node (lf 4228341815) (lf 105565599334458) (lf 4228341815) (lf 4228341815)) (node (lf 13208400238163494748198) (lf 138004280197194) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424627) (lf 882793493264105504) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221798021) (lf 918820095219302428) (lf 882802289357127728) (lf 13221798021)) (node (lf 2751782921) (lf 7822230227550390878248) (lf 2751782921) (lf 2751782921)) (node (lf 121509793849485) (lf 117654590095446) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007253) (lf 1044946173351772168) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 1008923973604081750) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 7896161321232462676012) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 1130494775867523092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 882782498147827724) (lf 3293455) (lf 3293455))) (node (node (lf 3959644179) (lf 136351656640566) (lf 3959644179) (lf 3959644179)) (node (lf 93091568025196665124454420) (lf 98962892423220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1826911) (lf 137999849865254) (lf 1826911) (lf 1826911)) (node (lf 3375445) (lf 999881586957074454) (lf 3375445) (lf 3375445))) (node (node (lf 123708011454621) (lf 9150359765465805717532) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624729795) (lf 1116994970223149114) (lf 13624729795) (lf 13624729795)) (node (lf 16175177901) (lf 7231754255613330292744) (lf 16175177901) (lf 16175177901)) (node (lf 3441021) (lf 7969759141945038684196) (lf 3441021) (lf 3441021)))) (node (node (node (lf 92368171745412) (lf 837764098019508268) (lf 127556636950590) (lf 92368171745412)) (node (lf 792726454291169416) (lf 7896125290236420390952) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731147) (lf 138000521404464) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 666609714825691148) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 10469818396) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 1080958476085936172) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 1130511268676403222) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244321) (lf 7305604288900155785236) (lf 3244321) (lf 3244321))) (node (node (lf 33537051025429) (lf 16107700336) (lf 33537051025429) (lf 33537051025429)) (node (lf 1107986125593821334) (lf 1080969475899916342) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 1130522265135022122) (lf 1843297) (lf 1843297)) (node (lf 3539291) (lf 8191327228716233981974) (lf 3539291) (lf 3539291))) (node (node (lf 12013838499) (lf 8264961085922410414108) (lf 12013838499) (lf 12013838499)) (node (lf 116561454579844) (lf 1117009268706312276) (lf 116561454579844) (lf 116561454579844)) (node (lf 16108085454) (lf 5903651732698609958920) (lf 16108085454) (lf 16108085454)) (node (lf 11274616843) (lf 999889283538616356) (lf 11274616843) (lf 11274616843))))) (node (node (node (node (lf 1204359) (lf 13690830859) (lf 1044942876830105638) (lf 1204359)) (node (lf 99517145063557) (lf 918820092602056732) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973254153) (lf 9150539935839179931724) (lf 5973254153) (lf 5973254153)) (node (lf 974947) (lf 765686708812726280) (lf 974947) (lf 974947))) (node (node (lf 112711552966797) (lf 105565330522123) (lf 127556502814788) (lf 112711552966797)) (node (lf 26941055131661) (lf 9150395803058917769260) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 138004279656456) (lf 1728595) (lf 1728595)) (node (lf 210014640652382) (lf 693631313797922828) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 99516339626131) (lf 112161729380396) (lf 99516339626131) (lf 99516339626131)) (node (lf 7084346957107568115856) (lf 918839889180065844) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 66526963769429) (lf 1130522264061280282) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391797) (lf 891794095449096212) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 15033204832) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455804051482) (lf 8855446061760190873654) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 827491) (lf 1130512371275055172) (lf 827491) (lf 827491)) (node (lf 3441003) (lf 127553684242458) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483134469) (lf 1106022) (lf 127554757836842) (lf 2483134469)) (node (lf 100617059377319) (lf 1116978477548732444) (lf 100617059377319) (lf 100617059377319)) (node (lf 113263322349706) (lf 8855446078252865290324) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056403) (lf 7453367386077380771848) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 954875280248963148) (lf 999917870841004112) (lf 1433745)) (node (lf 130304007577765) (lf 918839888643194924) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308434414017740820) (lf 1130514566540247052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 7231889365801174908940) (lf 3227913) (lf 3227913))) (node (node (lf 10256777044239291965446) (lf 12080431156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388627) (lf 954862083760619572) (lf 12282388627) (lf 12282388627)) (node (lf 190221820510282) (lf 1130494776941264932) (lf 190221820510282) (lf 190221820510282)) (node (lf 3211591) (lf 6272640665065582018582) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 8264898035527627112476) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 7822338323837052616762) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16108036264) (lf 138004682096720) (lf 16108036264) (lf 16108036264)) (node (lf 3252619) (lf 7969885240535582031904) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 1008892087766876188) (lf 127555160637488) (lf 319495)) (node (lf 3288670217) (lf 8855247895680004816936) (lf 3288670217) (lf 3288670217)) (node (lf 990904631520952460) (lf 1080987063388242016) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147495) (lf 8191327221019652587528) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 131950724382820) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 8855392013067104190508) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 1130512368053829652) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 7969885229540465754124) (lf 3211543) (lf 3211543))) (node (node (lf 102814874558611) (lf 117660227125306) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098977826827436180) (lf 1116991671688282164) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778327) (lf 91267317497894) (lf 778327) (lf 778327)) (node (lf 3490133) (lf 7453367393773962166294) (lf 3490133) (lf 3490133))) (node (node (lf 1008911880453079196) (lf 7527082315773431414812) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235375299) (lf 954875284074168396) (lf 15235375299) (lf 15235375299)) (node (lf 7584211047) (lf 5682263782215928414216) (lf 7584211047) (lf 7584211047)) (node (lf 3359103) (lf 90165322694692) (lf 3359103) (lf 3359103)))) (node (node (node (lf 221195) (lf 94564711235595) (lf 122052099571774) (lf 221195)) (node (lf 1044931881915941000) (lf 954855486690852904) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13893198023) (lf 1130484879457419272) (lf 13893198023) (lf 13893198023)) (node (lf 136905708437736) (lf 666609716033650700) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10134659219) (lf 98967321215016) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 7527091336166825705524) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976631495) (lf 137998776270870) (lf 122609976631495) (lf 122609976631495)) (node (lf 3309861) (lf 6272613642368306118676) (lf 3309861) (lf 3309861))) (node (node (lf 10478020865789331144716) (lf 123158993305676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8120623157) (lf 8265060179407863906358) (lf 8120623157) (lf 8120623157)) (node (lf 53332287299617) (lf 138000520953904) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440993) (lf 6125039693076896153626) (lf 3440993) (lf 3440993))) (node (node (lf 15235080355) (lf 864793393505976348) (lf 15235080355) (lf 15235080355)) (node (lf 6912925767) (lf 1080981571198910550) (lf 6912925767) (lf 6912925767)) (node (lf 131957436039342) (lf 6125057697579801018376) (lf 131957436039342) (lf 131957436039342)) (node (lf 11543085067) (lf 765703200279183398) (lf 11543085067) (lf 11543085067)))))) (node (node (node (node (node (lf 155659) (lf 12214919222) (lf 1044931881713664038) (lf 155659)) (node (lf 29140078370853) (lf 837755299309240348) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661100425350) (lf 1117015865776078944) (lf 117661100425350) (lf 117661100425350)) (node (lf 202317723713584) (lf 7969732104954111623176) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1400971) (lf 918833285130780679) (lf 1071975465952673854) (lf 1400971)) (node (lf 102816082665643) (lf 92365822656552) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 1130494775062216712) (lf 16040845519) (lf 16040845519)) (node (lf 958525) (lf 5682272791614206427148) (lf 958525) (lf 958525))) (node (node (lf 12013723795) (lf 116559507521576) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 819754095073476660) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076770979996205891734) (lf 1130491477735243802) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3309863) (lf 8191075026037589147668) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230805) (lf 117661971955796) (lf 121506572230805) (lf 121506572230805)) (node (lf 171531867439144) (lf 8265096208204882935862) (lf 171531867439144) (lf 171531867439144)) (node (lf 1585320401054597152) (lf 1130534360165761072) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391845) (lf 7969714100451206758426) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 14362402902) (lf 999890383050244134) (lf 1597579)) (node (lf 810742502000967812) (lf 954848889621086236) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477229061658411016) (lf 1080976068271964236) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 13651122103079349665842) (lf 792708306576998408) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046286980775231620) (lf 100064887078966) (lf 1071984267817238596) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 819749696892747820) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1130485979237498892) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 6272613637970259607564) (lf 3195139) (lf 3195139))) (node (node (lf 117110136348821) (lf 11543560236) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827363070096) (lf 105565196697652) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 136904298930391) (lf 1130494776672829472) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227961) (lf 8191327227616722354196) (lf 3227961) (lf 3227961))) (node (node (lf 6375596059) (lf 16107044964) (lf 6375596059) (lf 6375596059)) (node (lf 1126002723126591642) (lf 1080963973644075062) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1603345245797105732) (lf 1130514570432561222) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408241) (lf 1044926383752790048) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074084997) (lf 16643981323) (lf 1044943976610185258) (lf 11074084997)) (node (lf 819750800901554310) (lf 7822194198753371848744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 1080980466318491732) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 8781532959386884407304) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 1080976070084001868) (lf 1071984269159415896) (lf 1302663)) (node (lf 1062946280693907596) (lf 105564659826732) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510599237829) (lf 1130534357749841932) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 7969786150348663422988) (lf 3244301) (lf 3244301))) (node (node (lf 963857191810515078) (lf 112162400469046) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557187621) (lf 963869283015376948) (lf 3557187621) (lf 3557187621)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045)) (node (lf 3457353) (lf 8191102048734865047574) (lf 3457353) (lf 3457353))) (node (node (lf 10625756950164884652048) (lf 6862963500321660567580) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953452704) (lf 954865382295502906) (lf 12953452704) (lf 12953452704)) (node (lf 7449698347) (lf 138004683096174) (lf 7449698347) (lf 7449698347)) (node (lf 3473785) (lf 747687702258040868) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1630343) (lf 105564390883339) (lf 972885277557686334) (lf 1630343)) (node (lf 97318121824393) (lf 864793394311282728) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 131948912361572) (lf 1695823) (lf 1695823)) (node (lf 974903) (lf 5534689831825006821388) (lf 974903) (lf 974903))) (node (node (lf 5436219409) (lf 100066027552796) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 1008900881242652716) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 1130488178931875862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244315) (lf 5682272796012252938260) (lf 3244315) (lf 3244315))) (node (node (lf 837755303000948874) (lf 136351925076026) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 3691307031) (lf 837769593094619190) (lf 3691307031) (lf 3691307031)) (node (lf 123710025162911) (lf 1130500274902138922) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473751) (lf 7969885235038023893014) (lf 3473751) (lf 3473751))) (node (node (lf 2617548835) (lf 8855247889082935050268) (lf 2617548835) (lf 2617548835)) (node (lf 6778691653) (lf 1080976073640771660) (lf 6778691653) (lf 6778691653)) (node (lf 62129856897071) (lf 666607517010395144) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506559) (lf 8191237164420267802660) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548899) (lf 12482723851) (lf 972868784883220518) (lf 548899)) (node (lf 88253503491431971867082756) (lf 954868684588482588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973270597) (lf 131954281152614) (lf 5973270597) (lf 5973270597)) (node (lf 132507192074417) (lf 7231871349203642138632) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 42334217805837) (lf 98962757812235) (lf 8191246189211708604484) (lf 42334217805837)) (node (lf 783720904639398026) (lf 7527082324569524437036) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510223437) (lf 1130511267736879112) (lf 6510223437) (lf 6510223437)) (node (lf 2007261) (lf 675616915288408076) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 11275124776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 7527109350565335220276) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 1130496975293464602) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260715) (lf 1044926382947483668) (lf 3260715) (lf 3260715))) (node (node (lf 720662262378037388) (lf 131955623329876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638710399003) (lf 9150539923744552026166) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709958095064) (lf 7852392510) (lf 123709958095064) (lf 123709958095064)) (node (lf 3539301) (lf 8191102050933888303130) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 15033491552) (lf 1071984265803972646) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 9150548916650155622428) (lf 30239724216359) (lf 30239724216359)) (node (lf 630859) (lf 8265105231896812109908) (lf 630859) (lf 630859)) (node (lf 2007251) (lf 909801896486092808) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 105565598990347) (lf 127556637032518) (lf 385035)) (node (lf 11068316686594672459788) (lf 7527109346167288709164) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 963886882651390098) (lf 1130494775330652172) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3293443) (lf 7969714092754625363980) (lf 3293443) (lf 3293443))) (node (node (lf 954862087519248530) (lf 102266661453876) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3959873587) (lf 8265060178308352278580) (lf 3959873587) (lf 3959873587)) (node (lf 136354006221012) (lf 1130511269347491872) (lf 136354006221012) (lf 136354006221012)) (node (lf 3473723) (lf 6125012669280108625942) (lf 3473723) (lf 3473723))) (node (node (lf 10805829787) (lf 136355548954736) (lf 10805829787) (lf 10805829787)) (node (lf 4094074925) (lf 954868686601748538) (lf 4094074925) (lf 4094074925)) (node (lf 61029808136231) (lf 1130534361642156102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506545) (lf 999887084515213344) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221601413) (lf 105563585478663) (lf 882802288551772208) (lf 13221601413)) (node (lf 22542605918217) (lf 6715425583125804515368) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920055308) (lf 1008923971121053782) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 958549) (lf 1044943974328483848) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 116554944118795) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 918828888695078956) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 1130491477332590612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 127552744570892) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 12214632502) (lf 1269787) (lf 1269787)) (node (lf 4094074901) (lf 1008905279423381556) (lf 4094074901) (lf 4094074901)) (node (lf 14832803997) (lf 1130534359360454692) (lf 14832803997) (lf 14832803997)) (node (lf 3490125) (lf 891795194289569814) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454623) (lf 774704904525938716) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624713411) (lf 8855446063959214129210) (lf 13624713411) (lf 13624713411)) (node (lf 199018987208746) (lf 6051162634893771505672) (lf 199018987208746) (lf 199018987208746)) (node (lf 3375485) (lf 8191102056431446442020) (lf 3375485) (lf 3375485)))) (node (node (node (lf 756683911430455428) (lf 1080956278874701864) (lf 108857020432446) (lf 756683911430455428)) (node (lf 128104984289445) (lf 1080969474960392232) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449747535) (lf 137999045009434) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 6124985642184786214924) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715081) (lf 117658213859356) (lf 10805715081) (lf 10805715081)) (node (lf 1071953480082866342) (lf 94564845912108) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311441748167) (lf 1130496975025029142) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522845) (lf 6125012668180596998164) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236557) (lf 15033958496) (lf 18143888236557) (lf 18143888236557)) (node (lf 100617260679318) (lf 1008911881861857334) (lf 100617260679318) (lf 100617260679318)) (node (lf 123160269275294) (lf 1130512369530224682) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440987) (lf 999881586957221910) (lf 3440987) (lf 3440987))) (node (node (lf 6644097059) (lf 7527091322972686172188) (lf 6644097059) (lf 6644097059)) (node (lf 116561924366530) (lf 116561118265428) (lf 116561924366530) (lf 116561924366530)) (node (lf 909391) (lf 675614716265152520) (lf 909391) (lf 909391)) (node (lf 10470121500) (lf 8191246171619522560036) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 1204357) (lf 1572875) (lf 7305793449980110340134) (lf 1204357)) (node (lf 99517413499043) (lf 105563586084892) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973270537) (lf 954875277900152908) (lf 5973270537) (lf 5973270537)) (node (lf 132507124990128) (lf 8191102041038283653128) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112710479126669) (lf 837769590141796359) (lf 1044946177378304068) (lf 112710479126669)) (node (lf 1417261) (lf 810742497637990444) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 1130522262853320712) (lf 6510223377) (lf 6510223377)) (node (lf 7986864191) (lf 693631312589963276) (lf 7986864191) (lf 7986864191))) (node (node (lf 46732801122309) (lf 100067101294636) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607913) (lf 837768493582991412) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769431) (lf 1130512368456482842) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211569) (lf 7969876226739257507860) (lf 3211569) (lf 3211569))) (node (node (lf 990879889489035404) (lf 14362132566) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 34638576115739) (lf 9150548930943806783542) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709823844512) (lf 138003608223806) (lf 123709823844512) (lf 123709823844512)) (node (lf 3457383) (lf 127553684095002) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483101701) (lf 1106020) (lf 93463857578026) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 9150593952646429409308) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927853687049044106) (lf 9150548947436481200212) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 127552476135432) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 12885721095) (lf 1044957172628963398) (lf 1187979)) (node (lf 95119232770189) (lf 837764095536480300) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623812) (lf 76973666189324) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 1044925282898968588) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 9150503893848021368884) (lf 12148170899) (lf 12148170899)) (node (lf 6376022043) (lf 1130525562998865952) (lf 6376022043) (lf 6376022043)) (node (lf 3277119) (lf 738672806421889046) (lf 3277119) (lf 3277119))) (node (node (lf 14966579355) (lf 6862945485923151052828) (lf 14966579355) (lf 14966579355)) (node (lf 4228341807) (lf 105565599350842) (lf 4228341807) (lf 4228341807)) (node (lf 13208400242012120989734) (lf 1130534361910591562) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473779) (lf 7969876233336327274528) (lf 3473779) (lf 3473779)))) (node (node (node (lf 7231862348606289805445) (lf 954848888546885643) (lf 7969876242132420296752) (lf 7231862348606289805445)) (node (lf 3288670245) (lf 7896017203845363302440) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871693) (lf 1080981565830103126) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007221) (lf 972852292208951304) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 117654589980683) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 1130496974890811412) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195157) (lf 7969876222341210996748) (lf 3195157) (lf 3195157))) (node (node (lf 85231410240267290920763402) (lf 12886425658) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99517816152213) (lf 1080962874132430900) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338135) (lf 1130511269750145062) (lf 6510338135) (lf 6510338135)) (node (lf 3391829) (lf 127553415659542) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454609) (lf 6715425576528734748700) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161600707) (lf 1080966172667330618) (lf 14161600707) (lf 14161600707)) (node (lf 15906480301) (lf 7453115184498247565320) (lf 15906480301) (lf 15906480301)) (node (lf 3473789) (lf 792723698531827748) (lf 3473789) (lf 3473789)))) (node (node (node (lf 92368641532038) (lf 105564659351559) (lf 1071965570347876414) (lf 92368641532038)) (node (lf 1044931881915957412) (lf 8265060171711282511912) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6375989319) (lf 138002266234954) (lf 6375989319) (lf 6375989319)) (node (lf 8121147481) (lf 7231790286609372577804) (lf 8121147481) (lf 8121147481))) (node (node (lf 1543675923) (lf 131951865233436) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126824) (lf 1116987273641771052) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135804250415303) (lf 1130512368188047382) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277089) (lf 693635711844433940) (lf 3277089) (lf 3277089))) (node (node (lf 33537051025421) (lf 16644571256) (lf 33537051025421) (lf 33537051025421)) (node (lf 135252212498582) (lf 1116998272918945846) (lf 135252212498582) (lf 135252212498582)) (node (lf 53332690018385) (lf 1130525563669954602) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 1044953870872805398) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 819740900799725596) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 1008923977160851542) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16108085422) (lf 693629113566707720) (lf 16108085422) (lf 16108085422)) (node (lf 11275427880) (lf 1044953871812329508) (lf 11275427880) (lf 11275427880))))) (node (node (node (node (lf 1335431) (lf 13691347020) (lf 891803991053746214) (lf 1335431)) (node (lf 99517413499013) (lf 918820092736274460) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352457) (lf 963882477154910284) (lf 5973352457) (lf 5973352457)) (node (lf 974931) (lf 1044928581165465608) (lf 974931) (lf 974931))) (node (node (lf 6346382602072256233604) (lf 105565331218486) (lf 8191327254005001420868) (lf 6346382602072256233604)) (node (lf 33538124898341) (lf 864791195556429868) (lf 33538124898341) (lf 33538124898341)) (node (lf 5839167571) (lf 1130534357481406472) (lf 5839167571) (lf 5839167571)) (node (lf 210014640652350) (lf 7969687071156861091852) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117108525670547) (lf 116559775957036) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320616) (lf 954868686199095348) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120901717) (lf 1130525562596212762) (lf 8120901717) (lf 8120901717)) (node (lf 3424565) (lf 7969885233938512265236) (lf 3424565) (lf 3424565))) (node (node (lf 4228128799) (lf 15033221216) (lf 4228128799) (lf 4228128799)) (node (lf 11584825526706189451290) (lf 9150593966940080570422) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 843875) (lf 138001863278660) (lf 843875) (lf 843875)) (node (lf 3457387) (lf 8191327230915257237530) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 835595) (lf 1071950177185021994) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 9150666010240467468316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 9150593983432754987092) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 882780299124572168) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 954875280517398604) (lf 127557845057616) (lf 1695889)) (node (lf 130304007577741) (lf 954868685662224428) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486509076) (lf 137998105182220) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260681) (lf 765688907835981836) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 131953475846196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 954862083894837300) (lf 12550824099) (lf 12550824099)) (node (lf 190221820510234) (lf 1130496975964553252) (lf 190221820510234) (lf 190221820510234)) (node (lf 3227975) (lf 7231871356900223533078) (lf 3227975) (lf 3227975))) (node (node (lf 53328528793629) (lf 756690506016423964) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953452704) (lf 8265060181606887161914) (lf 12953452704) (lf 12953452704)) (node (lf 16644907176) (lf 138004280311896) (lf 16644907176) (lf 16644907176)) (node (lf 3375481) (lf 999887084515360800) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 1080949681804935196) (lf 1044953872617635888) (lf 581639)) (node (lf 10920688686960707141640) (lf 864791195287994408) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1062962225558880396) (lf 1117015860944076896) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147479) (lf 1044953869933281288) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 131950724382822) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 9150539918246993887276) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 1130514567077117972) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 999876089399083020) (lf 3227927) (lf 3227927))) (node (node (lf 102815008776339) (lf 123157785346106) (lf 102815008776339) (lf 102815008776339)) (node (lf 134152566636692) (lf 9150666023434607001652) (lf 134152566636692) (lf 134152566636692)) (node (lf 778319) (lf 137999850012710) (lf 778319) (lf 778319)) (node (lf 3539285) (lf 882787995705966614) (lf 3539285) (lf 3539285))) (node (node (lf 8265006124671624773776) (lf 7822230220953321111580) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8338874188302428700867) (lf 963882483328925772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 925807) (lf 5903624711100845686792) (lf 925807) (lf 925807)) (node (lf 3383707) (lf 1071946878650138660) (lf 3383707) (lf 3383707)))) (node (node (node (lf 352267) (lf 1080958477897957420) (lf 15569911870) (lf 352267)) (node (lf 1400875) (lf 963862686079828008) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1130485978969063432) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437720) (lf 7969660049559096819724) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10403094675) (lf 100066832859176) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 7822239241346715402292) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976533143) (lf 1130522263792844822) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162407) (lf 720657308400746516) (lf 3162407) (lf 3162407))) (node (node (lf 10478020867438799912972) (lf 13691027532) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8120623145) (lf 918834386253217846) (lf 8120623145) (lf 8120623145)) (node (lf 1585320401457315920) (lf 1130512369932877872) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473761) (lf 6272613645666841002010) (lf 3473761) (lf 3473761))) (node (node (lf 12013887651) (lf 7527109337371195686940) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1117010368217940054) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040706222) (lf 6493992579054663139336) (lf 16040706222) (lf 16040706222)) (node (lf 11543863340) (lf 7453250308979743342630) (lf 11543863340) (lf 11543863340)))))) (node (node (node (node (node (lf 286731) (lf 12214255627) (lf 882796790993633318) (lf 286731)) (node (lf 55528357437477) (lf 8855274910680699322396) (lf 55528357437477) (lf 55528357437477)) (node (lf 117661570228358) (lf 12885737572) (lf 117661570228358) (lf 117661570228358)) (node (lf 202317723467824) (lf 8191093033839028895752) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1663115) (lf 918833285130780683) (lf 130857453862974) (lf 1663115)) (node (lf 102815948431523) (lf 6715425585324827770924) (lf 102815948431523) (lf 102815948431523)) (node (lf 1071978770998051014) (lf 1130496974085505032) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 25502318652) (lf 7231799293808627335180) (lf 25502318652) (lf 25502318652))) (node (node (lf 14161207443) (lf 117659019165736) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766697) (lf 8855256909476329340980) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061472918) (lf 1130493676758532122) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522857) (lf 7231862348601457147924) (lf 3522857) (lf 3522857))) (node (node (lf 88521223348365) (lf 123159530176596) (lf 88521223348365) (lf 88521223348365)) (node (lf 171531867422760) (lf 954863183272247350) (lf 171531867422760) (lf 171531867422760)) (node (lf 123710025212065) (lf 138001863180350) (lf 123710025212065) (lf 123710025212065)) (node (lf 3424613) (lf 7231862351899992031258) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 14362001419) (lf 127554489548838) (lf 1335443)) (node (lf 810742502202318980) (lf 8855392004271011168284) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663051) (lf 1117004865827799116) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 1044931879700398088) (lf 2023669) (lf 2023669))) (node (node (lf 139271) (lf 100064618659894) (lf 1044946177512521798) (lf 139271)) (node (lf 33538124849165) (lf 819749697026965548) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 1130488178260787212) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 720652910354235404) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 131952938975276) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 1080969475765698612) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 1130496975696117792) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277113) (lf 8781650059574266019860) (lf 3277113) (lf 3277113))) (node (node (lf 4228112407) (lf 16643981412) (lf 4228112407) (lf 4228112407)) (node (lf 4094124085) (lf 1116992771199909942) (lf 4094124085) (lf 4094124085)) (node (lf 1603345245797105700) (lf 138001997496390) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3441009) (lf 882793492458749984) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221568645) (lf 16644137080) (lf 127554757984298) (lf 13221568645)) (node (lf 1384489) (lf 8264916056523206393896) (lf 1384489) (lf 1384489)) (node (lf 1495239061920104516) (lf 1117009263874326612) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007157) (lf 891787498379329544) (lf 2007157) (lf 2007157))) (node (node (lf 1433735) (lf 1117004867103031372) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 1080969475228827692) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237781) (lf 1130485979774369812) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260685) (lf 882782497342472204) (lf 3260685) (lf 3260685))) (node (node (lf 963870385950048390) (lf 116560447045686) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557187605) (lf 8855401024664405458996) (lf 3557187605) (lf 3557187605)) (node (lf 15101305037) (lf 1130514568150859812) (lf 15101305037) (lf 15101305037)) (node (lf 3490121) (lf 1044926383081701398) (lf 3490121) (lf 3490121))) (node (node (lf 1297089471455674384) (lf 864785696924467228) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1597507) (lf 8855392020763685584954) (lf 1597507) (lf 1597507)) (node (lf 6644391979) (lf 5460866824533992112136) (lf 6644391979) (lf 6644391979)) (node (lf 3506553) (lf 7231871364596804927524) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122313) (lf 963862688294420520) (lf 999906875724562494) (lf 1122313)) (node (lf 128104984289447) (lf 837761896513224744) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465227) (lf 136347495743588) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 5682263784414951669772) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 102265050841116) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 1008900881376870444) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 1130491477466808342) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277083) (lf 7305586274501646270484) (lf 3277083) (lf 3277083))) (node (node (lf 837756402512576650) (lf 13691781196) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638307680295) (lf 918839889314283574) (lf 34638307680295) (lf 34638307680295)) (node (lf 123160269340878) (lf 93466340605994) (lf 123160269340878) (lf 123160269340878)) (node (lf 3490135) (lf 8191246163922941165590) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 9150395794262824747036) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1117004870659801164) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211023) (lf 8191020976244990836744) (lf 7584211023) (lf 7584211023)) (node (lf 102263909990407) (lf 8781532974780047196196) (lf 102263909990407) (lf 102263909990407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483387450) (lf 999890383050096678) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 963875883843239964) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4765294601) (lf 136352327729254) (lf 4765294601) (lf 4765294601)) (node (lf 132507057856689) (lf 7305658325498614562824) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 80999653353768227677749252) (lf 1080962874132037643) (lf 1044943978355015748) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 7822230229749414133804) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7583965261) (lf 1130512367248523272) (lf 7583965261) (lf 7583965261)) (node (lf 1941725) (lf 6051225687487578062860) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 7822257255745224917044) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973401685) (lf 1130500273828397082) (lf 5973401685) (lf 5973401685)) (node (lf 3457325) (lf 7305793440084505690132) (lf 3457325) (lf 3457325))) (node (node (lf 990879889489084564) (lf 136353669906516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33539064487963) (lf 963870382527004726) (lf 33539064487963) (lf 33539064487963)) (node (lf 1013431976714764448) (lf 16844980286) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359079) (lf 1044926383350136858) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1089541) (lf 15033171979) (lf 7969786166841337839658) (lf 1089541)) (node (lf 56628540153895) (lf 1008892085149630492) (lf 56628540153895) (lf 56628540153895)) (node (lf 647243) (lf 963886875201421396) (lf 647243) (lf 647243)) (node (lf 2007219) (lf 74772159905800) (lf 2007219) (lf 2007219))) (node (node (lf 385055) (lf 918836583665713159) (lf 8191327255104513048646) (lf 385055)) (node (lf 97318390292645) (lf 7822257251347178405932) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1130496974353940492) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 738667308863750156) (lf 3318163) (lf 3318163))) (node (node (lf 954862087049461892) (lf 12886376500) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282405043) (lf 918833286741590068) (lf 12282405043) (lf 12282405043)) (node (lf 136354476007638) (lf 1130512368859136032) (lf 136354476007638) (lf 136354476007638)) (node (lf 3506491) (lf 693636810148102166) (lf 3506491) (lf 3506491))) (node (node (lf 10805829783) (lf 6346436651858344083484) (lf 10805829783) (lf 10805829783)) (node (lf 4094074909) (lf 963875885856505914) (lf 4094074909) (lf 4094074909)) (node (lf 13208400242012121219142) (lf 138002265931850) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359091) (lf 127554086748192) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 918820090991050759) (lf 127555160490032) (lf 11074183301)) (node (lf 3288670247) (lf 6862999535715749363752) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849541) (lf 8855446079352376918102) (lf 121509793849541) (lf 121509793849541)) (node (lf 958517) (lf 8781541966586139164680) (lf 958517) (lf 958517))) (node (node (lf 1695919) (lf 1117009265149542484) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 918828888829296684) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 1103472078591655956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 1071933684510605324) (lf 3244303) (lf 3244303))) (node (node (lf 1946378259) (lf 12214648886) (lf 1946378259) (lf 1946378259)) (node (lf 3557072917) (lf 8855446060660679245876) (lf 3557072917) (lf 3557072917)) (node (lf 14832738461) (lf 1130496976098770982) (lf 14832738461) (lf 14832738461)) (node (lf 3178833) (lf 909809593067487254) (lf 3178833) (lf 3178833))) (node (node (lf 106113677893777) (lf 774704904660156444) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161584323) (lf 102261427306554) (lf 14161584323) (lf 14161584323)) (node (lf 199018181902378) (lf 6124949611188743929864) (lf 199018181902378) (lf 199018181902378)) (node (lf 3391869) (lf 1044926384021225508) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79174032212100) (lf 810742494416699403) (lf 972886377069330494) (lf 79174032212100)) (node (lf 128104447385737) (lf 1116998271979421736) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302214727) (lf 137999447662624) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 123155772080156) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 1080958476085919788) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 1130500273559961622) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178785) (lf 6272586620770541846548) (lf 3178785) (lf 3178785))) (node (node (lf 33537319477275) (lf 1572964) (lf 33537319477275) (lf 33537319477275)) (node (lf 135252212596902) (lf 105565330898998) (lf 135252212596902) (lf 135252212596902)) (node (lf 1008928926440472734) (lf 1130514568553513002) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473755) (lf 127553415806998) (lf 3473755) (lf 3473755))) (node (node (lf 11208532131) (lf 7822239228152575868956) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 116561118281812) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449927759) (lf 8191029983444245594120) (lf 7449927759) (lf 7449927759)) (node (lf 11274616839) (lf 8191264186018032074788) (lf 11274616839) (lf 11274616839))))) (node (node (node (node (lf 1335429) (lf 1573003) (lf 882796791798988838) (lf 1335429)) (node (lf 99517413531813) (lf 1080969474155085852) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352517) (lf 954875278034370636) (lf 5973352517) (lf 5973352517)) (node (lf 132507124957360) (lf 1044926382142177288) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 112711552868493) (lf 837769595577647158) (lf 972885277557784644) (lf 112711552868493)) (node (lf 26941055131685) (lf 810742497772208172) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965201) (lf 1130525561388253192) (lf 7583965201) (lf 7583965201)) (node (lf 7986733119) (lf 7231817308207136849932) (lf 7986733119) (lf 7986733119))) (node (node (lf 10182836931262867980292) (lf 102266124582956) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030800529) (lf 8855274923874838855732) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901719) (lf 1130514567479771162) (lf 8120901719) (lf 8120901719)) (node (lf 3244337) (lf 8191237155624174780436) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 131955757547606) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1008906378800791606) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 16846225470) (lf 1859683) (lf 1859683)) (node (lf 3359083) (lf 1044942876024799258) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630585349) (lf 819211) (lf 972870983906476074) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 85768752889884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263389532298) (lf 1008922871475208276) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023603) (lf 1071931485487349768) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 136352327729159) (lf 8781650087062056714310) (lf 1187975)) (node (lf 130303739125925) (lf 8855274919476792344620) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308436063486623764) (lf 137998105034764) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 7231871351402665394188) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856606773254) (lf 123157382692916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 7896161325630509187124) (lf 12550856883) (lf 12550856883)) (node (lf 6375956507) (lf 138004279853088) (lf 6375956507) (lf 6375956507)) (node (lf 3309887) (lf 7231862349700968775702) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 864783497901178908) (lf 14966579351) (lf 14966579351)) (node (lf 4228341791) (lf 1080969476168351802) (lf 4228341791) (lf 4228341791)) (node (lf 136905372803241) (lf 138003608223824) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506547) (lf 8191237162221244547104) (lf 3506547) (lf 3506547)))) (node (node (node (lf 73735) (lf 954848892238331932) (lf 891809488611885104) (lf 73735)) (node (lf 26940786647049) (lf 8264952085320225423400) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 1117010363385954390) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 999873890375827464) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1117015862219309152) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 954857685714108460) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1130500273425743892) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 1044942875085275148) (lf 3227925) (lf 3227925))) (node (node (lf 87421711769747) (lf 112162668904506) (lf 87421711769747) (lf 87421711769747)) (node (lf 134152566751396) (lf 1116991671688265780) (lf 134152566751396) (lf 134152566751396)) (node (lf 794719) (lf 1130512369261789222) (lf 794719) (lf 794719)) (node (lf 3424597) (lf 1071939182068744214) (lf 3424597) (lf 3424597))) (node (node (lf 864779649745649808) (lf 6862999529118679597084) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235342531) (lf 1116994970223165498) (lf 15235342531) (lf 15235342531)) (node (lf 131957301805228) (lf 630578719991365640) (lf 131957301805228) (lf 131957301805228)) (node (lf 3506557) (lf 7231916400593078714404) (lf 3506557) (lf 3506557)))) (node (node (node (lf 92368641532036) (lf 918828891312324652) (lf 127556905418814) (lf 92368641532036)) (node (lf 1044928033423917192) (lf 918826689671823400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731143) (lf 138003608412254) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 7305577262904345001996) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812111379) (lf 136349911810076) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 9150666019036560490540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 1130514567211335702) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293473) (lf 7969687075554907602964) (lf 3293473) (lf 3293473))) (node (node (lf 18143888187405) (lf 116561923440716) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107986125593821334) (lf 7822338321638029361206) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690018337) (lf 138004279935018) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375457) (lf 8781623039076013375510) (lf 3375457) (lf 3375457))) (node (node (lf 11476983971) (lf 819740900933943324) (lf 11476983971) (lf 11476983971)) (node (lf 116561924366468) (lf 117660629893206) (lf 116561924366468) (lf 116561924366468)) (node (lf 131957436039342) (lf 693629114774667272) (lf 131957436039342) (lf 131957436039342)) (node (lf 11543085063) (lf 8781650068370359042084) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 1597575) (lf 14228185172) (lf 8191246172719034187814) (lf 1597575)) (node (lf 810742502202319010) (lf 8855355975473992138780) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1477229061658427460) (lf 1008918473428697164) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 811091) (lf 8781415865796572561416) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 918834388870463542) (lf 1044953873959813188) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 7822239236948668891180) (lf 24741897609229) (lf 24741897609229)) (node (lf 696403) (lf 666609718516678668) (lf 696403) (lf 696403)) (node (lf 210014640521278) (lf 8191048000041778364428) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117110136283283) (lf 117659287601196) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 963875885453852724) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120967257) (lf 138004279803930) (lf 8120967257) (lf 8120967257)) (node (lf 3473717) (lf 8191246162823429537812) (lf 3473717) (lf 3473717))) (node (node (lf 6375612447) (lf 131956428636256) (lf 6375612447) (lf 6375612447)) (node (lf 137451504287914) (lf 100062404050998) (lf 137451504287914) (lf 137451504287914)) (node (lf 811043) (lf 1130522266879852612) (lf 811043) (lf 811043)) (node (lf 3506539) (lf 1044953871141240858) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630683653) (lf 1138790) (lf 882798990822244394) (lf 4630683653)) (node (lf 783718705347707014) (lf 6641602578033813061672) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388921925) (lf 116555078467668) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 7969876220142187741192) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 1008918476045942860) (lf 127558247759952) (lf 1302667)) (node (lf 130303739076749) (lf 963875884916981804) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 1130522263121756172) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 7969759128750899150860) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145171) (lf 136351522422836) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 8855392017465150701620) (lf 12550824083) (lf 12550824083)) (node (lf 190221820444698) (lf 792723702222815268) (lf 190221820444698) (lf 190221820444698)) (node (lf 3293511) (lf 7305658333195195957270) (lf 3293511) (lf 3293511))) (node (node (lf 53328528777233) (lf 8855193845887406506012) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581232) (lf 918836585276473402) (lf 1581232) (lf 1581232)) (node (lf 136355549880488) (lf 138004280361054) (lf 136355549880488) (lf 136355549880488)) (node (lf 3408249) (lf 127554086895648) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 810740295393411083) (lf 891820483057057854) (lf 1122439)) (node (lf 97318121824421) (lf 7527091329569755938856) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062970472097464460) (lf 1080987063388258400) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121147447) (lf 8781623031379431981064) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 92369446043676) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 8265105209906579554348) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 137998642053140) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 127552744718348) (lf 3277079) (lf 3277079))) (node (node (lf 6862900449933387776138) (lf 12483067962) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1499191) (lf 864793395250806838) (lf 1499191) (lf 1499191)) (node (lf 778271) (lf 1130525563401519142) (lf 778271) (lf 778271)) (node (lf 3359063) (lf 1044942875756363798) (lf 3359063) (lf 3359063))) (node (node (lf 1008911880453079184) (lf 8264952078723155656732) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 1008918479602712652) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 6051198663690790535176) (lf 7584211023) (lf 7584211023)) (node (lf 3408255) (lf 7305793448880598712356) (lf 3408255) (lf 3408255)))) (node (node (node (lf 614411) (lf 837768496066019380) (lf 130849266335806) (lf 614411)) (node (lf 3154485291) (lf 1008898682219397160) (lf 3154485291) (lf 3154485291)) (node (lf 16040714443) (lf 1130488177992351752) (lf 16040714443) (lf 16040714443)) (node (lf 1121531563521933528) (lf 8191020978444014092300) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013707411) (lf 102265856147496) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 7896026217641687826484) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061571270) (lf 1130525562327777302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211559) (lf 7305631310497920057364) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397525) (lf 13691043916) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120606761) (lf 918834386387435574) (lf 8120606761) (lf 8120606761)) (node (lf 1585320401457315872) (lf 1130514568956166192) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490145) (lf 720660606935629850) (lf 3490145) (lf 3490145))) (node (node (lf 15235113123) (lf 7822257242551085383708) (lf 15235113123) (lf 15235113123)) (node (lf 118211393151171) (lf 123158188032096) (lf 118211393151171) (lf 118211393151171)) (node (lf 1974385) (lf 7231862342004387381256) (lf 1974385) (lf 1974385)) (node (lf 12080701492) (lf 1044928583178731558) (lf 12080701492) (lf 12080701492)))))))
set_option maxRecDepth 524288 in
private def p39895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eec3805283826e33b2940c0dd01ae31e293fc24904a2320a93ec2a5053634f293dc6f324f31eec35d51d580b609448ea52779ab244946ab527580b202cc8f9813ca4e7135c27085711abd49c607280b2a4df1f743944dab8b5a36aa936c3cd08c549ae8928da6a4d3038406e8c80a4cf07941195265852e32aa931cd590b5a3692930c7cb0d85497e8cc82f6a4bb342468b85ad224a345292dd23921f5439e312868721ce1eba92cc69f24af1a1c87387daa4ab43443c152539b4e48646db525199724864660524f8b4e46be31291af0f05493688785a68fa71f4c343524b80960272924d2392475491e020923ca48b1f2c38451f1a3e21c02921c1d3078948662409218a48306640b680b3012248fe36587c90d8148f6073806ea4770204020809ca473018491bc06f246b1a2c0208043032548ce23984771b4948c636780b2a45f1eec39e522d80b601746ab522b88fa15c2914c1e30525489e6be92258b5a0f241fe5223846203e48f4d1e90e0548861e4921f89c20ff290ec0270525486e8eb8d28a43313f42b8521788e611dc90acd7f224a35f2113c083044d484e2f489a8a32f00c40699196a423010c87c520fa24a36a2906c4411301482e02c91eea40b34548928d168d5303b490246a380b2037412d80b30d961b3c35186a90d6e1b74904c069000204da903c0450a0d0be617c80b2a40b011403847198e3211b464947158f961c52901c0f923dd4806021806ca3ff47cc05951efa3de02ca8fec7bb0db947ee2f48c0ca3f303848cd4a6d8bba29b28fbc5dd121d47d60318070a3e71b748f8c7bb0d9d47be36891e9a22e04da38cc2d323d2324c059860105f31b4c17c86af8d5e1c628f6c5c519ed47ae03d807d1a1947a607280dd1925479e2f48a96a3cb02040c3918ea3c701641a78381026e1c8e39191e18f921b62668c08102d205ac04e804919a1477e02c803501b6465e03480b3232e1ada8eec5ed01651b9e3d086e6a23f447c17951db848e08f41af8136a32b46546dd51d9834204da8ebc181237947560198068a3a7098403851d180be01b28e7c2c9239b07c414951cb81d20f128e4c6ef0385471e07091c4a34f469c36951c58382470e05991c1a32e1bba8dfc04100e146f634191bb8106058a8c8d19102da020466251b981f6050a8dbc231236b1b7c3d08702a36704dc03491b18db21f2435b46d58f961b528d7c7dd0f5d46b6020806ea217021c88551ab80b204da8d4c6e103d2469e11891a58d5e1c128d1c7df0f331f443cc519d8e0a02cc35786d2844f1a0c8ce421f843e005c11351a1810646728cfc1e9046146760818166a3370bcc8ccc0b30e26465e3e486caa32b039417987130d461b2c059846708d2462a8c9c26d078946460b4816b02da338c662918f809202728c6c47508e2462e6d691251b6946260f7823ca30f017c03947a98c0a1ace35987a8a30b196434e90d3a1a619da8c1c0e700e1460628b891ea2ff03b4036517d8d0645ee0418166a2f318ec3188403080a1204281517787961a2c201917589021632899c51f092644ca33ec6530a4619f28b9c1f903f6191289cc54f227145c63298690a2df196c33b516d82a205e28b5c6590d3d45a633b86490d621efa38dc7d10e351f3e32a87ce8d6b1ad43e6c7cd0d0d459e2db831aa2cb124c8b1d15b0af9458633383fb09c51f3e19783588e3b033c2b745818d0e160438e87cea2bf19bc8a9515d8afe456e3bc86b18d621f3c343515983e600b28abc6650d3d45562be87550e3b1f443bc41f58d0e07d438e51538ca219f23d9c7b30c491d5e3e18756a2a30d6402782208e5f1dc43c0872ea29f1d4c3b4c7dd0ed145363b487dd0f79452e0e98594a29318943b687c30f65451e27187530ebf1f743af51458d060e841d1833d0519450e3e1871ca2830f0c89fc319060a034289ec0270052168289dc54f012a07440c85139839e02540c8513785ce0a3289ac69b0c061f6c3ee87a2a26719dc898c57d225f1f043e1877aa25b1934287849d096944ae00a802907dd44a676a82a520a913ee27e84fb0219449e02f826f00e510d61e98434a24b021c23d83d30875448e32a8356a24304a40138222a23f1bf43e48712874b1a0c1d2511d817a03340ec511b8822393288cc0650805445e3d086dea22b0cc41ab51138186032401651118c9616ac887c6870f0e07d63e187d283e707cc0fa8644a21b019423d8400a21711f421d51098ba21754577510781da06bc0eb51058c221864172848501a112b608084aca207151c22f51018c6618fc2814ee99e4a3ba426e8f1ea1ff06c42b450fd88ce126287dc0ed035e076287cc0ed21ef017c03750f581f604aa0f0c54708c5076e0f080b903b543ce2ea86908d03194434050f180be03bc13580708a0f017c1378070886b021c23d84348a03141c31a8500a1df324429b8c968ad701941e584028acf15ac06685668c5b18ec31690ed8a9e1a42875c42d0a7643a6343876921cf1f743e650e585d20a3a871c7bf0f0b1f443c250e18552437e343870f0f561f5286ec63b0c5a436e2ea90d98a8e1a4286bc55d0a8611cc34d50d5885a1502869c7bd21a31f743ed50cf894a129c01645df8bbe178405950cd83ee0b9c12250cb8aaa128429d50c78a2612348634bf58a2e147c5fa46778c9219da864c48f09263082863c3fb083d) (q (ReplayFast.packedGroup 6 0x33b46798cf70b8a08b46814cf3819a02fc892843b19ea0f342078cf2845b033406585fc815b06d411380cd019602b46788cff0bfa4b5a056c1ad00ce08b4056920981b649a469440ad845a02b40d681b5032e03340658057241209441268d2926224c543d086df0dea08aa904c0ad032e4b6416d800aa367032c05f8683233e08c49148d268017015c90487750e0a08c40058003236508b605681b5032e032c05f80570d0608b496c82db265a487c90487750e0a467c11892291ae9482602b86bf0dc24822996c22d25b20b6c05681ad032e032c02b80db01a632a40c1930b199a349c07a91e9233d487e11692d905b602b40cb80cd0196015c90f87a10da21c0c118800701664cae2fe932588f2463290fc22d25b202b4992921ea3e347c411a521f835a0334065921ea5b302b40d681b5032e02fc02b8683254a34ac6ca80db00d21adc35d87c90f761b6437992d89a6f34dc3068d38a65334c48928d2ea64b1bd436f8197017e015c34192d9826e04ec079855502ca05a40e1422d819602e41239329064606b41269319036a08b496c93251a92352c34c860d1a994ca60d6824d263206d406680cb045a4b649928d3d1a924ad418785f90d323532992c1b525fe35d46bb93250c1a4c8a992d2ff019a032c2fc93238d3235e298fcd2725fe348a98cc0db01be34ca96cc0ad035a06d40cb80cd0196015c98a87a10dbe1bd41158d35243f34dc34c93091a7108ae0cb80bf00ae1a0c115422d815a06b40da8197019a032c05f80570d0634ac6a180db25fe35a498a87a10dbe1bd4115c137038203cc99140ad835a06d40cb80cd019602fc02b822b06d202b46958d9504a20934116822f01b635ec6a18d9725fe35a403e92d90bf2366423c85c50166362c367912508761eec6c483c70e7a487a96cc60d1b32363c23c8579238302cc8e081c6915b10dc936843a845706b411380570d06339c67880db05b608ac1e1931b04a210ac1d988ac8857089c67881b519fe4c7c0cb80cb01661b2c3e4871305f617fc96c422b844e4c646528031036a33fc98f8cf105b606b467380db032e015c065932501661b343e586a50d961f2437786b70d8202fc3418069045610ac0b2932782d20702215c227035a339c06680bf005203cc07e843b001e331c67b842b02ee024298cc227036a33fc98f8cf105b606b467380db032e015c065932501661b2c3e486ef0d6e060c663803300d20934674931924954c9603e807919da4c2c652531f88e211d467b912519e902b60d680cb017e015c3418369254a34ac06d80690d6e1ae43e487cb0d961b64361931f015a0b3c16a8d7b1ad24ad49858293052a32dc013808f264705a40b2531f835a34ac06d81b51b2a065c02b931f19b203d409c84e11b1244946c5807f264311c4059531f835a34ac06d81b51b2a065c02b8183196e01e4059931d88e211ac23a926b1b154c6e6bd836919dd4c660b481ad044e065c0e08ce6a62b0b540f4807d0da21c0c05982370bd617f498a5317833646f4341808302ce03f434581bb032a03ac079816905aa07a403e81370db21b7c3e487a10dde1b4438181c3016608dc2b986830106059c00d84650bd603442b682e5262b46346e153138c1a17d2988c6831a82359404291cca61b4c3469052ff83e24bfa987c061036e13cc0a2530d872e35e2374c1a300f61ba2985c0810d060ac414753098c1a17e2374c3bb02aa1cdc3ba86e8a60f48fc059530585ca1842957c0db01a634949578caca60703dc07a8d09044e33aa980c08525c14bfe3418085055e0a4293dd27b03814bf61cb8154a5f702e418d52f981f204da97bc4a10aaa14f297ac06323114bce2168c22a5e301f414152d1a5a202ca0b1c0830d161a0c171831b017203ac0b1917d01fa0652977c6890d060b2416392ed85c20a4a970c68325c11cae3e8872aa5d7015c06d819b038204dc8fed1fd0de54ba62098d148d931dd436452e79a0e4b9607582b90635492e04080eb0572492a971c05f0d16064c91a9182a5c307dc1738292a5bf103c68952dd83760f0296dc7750d594b6611380cd036a17e467f92d78d32340a96ac2e304794b4e00a8041032a05928e1d1c303894b463d086d0a40302e40629200a3130b8c8c452cf8fbe1dae3e8876a8f831f0c3e052cd8da602ca965cd11044e33c2964c7670f021f923aac7d10ea94b1e2fe8d98a58b10ec6c552c38c02363a960c2931ad14afe02d8683233e08c49148d0ca57b0bec95dc5ff0be54ae633185590d3d4ade6c584731b314ad6041868305220a3c01380cb22f94ace0f18290a5630d8468452af835a475a956c72907894aae14b8d06a553010407390f6a54f0a7c14d8d4304d635ea113c1b3044d060e041868303054a960418683006200cc65b8cd9030703f40c18164a3cb0cb41d9839a8e5303a48f246b58d6a1ca23edc7dd0fb645aa951cd0d0b8a345a950c045230d4a7e1278d58a53b093c68450efa1de31fa94dc24f1abd4a6634484850c3217e294bc04500dd4a562098d70a527010c8c3527788ea11c493b529184ae34ea947c0e72475463e05c80bf231d4a36946928f194605ac653528f82ee05b4665528d999a34140b88ca8a51717d42fe85ff08ca0be293ec05b0da21c0c05985ef046d499693e9265195d449e0229126a51335bc8928d6ca50f07a42d68236a50b) (ReplayFast.packedGroup 6 0x8ca999c2931a4d4cc60d88d2aa44718f4318837706ca488a3d8c7d10f621892911d2c1032e015c91180cd019602fc34586890d060b3c16a82dd1af635a46cc8293051e4c2c2fc802b196e0c2c21d8d8f08be362c2208a5ea65b065c06680cb265a08d438287750da602cc2f69330a65b033406585e926611b2604786c90e094c7e03d836905b6065c05c80cb00ae06c497c86df0f421c0c38691b3048e09441268d29263e0c6c0f4839726070a54141525d9a3a06c46824d3b8d062502679c0031a4a06c46af80cb015a342406680bf0d0633cc6a78293005610ec29b8d5899e702b468481351aa60e5c31e863106ee1a0c1b1894099a71a646a948ad80ae0934363c03500d1000e9578197115a1b1c67980db0376032c05f80570d060b6c0058247049a334c1478d3b01f24be497586dd02d205b43dd80030e660f0c1dd8397195e492c69e4d3b815a032c05f8683051e47ac0cb80b900ae343c68f8d0d063e07a43068d191a4211b42e280b324ba1b3c942823699a71b1c0cb88ad01b60b6c005824d19e604d431e863106ee02b406680cb19a6343c68392ff1a1a000c18785f91a42171492e85dd1749334e0cb82db00ae03e497c92eb0dba1eec399815107751b1e45681bb026a02b40dc80db032e032c02b8d091aa603e497c86c725d61b74656816902d61eec6698733231e34ec6a782d725cf0e5c1dd48ad86ca22b269dc29500ae4c2c15a8d511a760b4412b803505e601a493c87168d8f02b4684807b01b6065c06580bf00ae1a0c0b681c125ca1bd41cb87a11a9e1b1c14782950062023a972c0f900f649f40aa52c1819602fc34181e303d24b02957c1bb026a02b40dc8d8f082610749578d8909e2364a957c0cd018a104c20c8d891b0e0f2c200527d8dca1b8c3dd87cb0dba1bc409c91ff8386135c2b98566915b0d8c6a9422b80624aba001c0db015a065c06680b9019602fc3458689045633cc0018d0f23fe341c97f8d0d05aa002c12383231a3e183469088ad254547fe06d80ad032e0334065824d00160b742fe8d208007065c679822b01b6015c03d92f90db21b7c3e487a10d6e1b440018cb323fe00c4126806899e7036c12882cf0015000e02b819725f21b7c3d086d90f921adc360822b01b603340658cf30006002c03482dd006a17f4904400381b602e40658247049a0c6c1918295000649f416e92090c1a35dc97f8d4a800701ec06580bf0d06078c0018293195e4abe0b6808ea4fb01ec0cb80cd019617f493e92099af24bfc6a64cf380ae065c97c86df0f421c3438186d100f6036c06680b9019607a416a80b3001608dc123831b0bfa0a5414185eb072e3662115c0db032e02e40658057045601ec97c86d90dbe1f243d086b70da21c0c679824704a209348ff930b06464b9469e8d4b03d20b5430680b3046e17ac6a651ff832e0334065931105aa02cc8efd2170bfa3612679c0db032e03340658057001601a416782d505ba00d4988930b241108ae06d80ad032e032c115800b059e0b54687930b1a1908ae05680cb048e094412692e71a1d02b60cb80cd019602fc34181ad015a33cc8ef822b1a4a4cb46a792b505260a54013802b02ca10ec0b48d5900fe4cbc95781c125d61bd498187a119a61b1c0c1808f195908ae67981ad036a089c06680cb26024ccc468932b0455234634586310c7601f403f8d271ade4a2489284e10a1216446b8857911a108ae98081ad032e015c8ff8d691a4e036c99b822b01654cde98080cd01960b7c904c5fd1af108ae67981ad2602349c06d91df045547fe99d91df19e6065c02b920900024a9409b82d723fd482699d91df19e6065c06580c5017e015c341920902ca009c07981370db21f2435b8069048e08fa904c1ad00ce4ce49049339268605a499991df19e606b40cb805701661b2c36793410f921eec99b86ef0dba0a6c09d933f1a514d0e16b82cd1af54ce60b49333032e0334065805726724cec9a080b3258f0b5c16c92c6a683477c67981ad032e015c36586cf0f921eec37786dd026e04ec07a933d267f15640e1533d9952060c666533b835a4c6299cc169035a065c02b80d3266e0a5413f80b30d961f2435b8069048e0f040b1533781a64ccc8ef8cf3032e03340628057011e1b1436187bb0f961b74366813b0166135c27082d7080e3622999d30123be33cc0d681b5032e015c6ca8d351aea036c03e82d7266602cc115c6cb0d9e1f243dd86ef0dba08aa999c1b5019a02fc99993359b6244946d0c43b1b520f342078da0a3bf33cc0da91df06c63652999c0cd019611cc998c5fd1b8549de2e28db0a3bf02b40d68197019a032c05f80570d06477c9578d531a4a49dc997932d1a9e4ad41498295004e00ac0f88165087634ec0b48d5900fe4cc43e586c3011e32b49858d5105a2095c8cd53318de20702996c0ad019a032c9968d590b8a17f46b1532f806200cc656818319a54cb605680cd017e449421d8d57079a35562078d54a3bf0334065932b23bd4c5616f8d78a5b30d8c6c551df86be33cc8ef83632453033406580c5017e362c21d802b0489477e9808cf323be171490fc3631ad1477e1af921f23be48a296bc3631b3148a606680cb018a09142fe81ef1a99477e03f930119e606b40cb80cd019617f46cc8d391af20b5c8ef521f81960314123824299e702b41138ceb2602))) (q (ReplayFast.packedGroup 6 0x34ee11680ad019a02fc9628d3b08751b1e99580ad00064c048f591df032e015c116920f01661b443d087350d961f2435b82f1019603141cb86c6a657000c98ed30125294c566768ca519d2463c981c1e72605352e02b81388d8f4b5c02b824704be099c3638d4aa5af090c1af83baa58b000c98080ad255f4a8c690525d872a0e348735233832e0702914c6991ae9483e16b9314a3bf08b423b84691b75463626b8d0181f204e235dd3311b290bc61788d7b05e2033406591df015a000c98091eb05e2359416b819700ae02cc36787bb0dba02b41788d0f032e015c1168d850d32360c0db8cef01f20d8c09b42f1819a032c2fe82f1015a000c98091eb240a34049988d2b1a2236540d78cf101f214dc35d4d0180064c0490282f1231a29b49078d270b8a3402536c47314d9483e0d881af05e2000c9809205231a02b48f5819700ae02cc36887a10e6a1a6492e8d7519fe0e5c1b183baa31b02b4001930123d6065c02b8d39261a06bc0d88d031b86463405986d10f421cd496b83ba9a03033405f8699241e06c46989125087634bc1e68d00a41f033405f933494db4ca423c8477036234b235dc197263a362c914912506be36242f3c4e124e9177e00193011ad202b48f580cd017e015c01a81e7001e0f1c2e292c485e31aec00180cd019617e40dd83c3241e0bc49809205015a47ac0cb80570bbe096c8ca45df815a000c98091eb032e015c2f3825b23350bc606680cb0bf2000c98082f10bbe36646b48a6d052e365c1318d428bbf0bc406680cb0bf2000c98086830bbe29942ee8d79052e35341318dc48bbf0bc406680cb0bf202b4001930123d6065c02b930d0502177c53686cb1aee098c3e48d3d0d6e1b1a907c1bb0006033406586bb0bf20f0c98080ad0d06483c5db82811af234346b4869902a605441d98d75036e4bac676520f80064c0406680cb0d7617e490281bb078602b40cb805723d61a0c17c8bb70bda4c346cc46bb8376000c98080cb018a1a24907822d0c260f0c90286bb058607bc131823ea2a348cc6d6846f1b6933466ca81b719e11aee2ff80ad00064c048f5819700ae1aec8a88cd1036e4cac14d932d255e33c2996c68324460be42f68d20a65702b40db80032602065c02b8d0d1ad233b40b680f925ca0ecc97546bb80ae00d412b80690d761eec98fc71705f533460019301015a065c05c805722a206dc98f8ce91a86341c6558cd11a7a0e5c972531f8006032c062863d0c6207bc1318371047945466a4826322a14c2636580b2a4470e5c555520f819a032c99585ff015a000c98091eb032e015c902825b23394546314863d03de454410f5205a6860b446b4519d81661b2c3e4871305f5000e06680cb0bfa000a23ac47108ea4812669c0cb017e1a0c0f181e92665000e001822b84560b7416f8d528457358c16d8d98800708ac0018cd31b85368e18a83c299a702b469080cd017e14dc6da9125087636b41e686fd881e368a001c00304561bf46698d5e9a5b483c6d84cd399a635d406680bf0b8a4cd2669c0ad1a3a01ec0cb80cd0196031405f80570d060a4c01581e303e210ec6a48db1049a11cc2f585ad080636a237ec0031a5a1bf48ce8cd301964c249118251049a4c42984c6992581488e23c819700ae01ec05986cb0f921c4c2f58699019602fc3418d691af60a3c14a85e305ed467605686991a211bf66968479015a065c03e86fd1a12343c0f48251266d34b623c8003015a033405f86fd1a1234b495191250876345469dc3cd25bd34b60568197019a032c06280bf00ae1a0c149930b25fe00ac0f18ca71a0e01e412685eb0b5a100c68a4d01881e34b237ec6fd224a1a646c78cf38826362237ec69906d714dc6c5436786d60d9c8734003800606bc98c45eba33a08ca001c003019a032c37e8003045633fc34c8cf0845706dc0018ceb045609446778d010bd6340c1268ce925fe33b42e28cf7224a33ec2098cf48bd7033406593088457000c0db8ceb1a7602b4672807b19e20b6c0d88ce701b6065c06680cb00ae33cc11985eb0bfa33bc68185ad19ea449467b847301661b2c3e486c1045646a62e28cec8bd734ec0568ce500f6065c1168d030bd64cda69dc0cb017e1a0c0f181e9052633b2679c1b7000606c467380db015a339403d8ceb19e20b6c0cb80570e0a1dd436980b3019a032c2f686fd8bfa340a115c0ad036e339403d81b119ce036c06580bf0d060a3c985829504563292001c1970196015c31e8631026a000c679922305b60da41bb82530dfa4cb499f80d31a7606c498f91b319521c0498587bb1a4e1ccc9734d3b86d20b6c0cb80cb00ae34ec6c18cc126164be48d48d749a7703e41b482db019a032c05f80570d0634ec1cb93410462078c2fe829326454d060cb87050eea1b842ad813ca67f0da412982db032e002a994c47308ee4ca2996c00319e6488c1b481350c7a18c41bb82530dfa015c17780dd267e4cb498fc36904a61bf40d883c3263d4cb603d82db26594cfe02b82db06d2094c11686fd00f602b40cb80cb017e34ec34c8683232a4c3499dc295051d1bf616d80ad019a032c05f925d257e1bf43e487130d3234842fc85ff2676343c06e82faa677033406585f9015a4ce63068d1ea44733cc12980ad1a2233cc09a9222a66f0b7402b80dd01661b2c36787c90f761c4c38082fb0bb6) (q (ReplayFast.packedGroup 6 0x740f882c91a8a12042b8856d01a213c407485949a8b1b2c3e4871305be35f412882f29973021416f807b0346015c05986cf0f761c0439e80030d060fe465c8d5924c635fc1288233046a078c006835f06d20a4c1fe8cf7018e135c0a44cb980f610a42098d5c88530f24042805701661b3c3dd873d00061a0c2d6841307fa135c2b880cf052636040f19332829f021403d805701660bdc001868305c24bfc8ce828f05260a5400e81e3029e32ac2148da499571a2c24085710ada034427880f10b2910a636687cb0d4a1b2c3e486c100f6015c6a28cb9006a10a20a7c07b00ae02cc36687cb0d4a1b2c3e486c1195600d49a98d59195a0f240a7535380ae16b412685ea99571b343e586a50d961f24360807b00ae351c65583c90062053e0a7808ea6a30b7c03d81a30006353c94a8d6d243212049a88ceca43f0bdc90f8db5260635e404292e11ac608ac0d1807b00064b946d692190902340c9a8c57101f20da426b9274a43f121490f934f85d617f290fc003090a068c9859345243e4d1c90c91ff1a9e3594676934d84a24d2e1b4800aa68f4d1c6d2934988ce369a9a3c46f08d236ba9a2c2d105b6354290fc003090a487c9a091ff1ad94d06242857109ae068c03d921923fe353c6d08ceca43f1214209921f0bf94c2e24291ed85ca17f26d0c0f906d249d217bcda105ee44946d484131b6d0bde6d082f701be36da8cec2e126150bde6d08db11b2a0bdc6d08dc3233a4c048f6519d85ee36846e1919d23db17146ba519d9b42357c17b8dc308e601ec0d1805705be02cc8f68d8304a246743008db6a67f170c87352fd85be0ecc2f18234a33b0b7c8ce51ed810a1b343e586a50d961f243608da100f6015c34182e126160a3c1498cc1052a078c0188429a3da023c214814f829e003a6aac5ad1aa9368697e8da1266f363c8928cf2a5fb0bdc6d0869925f94cd61e680eb08c54bf68928dad25cb104c6dd46fd8dfa36b28f6c0310125368617b85371b6a1a646c54d9d8d3236d21b3c3611ab10bde17b8367010e449423f8da086cf0bdc6d8853918ee01ec02b8db701be119c6ce80cf05960b9417582e91b06357c6ca8d7504a2068c05986cf0be61eec2ff870124be467c14c85c706cd36762fe82f71b6e120c2098da88a6b03740698cb285ef4b9497e82eb05ca0b2c06780c10a6a14dc0d2807b23da0bdc6cdd12508760f346ce84130832366a6cecd9d1b4d4cce12885ea85ef015c63a8daf1afe356406f846b03d2094405985eb0d961b3c3e487bb0be61c4c38085ff05ee08c414c859d06cd47b697e82e90a6e47b26cec40f1b394c6665d82c524470a6c91152fda5fa4c5623f85fca5fb17f429b8daf0906104c6d251eda3da4a22972c36b258f104c6c751a7a34e02ca962c68324fb02141748293005611fc21d5233890617f290fc2e91ae147fe17485fca3db14dc3418d87010e11fc21d802b082635c417482929b0f104c6d74d4b8bfa36ea69dc4d7027102b66e184e11a05000e11680ad0362000c06f8d8f14db36ec34c8db683731a9c6da40ada632000e05680cd019606e40018d15224a17f496246c788da49aa058d32b1ad1000e0dc8003260202c40d886c68e171714353c6991b610bc667f853719ed054e6e18537231502c60dc8003032e03340658d3b036e02c4385815314da1a9c89285fd256e0e5c6c38d4b05e1361e681847319ed352e02b92e48d4f06dc0dc80ad00064c048f5819700ae34bc67a86a701f249f2536d3010bfa487a385d2c7260235a42fe920e82a702c469d81b7037202b4001930123d6065c06680cb00ae02cc36687cb0dc61a9c89285fd0e16054c0aa80f923da340a0a9cd3b01621c2c36787bb0dba1b2c3e486ef0aa6065c0a9839723fe34aa385c6cb0f921bbc00193012466349a353ccf51ada362407c92fc816334ec0db8d87045a02c4178ca6d1a7102c600193010372487c058814f02a205a417880ad23d6065c06680c500ae05ac0b6931508da11cc9358cf719ba32ec6d2924b231e351c14a803503ce0a0c38587bb0d4e1b740078d4b078e4cc626b8400a62b462c981c4671b754be63dd86a6a43f4a242398d789b0f000c980822d1b0e477e90793369b0f34ec0db822d02a206e417880ad00064c048f5819700ae02cc36586cd0d9e1f243e587bb0dde1c2436e8d8723be449490f8d390b8a34c290fc14f02a205a40db82f1015a000c98091eb032e05ac0b6921f1a96135c2b392778ae6071a90fccc7194a492c98a51df82d234bc0b5816d19b632e4925918f260635126c3c0ad00064c048f5819700ae02cc36787bb0dba33b490f92f89a77000c98081b90d8f1b1c1168d3b1b52370c89292769a770dac29b869923150dae6c48d95224a0daa363d2890bbf14dc6ba41b99a76361c8ef93330d8e065c02b85df03724cc49728cf08373361c0dc45df9b0e053c2ef4d878d8e06ec6c386baa3bf054436391df045a02b4001930123d6065c02b8153266a02cc99bcd6905b2366299ac6c7032e1b2c36787c90f761bbc36e81b90aa64cc48ffccd123fe352a0dcd333015a06e2999c6c7026a33446c3c36b0d8e033405f843b081e0f346c3532d89c204e22efc1690d8e477c11682f1015a000c98091eb032e015c6b48d991a560b640b680b3196e1b3492587cb1a861a942ef46c78d8e34ea995d2291af1) (ReplayFast.packedGroup 6 0xfe4679822b0c6218ec9ba822726c61414170858926ca4c5c209874f1b0d4c5e001822700ae340c6bc8d631a720da498b537587f2454409d80571a42342468b92890b5a0f2497f83fd1a0e1cfc0f2824d0eea1c14119470ba47e04ec001870b25bf021c21d8029079a45f496f470b99e60fe4115923f000645449ba936305c24cac03e870b0d06020c001816701e6089c09d8cff1a0602b46b1836924ea4db606d80d326d94dd609d8d2126d31a6468e53638d161a0c9b4528982764aba91fd23f2512053e06780c30276000c341814f08fa34646d781670b8a009c1498d70a51333cc536923f819e03240618cf30276000c341841326c633fc9449301241e48fc1138167004e4d9a696c6991a594a2609d841326c633fc679822b25114d8e06780c90186000c37e8cab08fa4d8c2e28da4a513037c23280cf0186000c02b8683247e089c0b3802701e60a4c9b08427224a4a246ab8cf500fa0da48f7536188ca015c8f9807d01661b3c3dd86dd254617146ac936f19ed4a8e02b8d0326de358a8f9c465019e030c02b93611a9e33b403f8369016647cc941523f81be119406780c30276015c3418d151a4244949518d1725fe4674147807f1a0e329c14a80b3006a110491f8092a6e70dc496a5371834e340c8d48cf6a6df0da409b536d9a72475c662536b9af216b46a753678c7a18c41b882449b730b6c6a74cf385ca04ec001868b0d0636e46888d8f010646f40b3801b01fa4d9c2418cf2a6d3020c8de8167003603f49b3d36701a136e617293651b7217f29b2c13b0006036c06980df1a6632f48eb8d189b7304ec2428cff0906119406480c326ca0b5c03e800300ae1a0c05986cb0d9e1f243dd86b70dba36e49b584131a324d54113816726d233ea9b5c13b0006015c3418d15044e059c67a802701e603f466d803300d204dc123835f25a94da6079932c9b734d9403e82d70276121467f846500ae02cc36687cb0d4a120c23f80c31b7201f409d800300ae1a0c68a8d571b4a059c0f4843101e603f4007803319b5179e1b485e6a6cf03ac0788194a43b04ec00186831a2235a4041921ca6cb47b417280c309064d8c6dcc2e5082636e29b1c13b00061a0c68a921d1ad94d8609d80030d06345c6b7921da43a059a67fc1a7035633fc1138d1ca6bf35fc2388d82a42f485c6c2535d88ca47fa9adc291052a497a95ec05701661b2c3e4871304a24af2959c29525654d6602b825123354d5e6c184e119dd4d562428db6a6a747f40e353519aea12046b6531d834606946ca51f1a3e202ca972c2d5233d4b1e187828e9b7336e42fa5295810a0b84068526b810e10da929c361046d487e3418085051e0c44068518d81e207628bcc4d7080943f66a7919d1959352e65b919d1ad10bde31e863106de052209dc13b05ee363a680c0b323e604e217bcd0105ee000c6a5857102763624278841d1b2536e63068db89b4f021c21d4d9f8bfe178c5e04d4b82760bdc2408d891a0304ec9634bc18d0617745ea44518d161a24044844108be1a0c2f48bc082770bdc09d80dd01a6037c6c08d4b08a249ac6cf84811b4d114617b813b01b6034c06f8cbd010203746c08d4b000634042b68d9f086e34cc22885890d8d368603182e301a1340617b847d1a01367e8f68d9b9b5e17146dd4d4b997a46746b84d459af246746624d018276037c06980dd05ee053c6d78d81197a46743a7c5c51ae11b1e20a840f1b3d04ee17b813b08fa021c6cd413b8276068c17b80030d8e11943a78d011b4a48646a2934f1b6a11b46d74d4599ee119416b8d5906d2002c2f682511b6a47b46bf4d01885e1b1a3a7c46f1b0d1b1e09d82d703460bdc03d800300ae02cc36787bb0dba1b1c3a785c51b4a48642408d4519ed1d3e363813b05ae01ec0d1805701661b3c3dd86dd05ee000c37e857109ae34049a791790e9e32e46d2921919ed340600186fd0ae2135c02b8d011a951d3e17b80030dfa15b42b9857109ae04ec16b807b0346015c05986cf0f761b7436587c90e9e154c8bc842d1972352c2f985ff21fa35569298cfa9a9736b490c8d029973068c03d8da08dfb12042428dac8d8f04ec36385c51b0d1b1e3638cb905d64b92363c6fd02760b5c03d81a300ae02cc36587c90e2609f417b8413029e1b1c17685f30bfe35746c0825105f532e617b84130d8d1bf617b84130d8e0b946dd46c79a96053e2428dba8277068c17b807b0276109c043847d08760f3465c814f258a1bf4363918a8dfb449423b86fc9973000c23e857109ae021c21d83cd078e007c015912500ae1a0c0a792e1258a0a4c11582e101661b3c3dd873d0dfa32e49a98d569973015c6aa83fc829f109c94a92888277487c09d846d08e636ba09dd21f05be068c17b807b0006015c05986cf0f761b7409d9301263a35b490c84811a8a33b209dd21f05be068c17b9351029e32e417b81a305be01ec02b80b30d9e1eec36e813b22f3000c02b8d57243212046758d45a31a15c209dc08505be015c05986cf0f761b7436587c90e26000c3418d45018e033c2b884d726a64864278813b04a245e4148829505e545e601591788277015c98d813b19dd4d4e04286cf0f761c0436587c90e260b7c00180570d0635f41289353052a0a4401381e304620d7c1b4814319e94d4e16f82f29a8b0214001868b0d121a0c1478293052a)))) (q (q (ReplayFast.packedGroup 6 0x449409d8003029e100667f847d0ae2369c90d83cd044e13cc3638d14829f10dc9a280ad224a109c09d814f242a34546ab80dd044e4cd20a7c0ad029e021c001868319b6059c014843b082611f4536414fa24a04ec001847f1b4e00a41e6917d1a26103c68a40ad8e16053c9809289044e4dc4385814f26024a2434180830006059c07e80f30052009c21b8535044e483c05680570852462c6d28cf719ba35bc019807d23ba018c02b86cb0d9e1f243dd86b70dba01a409c8137048e135c1af840088531c2c0a7930125121a0c041800302ce03f40798029004e10dc29a8227241e02b402b807f0852337c0594429a60233cc03180570d961b3c3e487bb0d6e1b7421485c51ada3354941803306be01a409c824709ae100611e80cf080110a636787bb0dba018c02b8dad22f204e20a7c0ad0e1610dc001868b0d1208ac0a782270852069c0ce8cef1a0633dc67391d70c2a33ec22f8ca50c024832214c4370e1602b4115814f0a6a089c2149273242910a6385822b086e02b40a78083044e14d4341800302ce009c0798cfd085222b466fc473260522b695a829500fe1a0c041800302ce03cc8de81690a6a089c02b80b30d961b3c3e487bb0d821adc36e88ad19be4cbc0478cad00d20ad49484cdf80fe35f2456c05719de4dbc6a844298d06020c00181670052006c98b9324829f04ec0018d212512343c68b8d151a1201fc239814f034e33fc90c8ce4829f094406e80850276015c34180b30d961b3c3e487bb0d6e1c040a78ce506d247c411885db03c64d6a0a7c25101ba04ec0a780fb23aa332a0a7c065010a04ec02b88ad00d2341c017803703e200b41e58d12815b1c2c21b842926024a24113853526e24a2490783f922a202b46c386830106000c0b380f3044e483c02b807f19e602cc36787bb0dba053c69d8570815b4a2434180830006059c079822707f2454402b8cdf00fe02cc36787bb0dba33cc6aa85c5015a04e26aac057265a35d2679d1a91a05337e02b8d6f19ee36c403e84e11a0123566bf8d650b8a3612214c3f90e1610dc09d822b19be089c2148cff029e486a214c4370e1608ac66f853507f2454446a84131b0e36ec6ae807f08524c5a46ac70b045610dc66f8083044e14d4341800302ce009c0798cfd07f2454402b88d501661b3c3dd86dd247e1c2c21b822b19be089c46a86830106000c0b380f30a6a0fe48a88cf31aaa4ad46bec29526b1235631d863107f2142403f8db519ee36c493184e111a935566bf931b19de4d5c03f927499e7337c04182270a6a1a0c0018167004e03cc67e83f922a2015c679932b254635fc03e81e924c64cca67ec683019e0a4c9b04cdf87f2454409d86891a42345c68485ad19be18541db8bc099bf16b403f813b1a1e094406e805706c247c20a7c413029d1c2e385934f25be1c2c21b813b00064af41138cdf034e06ac67f921b0ae213c467e841d1aa9337e21b870b25be4af40418227000614d4341816701fa17f417480f3268a015c998857109ae35f46a78ceb1ab201f409c86d90dbe1f243d086b70da2337c0594d7d8e16000c21b92df257a020c11385350d06059c00d8029268a4cdc2018d7c99bf10dc2338cdea66310dc38592df257a020c001868302ce006c01493310806355a998c4370e164b7c95e8083044e000c29a868302ce006c0798029268a4cc499bc25108064d2c67a5331886e35fc6be931b19de4d7c03f933124e94cd69a68cf4a57b4d1409d80031a1e345c68a8d0901ba094495e857109fa33940d3934aa57b04ec03f8d0f01ba33fc68e847525794ba629990e6a5bf1c2c9a7870b07f2336c113921b086e14d49a285fd05d233cc6bf92739ab24d3467b521b8276000c318863b034e067467f8ce70ae215b4902c5890a0914d600180db01ba486c29a4cf3879211bc03f93450d06020c001816701e6089c02b80b30d961b3436787c90f961eec35b86a50dba1c046799205247f33ac9398138a40b1a0c041800302ce03f4079822700ae07a4007803319ae331c1288369233d33ce34180830006059c07e8d6519aa47546a74cdb8276104c68c470b886e04ec00180570d06030c06480cf08ca1214241936519fe1c2c1138167004e03cc07e829323e633cc6be8da519ea336c03f803301661b2c36787c90f761adc36e91d500d204dc6ab824706be08f2679c683019e030c001870b02ce009c11380c926ce33ca8f9d343240a3592679c683019e030c00184370e16059c013829301fa03cc113813b090a33fc9b2846500ae4d148f9807d01661b2c3e486b70826337e9b28d5d19be47546c0470b8276120c9748d18886f33cc21b8d990e16171499b8d8a8e1710dc90e82e11ad110de67980030d161a2491f870b26020b8c9b19289010e10dc21d93351b411c2e91f813b00061a0c38592df010e449421d8d150052059a96fc70b19e608ac91f80030d064b7c041816726c6006c01482e1264a4da42e284031b494da61138d6f19da069c98b5325880636b298bc6830106000c0b380f3044e015c03f84730b8a353c6768369026e1b7c3d086d10166036c0698d2723ae32ba951c13b19fe1a0c041800302ce03cc11380571af2370c951807d264a1b7c3d086d126da02ca96fc13b00063454690928900ca0214170874f99564da2385d23f0276000c96f923f00061c2c2b884d70ada) (q (ReplayFast.packedGroup 6 0x356467b8db500b607a407c83690d3217a46d88237090215c438284d70eea1b8409e408b8c7a18c41bb814f07f233f4077808b0dbf0d846ab408b872e1a0c44a8897085e14dc67985c5086203e46b18dc30dfa07a42b884d7197204f436f86dd0f421eec355870d0dca003c1418155005e022c14a8169013a331269dccdb05ee22c431882f719b64abc31e80ad06ee1a0c1cb8d3b1ab233dc6da926306d22d9269dccdb05ee4abc1cb863d0c6202b41bb870b19fa34ec077805f0c621a0c31d856d0ae214142c4806f0086010491a83c1251a27ea69dc39719fa34ec6aa8d5786c633aa6aac36919e534ee05e80c90d161a2434185c5085a2d8422f8dc50082344e138807099fb000c16a4cdb85ee4abc31e8631015a0ddc0a78d691ade353c6768d7906d211cc5e09229090215c426b8cb9090215c4278856d0006321c02f868b0d1235c42ca80d9195e02046558cdb22ee116266dc041010203bc050809f05fa061c9714bc19af231c43418d6d26d62d945b1c395071a14e41b5c695267d0bde31e8631015a0ddc001868b0d120b9417b8d111a2e31fc6848d0d19ca017c077836916c6120c068808106d52d8e6848ce506d2171c63686310d0618ec9858d150a1234742708b630bcf1a5c1c5839325d10bde17280ad05ee48cc31e863106ee053c8f5930b0802179c374cd8b0d8f14dc6ca45e78c7618c4985850923da1a0c1cb85e705e21b1c6ac8da51b620da42708b628d8f1a2c344868305e214dc6af8369085a2d8429a845e8bcf119491682f10d8e03e46ac8da51b6210dc2f346c788ca14dc1788d5f1a6a4d5407c836901c647ba200c00321dd0bde17b8d6e86d7117c216889e85ef4c2c2ef40ad880202b495782f70d8e48641fc836b24320fe495786e90b8a34b2374d21907f2054a363c6b901de1ba436380ef00c218f4318836f0286008400a80d1060245fa374c6b90dd222c65368d8a8dd303bc0308683072e1ba46ac8da51b6a16b45e088b101a20c0c03a46e98d161c2c2b6857109e6165236cc5371b850bde05e80ad08021a2c35c86d905ee1ba424084f70b1a496a374c6b905ee01840a7863d0c621a0c243856321f605a491a917f06de09c40a180f30dd2362c6ac8db506ce0e5c6d58b648dd3365c1cb86e90b8a23461b08d628db310040568465029e47ac36c9219245a23446c58d591b4a10dc6da80b30d9e1eec3808367250d234605691eb08021b6490c814f11a229b62e28d9891a3366c1cb922d0b8a119405e80610c7a18c46b18d3903d2038c05986cd0f961b8c3848283052a46440aa80f3115b0dbc0a146d98db21c2e29b85c51b851b660dc8d8a8d73000c64882d58b8a3272056d1ed015a03c41728061000618f431886b918fe1b1c1b78143002a0b548bf46b9890612140568401029e18f431886830d7214dc6ca8d5f072e0dbc1b089408d7348b403080030c7a18c46488d8b1ab21ae41b783670e66050c3dd80150e0245fc123919e8d8f48e488346b986ce4b9a17bc06105ed14d602090f8815b053c29a8d191a0a038c05691ec8a6b47b40a78485015a10dc29b8d3501c64d5221bcdaf01c634c2200c061029e47ac0018c871ade353c02d84011af211cc29a8437016602c490c85711ada35c426b83c926d603641fe8caf0e7e01048c1877521e2091c38292671a7910de21b8d6e8a6b000c6438d6f1af211cc6a7805b00c2053c29a80b31ae203646578041230609c46bb45358006321c6bc84731a9e016c0778d6900c21b3c3dd873d0d324d441e4936b07fa135c0378015028910de6bc84731a9e016c36787bb0e7a02c490c85711ada135c1e4936b07f901de023827100ed10060018c8701de0184172840101a2004c03744019ade343424285de85ab0c542fa414f829e0b5c16a8d52829f36e46b440ad890a47ac05683c1029e10049588d10880312140018401086e322c21dc2711b2d10de1b3853706c2357a200c465090648b405986cd0f961c24200414f88ca120c91680b30d9e1eec38080bd01860b940a78d09257e091c99c8322829f1194241922d01661b3c3dd87010d9a1f2c38484850802091c8cf814e8803121405e82e506460c6c306829508020e5c6cb4401850607a40a7cd59027714dc6af40ad9ade177c68640038276000c02b8683086e02b468892cb0106089c0b38535004e00a4079814f1b16449421d8d89019e119423f847d243a0a4c8ef8d9500fa06a438580b2829f04ec05692cb1a221a0c041800302ce03cc00d8027086e14d4952807f029e354c9808d6923e617146cc82eb085210040d48d950d6f12149a7440180ae1004059442988ca4d3a200c0570d961b3c3e487bb0d6e1b748ed8068829f01fc09d80ad2596344434180830006059c07e8cd9237a05a421b8535254a35ec8ea86b90f961b0c0a7819b1a56363c8eb8cb7088202420a7c437015a35ec09d92cb1a221a0c041800302ce03f466c853523aa1adc3e486d90d960b3c03f80f300ae02cc09c846508e2135c2b88d94815b10dc09d8003015a44940a7930123e610a42009125010e109c09d80030d061b1c8c58d1502ce00a421d847d1a591b1e043800300ae1a0c3638cdb02ce14d401480f30876119423e870b016601f403c8ced1aea32bc8eb88d08e17015c36787bb0dba104c67d932d1b6d1b1e1138cda885311fc9a7414f815a) (ReplayFast.packedGroup 6 0x32b4220829b1559114604580ad02a6114429a86a68d77119c93846a7890a15c426b856d0b12154c9a2868b0d121a0c162845f0d4e0e5c35d8d81197a0a6c2168aac8d77119c35d8cb3197e039465c8ca50822494235dc39701da017c3418441155a0a6c14f92971a811a9e9a28d65195e35c46b980d708ce4d042088d6c88a3016c9a281a308a2177c1cb81e90a6e36dc23380ed00f6360c07280b30d9a1f2c371870905060a5491d872902d23384352c0f702a911463458689058a117c2ef83970d4a114429b8db68d4b14dc66044518d061104556829b05e314dc6c14153811602b402f924702a5078e073805b034601ec2ef839703d20bdc36687cb0dc61c2414182952476078c0b4815501f20bc217bc22b1b0234cc6db80e1264108ae23380b301ca038c69441e381ce49220a9c08b07861a2c31e86310d12117c0c88153090a15b42b8859509e60ddc0f1415382a60e5c29b845082a71a2c2c88caf1a4e35d46b884410af22f7a056d345034601ec0018c851926321c644805b01ca119c1cb81e901661b3436887cb0f421b8c384873505060a5414d829718f2320c040804b015a1ca40748c7b013a03dc0b48154815b068c001868b080212142b6857125ce16541b484f318f9022e341808b017e032c0cb80ad1a22345c684807f00b60b6c11692af1a424bfc8ce828f08e6341c65382950076054c0a780d91a31054e2208d18815b022c06580bf00061a0c0568c8b02a635a463a829282a702b411588b08163005c03840ad8116032c05f80030c7a18c4341822b015a32446ac80b106ee33dc1b481531ade0a4c6898db282a736d434183970bd22d92058c22b015a36d4058808a815b1a0c04580cb017e054c149802b015a0334062840282a7022c0a981b10d4a08ac05c80c50dfa46b431e863106ee1a2c0c882f7072e17143418d631a723314681836902da27a217bc6831af231c46a78caf19da349c1b4816d16c627a20a9c63d0c621a941bb822b015a0fe40458197019602fc341815325fe46741478293052a0fe403d82f71a26355a352c22b015a0fe404580cb017e1a0c0db88ad0d4a005c14981528d4b02e4062806e82a74cac2e28152845708b404541e38d161a24341845f03221a941cb81e30d4e0da46ae8d25045632b2353c68319ce33ec1158ca48d4b35c46938d4f195e33b4220816d06d227b2228c683198234d46db822b82da11044fe41e38d0610b45b040ad80f6022c0cb80cd245a47b48a8822b015a362c6a98d991b124b041e485ad03c633c407c85c51ad2352c97f8d430076003c35287cb0d9a1cec059922101aa1aea0f1c1350a6e3342056c631011603348f680cb017e18f434180ad1ab236d493180b106ee33dc1b48b65072e17746b78b71258e2e92058c1b70d4d02b604580cd23da08ac31881970c7a02b41bb80b10362078c044919d08a21c346aa85c521f91c362e28bc08dfb000c67e8c8688a3454403d86831ac6340c6dd8dad1a724c341b480f901c62d941fd927483c74544916868b0d12117c0c881e30dfa35746568d25088211440b683b313d91bf6344868b08be35f469d41e38d06358c6818dbb198a1bf41b48441072e2d82058c63d0c6202b41bb808b019a47b491680cb017e1a2c34486830e1602c48ce828f0526117c178829503c622541b18d3a815b022c06691ed04564544916807b035e06dc38580b125fe14dc6a48db71a6a46740568cc08dfb01ec6dd8d45241234e4056c44101b200ec920408b8d06022c04282e105260074056870d1a2234843a7808b0e1a02b46908d091a2e34448ce868b0c7a18c43448d150b5a1bf41bb8ce506d2117c66d470d8d06022c04282e10526000c3868c8b18eb344c6cb470d80f602b4341808b010a0b84149801d051e0a548ce92ff0c7a18c40d1870d07f232ac63a86fd06ee344c6ab8d2d1b69355e344868b08be0bc40a98d3b06d23582689c0ef003a005c6894c758006324417bc003193a11cc642805b05ed1c36056822b0d06022c8ce868b0c7a18c434491510dfa0ddc386855308be355c63a8d5919ee36d49318daf19760da45b28b7f01b20e3465c8d87894243aa6abc6890d16467422f808505c21a0c1478295052648b40f1827d112a34ec6ab8d7d86d233ec65283b308a134ee2f48cdb885a2dfa44ac07b1a0636ec6a292091b5a03e444a470d8d06022c04282e10526007497f919d051e0a54056807b03461c34077848701a11a561ca838d0d2a439a386d151245a1c3237ec6830116021417086fd052522b60018c9d112f1a6464b40ad8d06022c04282e105264674345863d0c621a2431d845f112e121424180ad1a3a34546888d171a12346465386fd08820ddc672850906d213845bc40ad8116225c2418485015a1ba244bc683010a0b84149801d243e17e2056c07b015a022c04282e10d060a4c8ce930b268e1bf444b8d5919ee36946d78cbb1b620b6c1b480f909c2036493a4897a61648b403d919d0d060214170829303c60a3c14a92ff05e203e429b8db71b5235246608895879200ec22080d90126003c97c86c48e1b000c17b8c908dfb009c00e863d0c6222b217bc003190a324c6418c7905b600ec22080d9029f4c1c049408b811602b495781a31b1629b46b440ad815a34449858cfe815b4c2c98e408ba3d602b417b92af19b634ec458814f0116))) (q (ReplayFast.packedGroup 6 0x4c0409d81b90e1635d20dcc70b264504ee04582e3080203bc13283c10646183429b8dbe815b120c9a7408b8c7a18c4344808b015a344468b813b045a06e4690861506de0efc14141b99a1e34640d88d0900b601fc6889345090a15b42c48d1b077e06e435d81a719ca48642088d1483731b3c3dd8701037108b60568d1700fe022c6888d1d045a1a64690422d9a3a344467f8d0900b64d146878d190e1a1b3c3dd8701077e06e6684805b1a2218f4318836f253a0d8444e92bf233e0ba4686413b815a345c0458d11268a343c1e18d05037204ec6908d0f0d1218541168d1883d306dc90c413b9a223424217807f027603840ce805b01661b443d087350d961f24389868305f60be414a81e91a1a021487241e98d060a041dd822f176906e604580ad1a1e34140708d11033a0f0c684805b1a2e01fc9a2863d0c621a0c68e847501661b2c36787c90f761c4c380836f253a0d8417d8b5f113a4afc2ff92fd019e17cc69040ad8116000c0568c8b1b1606e436381b103d106e60568d53011635ec167805b1b1601ec695819901c206e46cc92b701661b2c3e48713049e4b0c17d422b8cca439a0dccd7b1a5606646a982cf00b601ec12785371b2a363c6bd8d2b01c208ac36587c90e260bec09dc485257502b60458003027606e40d880ad192207a61df80ed00be48dc0eb40ad815a022c344813b0c2a18f431883bf03d20dbc141c5dd0d062edc1d98b7283d34d140d1807b0d0636146b18dbb00b6119c07280b30d9a1b3c3e587bb0dc61c2438081e9010a23441279195256608c20f4c003193a03b40d1807b1af24c340f48283052a0a6c662923b0e5205a43528ce2856b14e487341b9815a06e415a80ad0c7a18c436c85371abe31dc1b7836106d50ad604583be827702b40459345034601ec31e86310d060f0c09d80bf01960ad46ac8d7f1b6a34c402d80e11b3a36c40db837719ee0da45af83970bda17746b7933b05f10ad609d80b9019602fc04583c3015a18f4318868306ce06dc1bb82ed051e0a4c0f182b505ee34946378d3919ce0da41b542f7852a4d140d1807b05ee038421783950bbe33ac02c85068bbf016c283c5dd05f10e566b18d4d00b609248cd436b8a721a0c28342ed8c7a18c41bb83c3268a23541768d270b8a34e2176c539034601ec34180e1085e33cc02c80b30da21e8439a82ed0b8a170c6388d4f06d232e45af866324b90bb60d18d631af20da4973413b811602b49a281a3000604ec6488d591b6a016c1768d9d1b624aa46bf8d3101c201ec65d81e302da033c2b685ed0ae6470a176c00319220f0c0e2c5df0082039c353413b81160f0c056813b05da0d9c0e2836b1a7231bc692863d0c621a0c1ca921906ee339c1b485390a0f170c34a8b5e872b34e46378d250d0634bc2d68b6317690dae9a2800306d64aa4642436b86d64aa40d1807b01c2016c23980b30d9e1eec39e8003072a15c426b8cb918fa48649128c8e872b02140018683019e0a3c14a871886d7000c9548c9c838b154c9a281a300f61a2c0c881e3019e15b42b8857309ae07146928d39265232a402d80d7016632e43678ce70f76486439e92251a5d07160d1807b01c20dac656816d109a07121b5c1a300f6016c0e2816d198a11cc65c80b3194a1b3c92887bb079216b439e83fc86cf022c0568367255222b21b3c3c30d1606441b385371a690d9e34186d90a6e31dc660816d16c627ea176d345000632246a88d29242e361429b8d8325520bb2178c05b24a50bb602d81a300f632cc06a80b30d9e1eec39e81e3019e15c426b8cb919de486491341e3810a1a2434191cf051d04ee04583c3015a4d140d1807b0d120bb446a813b0dfa017c0f1808101ce03442408615245a0bc41cb8d9b0d761b343e5870906ce07a42e28d6286cf039c0208283052e17146a685071b890bc66bc8d71045b18048fd41e3811602b41e188d50d161a2434182c50322078c1b3808b015a0f0c46a868b0322078c0f4805b268a068c03d822d0f961b341158d9a845b0e5c03d87090b8a0a0c14d8cc483c71a2416286831af231c46938caf02da271c4fd853907520e541b5413b81160f0c0a98401268a078c09d40ad81164d140d1807b0d121a0c056808505d20a3c1498295003a07c4164822d01d21d3c9ae80d105e2120c6ac8d7f1a8e36bc916824911291d3e05682e90e9d0bc6344808b015a02141748683051e0a4c0f882c9045a03a400e8295268a068c03d935d01a21214241922d05e214dc9aa929b112b03948cd422d815a1a0c1748085052607c4147829501164d140d1807b045a35646bf8d471a62016c12480e126ba466a116c08b015a0ba43a7822c85ef007400b800300de3222116c689010a0ba4341828f052607c4164801d052a4d140d1807b00064d7417b848501a2039c1168c8885ef4d140d1807b05e208b407380d1090648b409d807b03464d1417b86cb0f921c4c2fa85ff0a6e34d46a480e104920bea116c003190a49a493f805b233502b611680ac8e9f03342fe4367a44632b2056c08b0c7a18c434180ad1ade0e5c1b783bf06ce2d7a386c0e508d602ca353c00321ee32422efcd6f1afe1a243419318838b071437a842f25a1114636880b282a71a2434182c50bbe0bc429b9223198102b604580ad08a2353c1cb81530a6a35446a78d5d0d161a2434182c508be) (q (ReplayFast.packedGroup 6 0x78c16a926523350b566598d411aca0a7c01d814e807b089c0589345045a020c341816701e603f416a8d251a4633341b481e5007a08c400792db0e090b56341808302ce03f48de8169034e4d1411380b1238e09ae0588d5119ae350498d81e5236e022a116c22719ce33bc674819d01c2466c14a8297256a33b20b1c07f048e089c0018c8b191231f40b182d100b2069c1e19269026e4ad414a839482c701fc0d691bd02fe05a48eb82270006322463e928118f231ec1688059034e00e40b1808f0d861f2c36686bb1925058e001829505364ad464340ada602017467a80ad19e504de03f8227000632249348c7d190201640d3813718f603d40b181b5192e11c405986cb0d9e1f243dd86ef0dba071c2aa813882c7000c1138c7d00b201fc8de816903821bcc37a87bb0f421b7436881390166135c23284710ae2325a09bc003190e322463586890d06060c07e8c79058a45f414d81b51556171c2f38c96811703d409b406d80da058c132808a82c701b40318073044e020c31e86310d06058c0d68167004e4dca0b1c06d2602018c03982270c7a18c434483c106e2058c8c492d5058e022c00b80eb00e1022e036930100063244643822d05a901be01e800e80db01cc113814d0106000c314863d0c621a0c1bb808b035a475c8de816702fe009c1fa806d00de4b2c6458d53196e33646b4826b254e0d646a192ef06ca10da1b5c029002a0fca037c227035a475c041868302ce0dac00a801b01e201ba21bc34f150d0fd634192ec80db1a0c0398083011606b40b38015003603c4113863d0c620ddc00183f500da322a1fac683010606b40b38015003603c48eb822700e20dae001868b0d1232146488c7d06d210b422f8944811701cc001808b191610ec001836b1915022e039808b01de0b5c87b436b85ae0d5e07791d085af010c041868b0d064b4a141cb5f05022a7209dc42d02760d8c5b341e9885a2d9a0e2c04521e104ee675836116cd02c602c805b19d5022e04180030d0632440458c9d0b8a321c1708293004e45f40da889681170b9400185f50c1a326a039c0030c5218f4344868301164c040398c6d1a22345c63f8d0d255e171c17580ad1a2a11bc0588d0f02760714134826125320efc68382c306ae347414b8a8b0d2e14cc555832b074e439a0e2cd0f000631fc68880630c7a18c41df83f519ca0dc41b1823d14ba07bc12a8d068277343c0568d1500ba34449808d0d05ae000c63f91eb1a0a0674070813b048e0984955919a82774c046888d05033a343416b8d0f01c2000c63f92a11a1e02b468a805d05d64c0468691eb1a0e0a5c94540b180e6022c98092af03d2347a039c08b038a04ec0e2808b00e60a0c9808d691b16000c64580630c7a18c41df83f506e229b40018c8b01da018c17580b104790a0e001836b191507160e28283072e0efc341895487eb441c91a917e8507022c98081c523e6068c03991eb00061a246438d651ade0a0c1238261077e0b0c29a8caf24ca035c43a8395885e466a141c0730006022c9808c8701da018c8df808b260207146b283bf1ade1a2c3448caf050635e430a8d7108be18042208be4850707140458063260201cc1df8003190e18f431882eb0506005c91a823d220e0dc2141c0032602321c07691f4838b022c0398395038a0dac35c41c580e603c4045930100c6000c6438265237e022c9808caf0006321c6b780730d1618a431e8689050634f41ab81c5008648d40238cd51ad611840b8834f0886276a1cac08b00e608b41b5c26505c6018c0e28017047d0d9e0d780d085f300ac1fa428384ca018c354422d8006326c0f4c2e32625071613280f123e904ee0018c8b04d2365a039c0731b16022c9808d6914da4d3c24286c680e704ec1e1808b2602000c03981c51921054e0f7822080e7054c045813b078607a4980806305f20e5c1168cdf247a022c980813b0786054c17c83970d161a24341845f00e610b4457407381164c0409d83c303d201cc1308269048e054c17c8397034647cc8f58dc51b3e0a0a039c08b02760f0c0f4930102a60be41cb822d00c601ca17cc6890c2a1a0c6b28d7918e235c43008b63176d0a0e14182ed1a52035c65442ed81c20354659428381661b2c3e486c1050634a46a08cb302da00ec14f808e8507499492f422d8d161a243418043008248d4023928d08c210b44fe415381160bac09d83c303d24c040318689269e02f42428153008217d430c826900e107a698084010d6e1bf209dc13b1b16022c9808d69045a29b209dc13b050607a40018c91011608b46da93011ade068c8ef91eb1b5e10dc23682ed016507a602c805d19ee07a46d242ed8da21e8439a82ec8507022c116828301de099417182f780c602c411f42ed872e09940d182e300c64b5a141d3010df908b609d808b05c612142fc860d1b2e022c171813b090a17e43068db301160b8c09d84850bf2183405685d9260247ac0dc80ef05ee0e5c141822d1a6e03bc1328063237e0bb2141c0ad090a1a0c02c805d0fce33d40db8da0845b0a0c11642f7a60235da176c0e301aa32f2141c46f269108b616b80ef04ca068c03180b30da21e8439a92e706be02c496a41b98006326a09dc6e901164c0409d8d6f072e000c64880ef04ca36c469880630d161a0c2c88daf0af201b40218041246a4a34501413b8116) (ReplayFast.packedGroup 6 0x16c8f8470b808643da384c04f22411c1e20e911a80d3015c03445a98c9616a20aac07b02a908c602d8230812701e4049408f80f2023a1fec05d07f908de02d82368467016c119423580b608d209ec059027904e602c8138812301e404847058922111a1a9c64f06a512e632684b8897b193425e44bb8c9a12ea25bc64d096d12d632684b48b57192c2d545a58c9616922d3c64b0b4d1c063e187b28dfb1f0c3c946fb8f861d8a37cc7c30e851bd63e187868de71f443a446ed8f761c92375c7bb0df11b5e3dd86d68dd31f2498446e38e721cc236fc7390e411b7639c87108db31ce438346d38e721bb2368c7810efd1b3e3c087708d9b1e043b346cb8f021d6a364c7810e991b1e3c087468d871e0437546c18f561e7235dc7ab0f291ae63d5874a8d6f1eac3a246ad8f561e22314c7dd0c511aae3ee87968d531f743c746a78eea1bea352c7a10e4d1a5e3d086f48d0f1f6434346958fae1a1a33fc7d50d0d18963dc86248cfb1edc312467b8f6a1892314c7af0c49003e355800e844f036c02b82268bcf016c97245df81f201648ec45c781ce01048e8453980c64b5229ac66d0cf9141e0429136814b020405240a1810202821adc65506b508f6031823c8873021c21c424580c60912120c063048108fe031823e8487018c1214293810a0a4a145c08505150a36042828c851f02141474291810a0a421d0c6830741133e32984ce828701840a1414980c205220a5c061029501d602f8074813f020404f409d81020272051c0810145051e0308146828b01840a244d58ca61352268c65309a1133632984cc89a7194c26943598caa0d621aec65506b911d6328867a8877194433f43a38d060e8a1cfc683073d0586041816082bf020c0af416581060592202c0650809101e0328406886f109c01e44318caa4452217c3d3221910ae02390f88853018c86640038006325a204c0031929100e0018c9287eb000c64843b78006323a1cac00319190e4e0018c8685db000c64242d78006320a16ac00319010a0e0018c7884d7000c63f422d8006322a0b3c18702cd089e93d806883d306bc0f1c0612371060e3d5870e82cf03a4040809f013a436c0ec41638baa0b0a0a7c36100e104ee38a8708826f47f40e040d7808a43e2059c5d508b102c60158224815b006c01484028117019420440738eea1cda038c2db00b6068c9738071233d002e1b2800a80e31c043dd873280df0d841b18f4080db0da406e81a7001500f6001863d0c621a243418073044e01b41df8371007a324467b92d900be2d7c03793011ade0a0454e82c50586010407391d280df18f43188073044e0dc403683bf0d0600f467b92d91afe362c0d380031922020c6ac929f026e01bc69881ad237a059c0bf80f319ba478c6a3826f1b6501be01e806d1afe4a7c6ac83bf0c7a18c4039822706e233dc96c8d8b0d062d7c44d81a700b20b44070806f1ade4ad414a91f90bda4d746da406fa33e0a0488f403d80e618f4318822706e2020c341803d035a059c013801b00de01c49808d690b8a3664175824480e301cc01e81ad23ae01bc65b91bd02fe336401c814d259601640368d7b0006322c341808302ce009c0b4807f1aa60d941278071011635a495a92ef04de365a045c2cf01ae467c14d86c880e301bc0368d7b049e01cc0a692cb06ca00f40d691d70c7a18c4113837102c610b452f406f80e6089c03683bf007a06b48eb91bd02fe18f43188371085e10b4038930123e6022c345868906c601ba045c68926020b1403f868319de331c6528ced0072035c14d80ad15560edc0a7407180e618f4318822706e201b41df803d035a475c34586890dbe01be22f81e8807b01fc039814d0c7a18c4113837100da0efc0378071048e00f49658d2b1af601640cd808b1aa64c0413091f31ad2350c2e282971b3210a48fc408b829a4b2c0cd805900fe1a0c1b282cf16be10bc8fc829505024ad46b4403d80e2091c039806d00de01fc31e8631044e0dc41df8689085e10b401e930104c247cc16180b1016645f4065813b0116348c6938363052e2a72045c1a700b247cc31e8631044e0dc41df81e30306022a09dc6831aca0d8c14140b3834e47cc31e8631044e0dc41df80f301fa04ec0458d2301663332045c1a700b20d8c045413b834e350466b80b386c6478a058c07f044e02b4116403d80e618f4318822706e201b41df842f00e2091c037807f01061a0c05886df268a04ec01e820304d6032c0cb81b505aa0b5c17680b3239a022a059c1971a4a33348d980f523d1022e34180e1233602cc5af86cf05021eec66a86dd01150bb6039868b0d12060c22f42d78d0631cc9888d830b8e14cc5af838b07261a5c87342d5844e339c67780e1085509ae113813b05ae020c34586290c7a1a0c8de8167004e03f40ca83590136089209bc365049e2972038c07300da01bc03982d700be04dc05c807082c71a2c344845e826f01cc16b805f01061a2c34191bd02ce03f48c1819480df18f4318822706e20efc04180031916322463e816305a20d8c09b8a5d25c2093c642403d844e02c40b1807f048e4d142178431085a08b40d3803d019602e41358d291a4a348c1b48cd323661c143ba86d30d5a02cc06b933d01ea01ba135c1a7268a089c05881e3030609ac07080b323361b2c14a87c924761bbc99341e385da))))) (q (q (q (ReplayFast.packedGroup 6 0x36926d9c4d71b56351406180bf0ade0ecc6d8cf5306ca403a6d7c555106136b60a88f3106ca3e326d5c0c1004609126d4c49122c536960438081004a004c1f9845a9b430c7c1e24d9f891a15f26cac1d90781360e2928cae9a17342c4044d7f8a8e35fa685c7fd1b0635146ca87ed0c920cb41d480810026020c0a886871a161b8c6cf839b053e0d841b183bf1e5a34c47954d9f865a3a141b1839a9b3b434434e4ce9876633a26cdc3b31a99365e1f385a49b2b35bc4184d8f8cfa362e36584b49b13153c22f4d85862a18626c1c8090ffa19241d486b10f7e147c32f86769b030c541df4d7f8ba235d26bec6ad0e3d35760408085061e35726b7c081010635ba6bdc5450a4232426b0cef902da39aa69cc0810106358469c4d79853e0a5c7604d779d5e0a6c7ea4d75810e020422f4d738b36169a6a9c0851aa635cc0b681711df535ce6a98081010a39bc0b58ea49ae3021c01e4d6f8a92074c0c84d6d893e12da400c7ed1002044c4114d6b850210b48198f4b06d23ff26b4c59b050210b42e74d658dbe1d723d9c0810042004c04187b3031935866b083691dca3ca40bb8e849ac700c40344d618102020c7bd8eed02ee3a426afc67f0d66180a685c08501060e7468586b49abb174c1624d5985020e742e586c10e591ea63d4867e9aaf19fc35685a49aab081c66d4d53810202140418e931efa05dc7774d518d82172a6a7d2570d3935361d481fe9a97085c1634d398102020c69bcd391a6e3bf40b88ea69a7334e47bf4d49838a0f126a3c5570a79351601080bf0285350e0bb816b1d35350624f8d3d98f21f4a69dccb3096934e677881771d2934de0b5816d1ce534d60b88eac9a670b9c0fb823e9a63097c0a94a7b85c607bc12f823e94e30134050477f94f60f8c53841ff85021dfa0fec1fd03fe1912697d0cb0a2a15543b587790afd34b62c4856e88e301fc23886e89a5734ac2ba857b1f6d34ae84e85791f6934a6330869c9a4f03c4692c1b101a1348e24184069a3f0b8415781f10515347668e8e2704a64012022c0ed00893476127825b1c2d1f6e3ed87bc9a370f9488848b18a92148425188b091830f841f288c09a33110421f8e749a271814688c6b30f89343e967853c9a0f013c0974d0180b23402682c0530059340e05e80bb0bf104ee16682f302764bc267fc0cf017a0bda67ec60105f533ee0d98103029533de2788cf58902101a132c2e304ca0c7a679c5cb19e309f41cf4cef8d9e1f943b786c10bba1724676c61b0d3533ae15e832581d6028218ec32501760c72674c2810bba40f2673c3c103121a422f6c337073d15762ae85ed0d3533962a7809b0329338e868869a99c3124c89a4cdf892244d266ec3631e85336e2cc85a699b3127428684b699af16642f185a70b623356354878299a716649274cd18da21f92666c5450d21331e2a284cc826703f40af412d826600540964cc58bba1a72660c6c1191532fe31a9152997b169465dc6f50f350fde2ea83ed87da00641fb4cb98cfe32de359860699671b2c34a4caf8cda454a656c5570afd32ae19883a499531d543c285a50c3e12d22a1c55b0a85329e1988358994b1f3435585cc993b19c42844c9b8ce20dc264bc4a309a1325633f8c938d82173a648c4a3099d323e32a8690991b142c2c64c8b8bba1732644c3a10c5e1a42643c1d3078132163aa855919071de42be453f8aae14fa640c07b00fe31fe4578c7d893e31ee3b68c798eae12da63bc6d30d0d31d610b87a098e7048c2694c718d561f32637c51b096a0f7c2314c6d83a2072c0684c6b824a0d6a5f2c30f07852f063e6832b24de0e725b2c331073d2d8e187861496c30cac1ce4aad83e20a32536c07f00fa23424fec12506b923563e0879a8fcf0c1c1df406f8fce01bc1b2900a91a3166c2e748b1824a133a457c49f0a811cfe02d873f245e46949188007046522b604080e901a122762d888978d7619ea39dd26b1b4e0f340f041a58e7606840d2473b8e763cbc0d48f928e77069c0d181ab1e6106960d281a31ea50eee930873a80e74b3403983ba90eb15240ca484d8082027a3f3c06f1e9d1f762ea84608fb30d8c8d547d782120cc40af407781de01da3eac0fd035a05fc0af47d1843e088419983588e7b014439e47cb80f6016c16d81a3234d1f260788729030e012415e82b9013e1e3c3e1c54b22e11eee2a686908f730f5c1ea86448f6f03bc38547b58a8e11623d9c12f0a9a06423d7c4a309991eae24191188f430cbc89141b7836e050a3ced1e123911e5e12391d08bcf0d842f3436780c20d9a3cac2bb0d211e4e2a586908f1f04ac09980ff22451e2607790f68de303ec0a541c38386024493086f08f0f0f441f94781802a43da3bfc6b507311dd61e5808a8ee3023c08b86d70d891d9e240808a8e6b1cd42f347638d4a1c0a3adc5ff0b751d3e2a584ce8e9b13f4045474b8056088a3a4c3cb07dd1d1e01583f08e8b07cc11047438ca21a4239ec4c907e51ce601382248e6f07cc11247358e061a941c04733804e04141ac82248e631b3433e472787960fca022c04523a11c3e047870f0d890f461e883cf0c890afe02582bf08ae0282392c0692362177a390d2570d351c668d286bf00d11c5602290f682cf01240b34711828a19c41b7436d86da18dc1ba470fa4f201a2058c019016117ae02d85ea8e1b) (q (ReplayFast.packedGroup 6 0x10347214e518ba61a426ebc4c91ecd232e064805f003e369c21bc43707e9230672884431bad22ee46088bb07c6232a0f6d0ad083a42c20f5c1ed03d618a2730c65521d937ce2a58c909bbb37747c081711d5137760bb816b1d31376e32c869a9b97175404d84629b9337246ee8dc702da376a6e4cdc91b9605c46f94dc982ee05ac6e44861841616aa2c1c7850ec1031e2c180c700ca018c02f8011003a3984291882d091a402c40c854b10c240943f88fc7106a0edc64787ff044608247e482531c01218643080c69cc3031c807886188ea2184730501f8b321692807d00f018e40943f88253203d40962db880aa03f031c0328063003e0044209841907e64052807c0c700ca018c02f801f0022207c40585b70fe220ec1f9883507ca38e4706824f0b5a38843068e44a01720b4405848d0ba220627c6c0651f1a3f5620984191e1d3e36032805f1bc7378c2058de09edb06ec8ae4f67803e00441f94e6180ca017c85a84131cc13cf63368474901720b424988408b07202c063806500be160c72d8e15882642ba6f7c49d0969202e063858322a6018403285010cde202c20e837490172284208880a914f19bc7c84869914e19b443448678cda219a453c82d10d2219c28c881e90d320b4289882490cf019403084a30a09218606480c50cda15ba2fdc7f11faa20121bac06500c2017c72d8def09ba392a063c37500ca018c030805f0b0614040638e5b1bde3854725836509ba457c45040c786ea454c1ba858300c20194280866f0d0217ec43085b7018e3d9c453486190ce218443483fb101517ee03182532049160e06480c5195e15ba09ec237236a04f21bac83b0b0619e4285806300c2007c00885fb0a4620b440f86610afa1ddc868869f0d36178c1ba8841100a16dc3f8883507e608bc1f283631e7917ee06480c500c615bc812858310760314064856f018e16dc032805f1cae42ac1298f8c818f0324063806500c617ec81290ab0b5a43027b3c06300c23db2405c06500c601847b38365203d160e28580c9018a4014402881308ea18dc33688250ade20b403180611b620ecc40583a1078205340dd85830ef21dac97b50058cde11d27fec011003a17541124fd5845e20ea7e3c83b07f620927e2c12b06b93ede40287f106f21ffa7c9c54f02553e460318061065e0dca7c6c3fb10cd320e6d28c828e63199c39891609f1312748b0857d0ebe1dda7b6d02506ca3db27bfc27100e93df612782fa9ef70a4c7abc33707413d3e27b81449e970794119c2dd04653d262a684cc9e87011c8c34f418032007c012802b219e1342798d11322313cb606680bd03bd3cae05e80bb0bf93ca60ce91c49dfb45cc11e4efb834203e409e4ef189520f6c3224eef81fe005c19981289ddb19548794ee583aa1642760c8ad0e753ade6368db89d5f19fc36085c89d5b1b043b74ea7828a0dda752c93911e23a4608989889d1b1fa440f81130ffd3a1648a808d11c9389e34186909b87128c33886449b7f0f946ddc59b0b4936e62a485909b5f0f8c2d24cef8aae33bc30f861d0b9236b68d1869a99df155c677886c9b57196433b4da58a32366e1f28ca88963187c25885a89a730ec469c4d718b32356e2d284471a8b1b243c54d39811a342e33f86b90899237633884fe91571774454c59b114b32f42e4489f866a047c1ad486d8aae14ea435c5d501360b12431c04d014920fe40787fd1a8a030c060886d107e218c43585fd11560ecc2f183651ead20fe3fe883f1152229446e85990102021466d85a504060b1c2ea83e3113d23763fe886d107e22a42ed88db8f0a23163d283bf05de181241fc83f045e22ae3fe8d5d018603042fb880f10da008c11e83b30bb6404a436cd5d1156357446d88dd010202142ce886d0f06336c2d28203058e17541f188c490db23742ce866910da08bc3548cf98bd216c2469c5bb08e9232637a87a6917f443c66d4879810202141838877842e0b0242dc6432245215e1b18fc48ffb1ff440748499eae0d847a447fd901221243fe8d6f0fda36ac0a88281010a020c7c483611f2121266858849108d214e326832d1b3521264048d45010200940098dab1b5e234c4248da510ae32bc2858db507de214c46488bf093e0f8425a8d710ea61da429d84411b6e0d9480b48539a8a20246d58daf1092369401280131b6a0fbc42983a910f233e443b485390ae35144048dab1b5e234c4248da5195e36d4285885b093e214a67cc48d07c222f680b83651eb9216e45e848d0afa1de43588cf906ca356a42ccf3706ca3f1a42bcdaf1051214e32680810106457434a81bb0d96063408784b69093234c6d78dab1012351442485351b5a2162424c8d31b5e34e4424885b10b20ea4657850b10ae19348b18087010200940098493091a217442985d107e6117269ccdab1012351405f80b50042004c0ec812b02a234e26d6c0c3017e020c2b48dac9ae33a1c1b28eb691a736bc4698d711b4b14d44144d718ffa0a0405f80b50042004c0ec812b1aa6155c42d48d391a6153c6d58d7110112276117889c9ae33514043806f085a155c45f48d39b5e234c23a86511ae2020404181930d2236946d9c60f077d234e336855711a536966b886510d22021c04091530bae3694264845a9b5f36bc6d94db79b6e3a3421f8e869b6f11042218f5c9b6736cc4044db58a9e) (ReplayFast.packedGroup 6 0x9f40438427136e403c63fc64f23e2193c63f859b23aa173c1d7879f141e1b3c8654c7f94d60de45b749b78c9e47c43278d2b18fe47541d79289136d31fe5098c7f0226155c782816d1cfd4a261f282091fca3e8c2bc8fe0913b0c2c13e842723ea0a1c142827d07423dec19392670c9a29645a98b03093e167433085e91139403e14280d1035e403c1d0528784de1862941d283244d47ae5908b291a5e2c7a0b7c287050a09f41d08f7b064e05bc327922724f2193c8f58a191426127c32c859b229221b28f5c64f075e47548f5416fa46e27645918b2124c2155c8ea816f02e63c12941c64f250647541d78a191a5e283a941cc0b1a5e2fda940cda7005247a40a68161035a3ecc158873b24d149fe63f9216a4f7453433b52699b4e00a400c8131079a09f421392690c9e49c493cca0d24e747544c452718c9e49c48f8cbff23e22842938cd2b18fe23a2934d1f51272499e2cd85cf0f36499637a8dbe98ff044c63f52638b6e18628faca0d23e9498658e8b23115e166c649cc930edd32263418c88a4bf11fc30a4bc18c9e2f0292ec0cb03bd32ee65d85cea47348e48dc523d87f616ba652d1d5247a329292dc3e52259495e36587c71b55494e09a84e4a4a3142c8a951858bba4612924d1d518e231a2923d1d518e23102920d1d518e2315291fc64f022634f291ec5dd16a948ee36087e30d3948e6380879aa46f19243268b40a46b178c694523385de0b22916d2291983475433f8cc118b5489e9139229875e2842913cbff0c9e4752501c3a7075e280a912c37b172d488e2878990a44325ac1fd8970a43f1ac490ec7bf1b55486e4f283ab162d473e343867f0dc61b048e748d591aa45ba90cccbb0b4d483637a920ca42f28641bf89b6a42b29ac1bf8c0aa41f0ebc50b8a1307ca22aa906c3e50b5548261be892aa3ff1efc33b51fb96160eac4ec51f986f60dfc47e4a0d963a0ebc50651f5967647ce32591d4a3e30ebc8ea51ef8926181a8f6c493197147ae605837b16dd47a618783bea3c707dc1738292a3c306b41e051df81fa04c28eec98f0a2a26128edc59b0b9e1e6c37a83e50b51475e5888b4b23ae277a4ffc3a7075e27fa8eccb3b13ba2c3c8ebc64b0b360eac64a4bc1874e2f028eac59b1929474e1d383af13f540ce17485f89f6747fc30a4d2b8a163ecc2ba857b1a5612cc7824fb3a06642642bb8fb2a39f173c310859b073a2c4a8e6cb13075627828e4c51b0a1a2d228e2c9e707562c62638cc71191545b66d5859b11aa173a819c4b31e4615dc780500b8a3624fa399c0fb0e65070e06a81c29efb19848194d7985a23df2005c253001535de6bc8d769ae30f8c6b84d598752356267ec0e519f9372e1d5916c9b873f248054cef8bba33ba696c6531b8534860d88d2c8a8712842a147d985c61f6268ac54f1b9534360d7814484cb03bc1324d0985d6091243dc07b00fe345c8928d1500fa34349808d09258a21ec69050438d06059401491bb019a40fe6d3803c88930e9c22448678a46219a70dd043207e103c70d51c38ba617448e180bd0142006421c51c38ba249aa8dfc04b044946f61e684d2a37316742e7471980f601fc03e87690d56173c30f8540889301ec03e8b60846b08d422487190c9e01fc03e883d111f167464a487b8b5a20f238cc3ad111e01fc03c91b90e3221ea8dcc88f00fe01e42e9871911b111262248234a36f12442be51b58c6e0e7a8d9c30707850aae10582aa889346cc447807f00f21e7c364848f0891230e0e98db8911f223c32788c30baa174443d88d9075a31c48d9c07f00fa322a8d6c33706dd46a610485a6a33f181c0dd82ef0789223e3278a6d0b361e6c36086f50cfe21be1a585a6846b08d48cf886f111a192c536859b0f361aac44751a78a4e454a8cfc07f00f217548cf488f8dea169c15187cc846b01fc03c8235111e17448cfc887111a1c66536879f0d920f8c2254235846a1e643d285dd0c091b861f185aa846b29b444640af85c6090a055c1ef048102a61b2825301ea00cc05591ab015e02a438c8234815700cc12986e1222e469435e8235015601a28cec64306e5465619883a0a323097c97a423183ca092c118518b874e24ba8c4cbad075628327c2c3e70b553a761d783b1153534d674e8d351f0943be2a284ce9f03104c877470783da39643838e5c83db3e040f6470f988e0f9c614413780621c3a07cc0f902da035409b518383ca0b6c118484d81ce21328bfc04321e945e60f88220a1a71964869869aa2ef146c8b4450783ee141a8b8c2db06c21c32387c0d30e1d456e0768074a2a3036c03447d984ce090a09bc19b026e1f624dec9bd22a2270410489cca2a3081410389e0937b26bc4de820b13610c6e18d85d3064544de07881d703be0c6c191863f8a92394231cc63917d6144460246398a1a14545f945f583de09122f9c5f3019e17d2315c6330c5618e431f826722e60b8c11f5121809a027288fc04721ed3dfe0778f7ea23716643bc87850b4908ce2d68232a22b152c269510d8816395a87ec49f0969070e01c81c2a1f7456c2c24e9d82ee05ac74e50f187ca143c84550efa11e106485650e58a9a32420e1c1770385436e298852f219b152c25184d29bdb102c6f650338bc616ba812c643201f18dc284500ba11e106c8584fc9881e105484f4f81882a104c85e4ea99c9a))) (q (ReplayFast.packedGroup 6 0x31a61bd8b68940b311413e8427140a322c21391cc988b31a413e84271186473c6228cef141230da622c27d188a30ea8e7c8c30136109c50288d119160e3c62d4c698d06153c63491cf0e862fca8e7c6830a9e109c3a188c3189233bc61e51cd91a23022634c27d0d06153c3a18427140a173c2cd8c8b18d11a1600f8684a38b0c1c1644dad895200b246ec05504fa109c46e8c6f17da366613e859b0b9e1e6c37a8d1507be1692637c8dd084e2814468896e91bb23745b14bcf8afe12dc0dd810f19c92d8635587a2940b127c04d854f084e1e6c3cf87570d9e22bc0a68193021e281425d4a09915628161ef8d1494032d5c8fa8b5091bb11fc6d383cd1a291cbe30d86768d0b03246d3438f893e153c782876d0eae31ba02ad12504fa109c02a8bcf071a27fc1d783a7071e166c502438f893e0e9c1d786850b9e1e6c3cf86cf0a763c142ad8a03140243745b08a090cb21c0495583290a1623744f4438d9b5a486c342927d04fa109c8ec91cd093e166c2e7879f0d821b3c457872f13ae0e341c7867b0bba33bc32c8d9923ae47147bdc5470e851cbe213827d239a166c2e7879f0d9e22bc3cd8757093e05cc3974dada4fa09f421391d9239a166c2e7879f0d9e22bc6d6815116c627626d6cb6316152f3e02a872d1b592d862928a258cda13fa397c3e509751cb6327827d084e47543978bc5144a05445b0872d0d8246e461f472f884e09f432791d5093e1cbc502832b146e167433092388e5f109c13e864f23aa044c397849f04fa109c5e7859d0cc217a494f91b89de3092c2d8472f82a222bc3978b609b831b2c3c54dad80aa330613e842723b219348ea91cf162605444f04ca5852600ac6d34c7b893e146c78292ab0ed931e61b88a3d8366040c0b0486f893e1e6c3cf87570d9e4a6a02acdad00aa0a1489284270bf221ba444c3af143121be13e83430a8e0a1c142868321ba1a44323862f0c4e22245138a2d248e0ebc5128c8b0b361e6c37a886e945b191c5168c710a3a127c9578c8a946b325463c87d2945b189c3239249075e28ec24f8c8b0bba1e6c6e087570ab628b427f850b096e49ec8ed4a2784fa28d451e9247075e289a51ec27d147a28e432c859b093e173c3cd879f0e021b3c19488af13f205347bd4a3d875e044c8ea8a3d093e12dc3ac86c1237231922fcc47f0bf128f6285851109fe490251aca3d075e4922511d1f11b5522261a18295194a288c4448b3f16822cec64585dd0cb2166c3cd86c10f321bd43f187a50b4e376c2ae869d0c0618142af8c7a9447437451a8a2298f7039412a82d1233528d6645879f0d9e28ce93f88ae944727945aa849f0b36173c3cd879f0eae1b3c457853b02e6156c25b8b470a1613fa1a1cef10c9e288c3278c7b19820ebc51a8a2f1466322c32c859b093e1e6c1a1870098f733bc63d52af8f364aae3ab834d096d31e630f8c7898f731ec8fa8a3898f7193c1d7811324923c1424f851b18f54a9e3e08daaa53722bc0b984b6a4ff05341d0522d8b32355a6d6c65100aa1a0c21386910a8e36b49074c7d8a3231f4782520f84fa49fc327920f141a491a907d27f245a193c9078c71253548b6327922ca54b124c87d5033a1d23c126d6d033019a02f402a85cc988b2d6462286612372155c6d652a3864e0e8294fc79b0eae1bf425d84b7081a16ba94ec7a50c054a662498602a16f156c85b52918cc2178c34d45cd8d061944348854704fa109c77892910b993bc67788b3f19de2ce2778d29924ce2d2a63fc3af248d288e92383af18fe288a2e6c64f0b9a4a7477845cd8c9e317c66085cd075e1e6c51789bb0dea46a62cd91a8a53b33bc94dd1f518ca3c1475691b8a3eb166c2e791f50f3d4a66677926716a948ce1019232a52f142c8af5291860e4a360ec83c4a517155c8ae527f964233bc593503380aa194434186910a8e49fc213827d2066369c1e68029003204c4851864f241e4a2c660520fa41e2832945c64f23aa491c6388c651472155c2f481131e4d42de1fd90b6a4ff369c1ec801f224a021c1df830d060e4a542dd83c1035a403c2948680a4f7193c752835123a949e616d800aa42b11d4340866d0a513bc692383af18ff33bc5134c5f8bba17a462f4b598bba17a4622489d87b200a432886830cda1424778833702851a362ee85e916b1015613e842723d22274219847f0c721a342a38453089e1854185805518fe485490bc64f23aa0ebc90b5261895a2d5a8fac6cf1e0b127c4364c7f963a2c8459484ad893e21b428d8f0480ab0c2c15780cd017a077423f80c9050e09f404384270b42015425690a2936f12d4271840b0af912b632792790d0631fc4db83370cde12b432250a3a14647d202ac6830cda04b403a8055005a0cfc913c4ab0c89428e5918b21164a155c1f285e9214518e623f80cd017a47a431c914f83ae164231cc61506161a0c3a191e9224a09f4213927b0c7249825fec49f229e22ba31cc64f24f2489c19f83a1020649fc28586390a3614045fe527f829a49fa930c27d24c14a2652b837d1601498619f83a1029a4982940c86d229f453c25a527b82c2322265dc59b19761692626c55b189947c61f28ca90f7d3c1632c927a9a57014c1f9489da3d24a047d982b10e760abc1858311056222743278da70052006409883cd07b2007c1438285224a09f42138f7b24f2) (q (ReplayFast.packedGroup 6 0x1de48058bce988b109c0ee809b188931be892842708720f6495a8b57166a2d4424f8a01256609f42858c6f23914ad649b851b1646127c58d92b387ce12d43ac86ad0d721b047c2844b11a2080c044827d058d4ac63e991430dea4abe1a986210b4d4a7e3b48f049ef732cc7bd926aa14709f48515263862a498a6a0c615062a2a1263ec615062a0a141048a48946b0dfc5234175810e151c0ba8e27019e03343179145073e0584013828c90df0a341cf417382d221bc0ee8173075e044c51a85470b1a142c3268d40946b0ebc089864d084e4a7c08585e9146a109c63e8ae6a53f193421387cd0d5635c463e8c589dcb3c145754a6b8c9a40cc62e4a3584160f94516488f81d20272437d26b0872033c015802910de0a340668169253521be21c802924d611fc0668173075e044c0b4864d224a109c5b1929b04fa47cc4378a6b113a223c51a850f18a529ae8f98c0a90df109c1d7816924d611fc5b184390052033494d827d23e6497c185837f14d505d66d380190a8e1cec772809c82e705a4213817303ba05d48a483b110de35c454b49b7936e4c520b9c169010e49ac21c80cf019a11fc014801902c204c40b98b63228905ce0b4926b017a10e400c809f079a00a4066842702e62c8a437c3b10f3e21bc367850b253e49f62a3858ca147053419383a482eb05a40ba90a303ba49f41d88a94a4fb05d4851864d084e49f2851c16924d610e406780cd08fe00ac0148b63051a4a6a0bac1690c9a2c8c0ba81dd0dd6428a94fcf05152505d60b4842724d610e405e80cd005200641e6809f026205ce0b9827d253505ce46891f30f3e1b3c4578b1b02e605d41f38e74a53705841d1527d8fa61f343ab876924f94a0e6b88f05169949f60b4849f1e0a2d2c2a3858d0a163a9425b527189c239fa936c79b0dea336a934c59b0c962a3c59583b11095479e13e88d09d830c9c1cf4a2d822628b42d548d991b21e2a65ec3370bda19bc283836e854f0f9c3cd879f0dea1b247c282a70895224e760859b11260f9c8f389e3197a35c2449c64d0ba2276c1d888929d8319345a98ec113c1479e1d88e9a914b174c54a859b23ce229291cc5590d35483e337836ea3d71f1435d85aea3c316742f4923ca3bf147c61b49b7a60a1862366c6d10d9a1b2c331849d0ab226da8ecc0cb03ad34ee3268d3aa3ab166c2d38a310f061aac6b851cfa29a17b28dac3150c2945b63378d98a2cf193428e921ea29b141c8d651498c9a428e93287d2a01f112c6a285a89f671ab46dd4ec187623a52757c04b0149212e42587d2943b35c450e4ea1865208aa74fc63708e923364ed89e11d36276c4f083e70b3617342d282a111993a6e1f3864d0d2a1f4c8ea86c90dea112c14f8f849d33127425b4e979ae22bd2614cc291d2b19fc3608d70996702f46594d998b6e11d26bec20b050935c62ce85e90b9134f62cd8d568dd70ec4545420d8dd60832660c3ad157932ee37a8f849967033c23f925f22ce1842644c04b013d31a65f98c69163931fe2cd8dae98e335f41a94a6f84060824161830b14dd28b63c5878d0dbe1b2c516835294d30dfc5344c6fa36a13fa516c6230975289e2d28a05a1c636aa46cc6cb097923366a2844a91272cbc59888558bd2042a425c6f51b5d1cb62468d708d870c2c30c4647996612f231cc49d1a7917e61f38dee8b9b276c4f083e71975114e83c906f08164192227c6c30cf9077602a81dd08a60b14163830b073e0e8c19e91d90445077602a81dc871b45344574343829a0e8a158d1491e090a162cd924c83bb1a0c0aec6910c5e0e7a085c59b1d5d015608591cf00aa042c2138a0480ab042c02a827d084e31bc6cc88cc8217042c02a827d084e07740ae838d1981077602a810b23d2220c8e9872c82bb193c0ae91d518e223620aec3af074e212a085c10b02ba151c644410b82ba4494143828500aa109c8ec810b03ba17e42a386830e860a1c142827d21b2191c313858d0a160ac45138a2d18fe2152158c89322da22320eec15d0d0a151c14285910c7206b4760416f82263202085c3d90216444c6d3415d82ba0ac432881dd224a01540b78e2682bb0774892805502de18e40ae8da7012e49b20b7c07b00f2114c2278e991d36102c74b415d83ba057431c8da70052006409886830e86109c0b78da707b21a14892827d010e109c0dd900f250647aa0eec15d084e077490742b184fa109c1a141dda3b2477c0ae81dd00aa09f4158844f0b9a00a46d3847f00f6109c8519271119a28348f945cd82ba077402a807b02c2033493442b18c72369c1e6846305623eca0aec27d084e47a41a1815d00aa01e403d91e9050a17e4341874308a63a8474f807b00f21a6474a415d82ba02e491c415d884e09f48f4834323c205742e651e1a3c2058293dc615061616f2924c087219e133426783cd023a00b2923c5e9216d46f6043802d025246f2920c51f133544be2bf912f0ced07760d681dd2473058405e91db8052369a8ecc015003205840668da698e7152c1f58c72a3af1e6c37a8dbaa39b19243258b5691231924327889091bb03340a1405580aa153c04d88dd2399473e04d854f239b322c652917b0326341c09782c9002e0b841494ca5804e00a414980cf1b4d322e06580cd194931161c78b209413006411148dd80aa109c46e8a05988a28145f88a0917d9) (ReplayFast.packedGroup 6 0x3c213926b0872033c23f802b0dca0a341c7871918861b9456e83ad0c9e1a4a38cc47f0dca109c2f6838f0dd70dec3278b871afa2a7a373c55706910e3e3728b3b24d227744618b390aae0e3a372c5d316c51b5e00789688d27042c33ec5e9188d17368988daa8b3f23546b8455f87c6289a1c7cb3d069335c48d1855c85630f945e741759b161e2a0aec6eb13b104561d783ad138d003e007811502ea174421c8019005249ac34785d3019e00ac14680cd2386109c0ae83ad025e4a6c0c9814d0c9a0e3a0aec427001e1a3c2e991c30ba249ac06780cd087200a400c802b022a05d42c6850b051a021c0ae82b106910a861d789ce82bb057457641758ba249ac21c85d3019e00ac14684270ba605d415088c311250f1e1d686948693193494d812f032605341a483ad071f1a5436788ae86932ff41f38aba8563230c153c161228905ce1d681178416444208ac00f0ba210e4935847f02e6174c067802b051a109c08a864d022e166c65e82a714de127c0ae8aa715ce0ca433282b0854f19346be8348822f045c24f815d15da31641d683e10a3234ea150c15d152d05d60ae8b2482e7109c00785d3238617449358439079a00640158225019e0a340b9864d02ea17b4150849f0cfa3b9478283ad1d363082150c59b0c9a196424f903323920eb474d90e706522dea0bacc6f14d505ce0b9817516a22cd454d8a010aae0f9c74d829d1fc905d60ba9033165a0f9c74d82a711a20a741508eb082eb40cc5494173a4c22d2a0aac48d2131003e00781730d06109c0aa81751ef600fc461926b0872033c066925f005600a418a828d02c226f41d2863722a6142c1c7859b0b4e1e0c35585cd14390e3e0ae8a3682eb19440ba838d084e0e3c1e389b70c210f1e2cd85b7137a47542d3929f0f050e3e32689e1145e31ec4e6438d8d0643b20bac64d084e49ac21c80cf08fe32cc0158019044a0a3408a81750b3635f41a483e70b4a1e0c3c586ab0d9235c4223848d15cd0d260ae8ace82eb045c0ae8d4115da3164102848d0aae3fca0aec49f0c9a16743308d711d821e6a0aac00f0ca205cc2138e2702ba49ac21c80cd08fe00a45b181550a924a6c13e9267142505762a781dc82ab109c935847f16c605542cd815d07ce16943c1878b0d561b246b88447091a30020aec15d1e0a2f7a0aed2650ed905565ff8f050ede1b046b88c06822f307c61185570cc21a4c3ef855c822b044408a87831b7d04563b486ab250504465a58b2f16a6155c24685e9218100fe4618174801f0e3c0b9803f0222003c2a385910b1a142c3268115022e074c5648d7d134d045e4e98d7d1475045632684270cb236ac3df811503a61a4c4b8411582ea271c6be8a12801f109c9358439019e03340158029078e0a340078115118628844e98a6f147504563418a190a920572007c00f11864a6a007c389001e142c2c68549253504461c78173084e04442a385910b1a142c08b811513cd045e3418dab0f7e1a443b5862f1465044601f838f02e6109c9358439017a00a400c80a10222279c6dc811583a62ca2088c1110a921634097850b032636ac0a6838c822323344e0403f871e05cc01f8055084e49ac21c80cd08fe497c01483c706162d8c088849f18162f9c50c8c050a923232088c389001e142c2c68549253609f490b8a12801f127c32c864d243e36ac95587bf0f7a1db43aa87190a7622bc25b855f022a04441a481550f621b9c2cf859b116a003a01fc38f02e60154213926b0872033401481170a921634285803f16ae2cd42e6c49f1809045e94d827d0b9900fe24f83891b561efc3aa876b096e12d429d88af01ee00fc2af81550dca1b5c08b405580aa077468a809b079a34ac16346938b3a127c326876b0f321ec445790a3237118a63f2855d8bd2198434d44ad893e34ea1c7c1730c9a109c1c7855d095a28d4535859b093e19f4782853b115e3b940a683ad1eae042c3e68b9d0d260ca4314467d8b361dbc36786c10d2a23441d6827d0bda2aa419486650cf929ae57883ad14d528d6326842718de40cc51a8d7d1396153c7138627239e47261bd8aa2946b49ac92f83151afa28d27d9c3e7195131be3268c6f15ca0eb43e68769115e05347ab9224895b193421384ad16ae2d44500859b093e3c1413e876d0bda2c243328ec19d821c02256d125084e3ecc25691492066277c549862d0a9e389c313900b0a16144427f8b42a067127c2cd86590c9a3c143b6876f0e021b041938cf111a1402e2cd8dab0f7e1e143cc85a7053a2342256c427095a2d2a7d9c42724d610e4067925f00560c5414685ed095a4a226bec3ad1af930161f38bcf9f661d6425a455d871e05cc32684270aba2f3c5648c0518f70eb48194bcf979e31bc5918ac0988b0d1c8734bcf8c9a31145ff4b23875a45222aeca8b16462ca444188811642196478285570a361dbc367876b0d821f943bc88d10aba45ac2bf857d04fe038c7944a6f875a3a6a1c7c38f061e497c9358a6983ba0154435438f979e29bc1c78c05084e077402a809b058e080c6058f05241a1db21c7c38f03ba0154435830b14d10e3e21381dd01360e3a537c42718f630146058f050eda1dbc37a86c111a209f45f38a6f1f0931ee637849f17fe2f7c28e92b298df1934622cc7b20652f3e2138c6f03ba31145a8849f1e0a155c3b6876b0eae)))) (q (q (ReplayFast.packedGroup 6 0x10b428c83e1091a12d422386b98d721d62860c18f032603a405050a38bba180a17cc01705f1351e24f8d46946728cc5945099a24a13fa819c33d073d402e28f851d16713f961bf89009f5b268428c898e9f57301c4974c51817e29ba61ec49d1a7530b6616851923b930b6616851d18a130b6616851718793dee04183a080db0b6c0364c518a1e3142782c37b12293b067ab81591d2f05141b64ddb8b3a176c2e54d8b8bba199489a4d87866235c609283589a83144c49a4d2b8bba155c8604ce3885a21b2659c9370a2a24d264ac3a1074602146144c8d810602141d14c7d816a02fc0ef87b298f7056c1d04c6f8a2e26422bbd2f715c515d62ba907b0af63eb22bac5770aea3ea261fcfab20f215e48404c29867a0cfc0164c23810602040c94c2192860de44804c0b83be064246ed12524d623742844c07943a25d22a0c7cd0ed24bdc2a0842d17b930160c7819301d2077a5f5c2e105192f8e3e6876921a92f862ee8dda97bf0dec4a54b9d885a33ba5bdc05924052d8e2ce85e919e52d3630e85cb0a7a0d0e13e83429687073c1e14b318946148c2664adf8bc6180a567c483011529be065914490db1f343b4867f0d8214fc436814d0c3e173c13e83a294d7156c34d4a478bda19c48a64a2b8a3e487a4dec49f250123561fd8f7c91870f3421c48b58f9a19842f1855919c51cb6251872c8dcf0b4c8cd46e582861422342d0992156103c72b459f8ba21d0a150c5d31c4d0446181827280ab1a0c4de400f801e015408881558a8a149c2c6411180aa003c892889d24d610e405e847f005600641ec83cd0e5a1a14347854d0c22027c2db822308fe109c088815508fe109c45a82a10dca0b1c13e91f3075e28542cf8a0e854311fc3258d7d084e32cc37382a118f922d645a88c3075e0b1c13e91f28223044451585570692193c6118a3718a623361d78d868d0b003c02a889d24d610e41ec83cd08fe194c71385d3224a1cb4213868511aa055646685570692055459848d591aa1b9c2ab8a31159e05561f181549463192c6be48d58c9623546be8ae691ab192c2f4810b075a2352342c6850c9e28ac2ab834918462bb462983ad1b0d28ae625924718b128961d6820b10a923562cf8ade919b2d342cf8b429187192c45a83af1afa042c2f48ae6916b28ac2cf8a308d0b2d2c5a98685168922261058209148d1cb62918a248d0b15641a44055801e194c34180870d0a01542a28591113a49ac21c80cf005600a400c83d9079a23348de405580aa109c3968b510aae0d245ad472d801e1cb444485d30ca622962a68e2691132294935847f0e5a1b9432784390052033402a8427253609f444491f3184e317446a855711851cb64528055001e22d421c83d9079a1534269926b019e033405e8087084e1cb4535854d003202840ef8191029a193c51987cd0ed219fc36087d30b3630a474b820b03ba188c86a4a6ba28a29a60bf83c0916b229445a4a35875a274a519c3ad15911cb662e86e718cd1c66024838f81d60272153c55b0aae314202ac8a508720f6400c802b0e5a1a140078653084e0e3c153854d2492389c28589390c921c6402a42a7a4d6033c21c847f0dca00a40668087054d0e3e4528439079a0f6493580cf001e194c3418087071e1cb42138b250692155c590472d801e1cb444e8439005649ac067847f0dca0a342f686e50c9228cc1bd8d7d122928ce1bd894c939b0ebc1d689cc943b0dec4a1438f8a8a16441c788cd89a605fc34885d322891cb64528439003200ac4668685001e109c4b78a1d0a9a4924285872d243a166c3c28daf17c528763968a149433147c2d38a01a1c619da4ecc62303b926f619b8d2c919b19242138169075e23342cd88a524d610e4066802911ab4a6c13e8c94919b05a400788a524d610e4466838f819a15141c748cd82d20334014929b04fa0ebc324842717fe2f842ab8c951187187c87548b5887200ac93580cf051a00a4066929a914b003c44ec6530ba2152c71348558fa607768a186f506a607742d4459f8cc6166c2f48d7107f61e6c37e85ae80ab174c4528a9707be01542cf472d8c9217a4396834b02151cb69368d708daf0f8c80745438c92487a1c7c0bd229d07761ef810f09a5015628584cc807f014c02784d2801f01541c7803f001e077436b85d124c6109c3754055871e174402a41dd801e00fc1c785d10ca20e344ee81dd151e0ec459d8b3d0c96109c42a438f807e003c21385430e5a0e3a449c5b7062a09d2396d26b08fe1b94213872d0c2e0c54375472da4d611fc37284270b6e1bae32786eb1ae21e6c36086f50cfe0eb444946eb8c9e30fc6be8ad88d2717a46b891a31a51150e93580cf007e033421c91250052003c04384270d2645140a6889d0dd6330432786950d9e150c5f446eb967a2cdc2ad83488d27033432884270ba6389c1c7864f0d261524506929b04fa49ca349cbdb17de2fb43968bea871f2cec5958b3d1ae20f8c8eb403f8dae003c1c7803f0c9e47a43498c431afa2b72349c5d10d2611fc6d380290bfa032c174839f074618bc1c681608d2717448f4800f0c2a0c1434986ea91272b5c8d48a448d270cdc2f68f57051a141c013802b1b4e03340b0838d0c4e0dba01fc38f0ba21b5c0078427246e2d0459d8693007e2a3c59c851f0e33402c90f46938ba20c3c534438f8dae) (q (ReplayFast.packedGroup 6 0x254c8a78983069226b2641c3e711b23e1260ec5ed0a0e473c3388ec08b9717748a791a30b95305600789a685334a0437542858c960a6435887cd050a1e943558605052e4b1a14ec21b06b50a6614c87a50f0a1e646b9829d258d2cae8eb92c6914b192c2cd90e9075a15dc55488a50ed92c9e007898e963b192c65d46eb8cee438c6b945c3801e26821a4c5d107190ad66ce87a2801f0ad4007899a856b003c15a800f069225b215ac921056a24dc2a0c20b24cd0d0e325924c856b0eb449b42a38a4610ea007c54105460ad41a4800f197a1a0c29a85c30c9e1ac43ef86830aae338c375834312fa17742a7859f13491bae5c38c15229e153c2cf8c408b87155c3754541856a003c65e85410b36192c34192170f9a1da458e8ce3164e127c6a3814d0b8625445348944964f166c94d854f0b3e26322a0c64b05460ad41a4800f0d06485c58e8ce31a7a0f942a045c38cca4a8c8734541967e29a459542b5997a003c59385411272193c8df85570d0621b43588ce30fbe1a6c2ee85c3056a30745348c54964f003c5934b4d89360772593c64b0d06166c58e8ce310da0ad44cb8a6912f12296194866b0e011a360a6818e801f0a8c65e8683001e0d243468557114a1bae58186eb16aa29a459391548dd719942ee8ce08d1b003c3368cbd0d1a320c5a68b271b320eb490e859b253610b43754b4d997a19442eb8e270a9a2d32641c68d001e32f4341854f0b3e14d45a6c557075a4acc56d84931b152cc628c8c828d1b0a8c0078349197a1a3459392b312652c9e336854d0946148c59884cf00a20fc408e83cb0e5a06dc2824b258d8e1e2a346c2a3001e0d24341854f0b3e155c65e85350d1a2c9c592926d151d2c9e9598b3e964b2c9495a8afc964b17748a787e30d660a62007c00f0a8224e4452c3ad1245003e15185670a823c9c59283ad114a003c59382091b0223e2593c5571b02087c5a68fee914b19442eb88a524312c9665e8b25164e360447d820712252c962ab8b25001e360410f8fef085a24c2793c5410ace1a0c2a7859f197a4a0c341854f0b3e486459283ad0be6249c2ab85dd1fee0d347938123044a0cf4944c1f1073d486665e921925070d2c593c68d164e155c34d87df0f324b1c14e8912a433155c59283ad124e17742f98ff7069a3c9c683804f0e712c962ab8cbd164e1a3459250cb8bba2c9634d8a6fa4aa35ca286c50d0bf129a62a7859e8a830a8c1a4c331232a29a41ac42a392de0a8c53785410c960d24671921725062f6a1a4c2a314de4a248658557085a0d2459250cb95760eb458d42b58f9a1da433192f724320ad22a0c5570a82432c21683491589432e3258ce30c960eb458f859b085a198c25090cb0eda1dbc38086c1064e33c42e745418c962aec5ee8b1b0b36198c25083ad0a82439c90cc14d25451b8610586e0a42f192c2a68b3107be34f274dc42d1d35470e131847494df0a8c198859b12ce10b48e183311ef625a42a6812514de053429f876f0d82485c2e751c38a32479a676c61d0a792d36216891a85470a8c4b743438aae193435883430fbe33b2151c6830a9e167c1518972963b192c35887cd0fbe1da435583a38aae166c2ee8b4d0d350a8e1d182a318fa155c0638bf716390d0e3e687690d56351c1a185ca99e70f7c8884b1d8a9e177458e85231662324409183e9185233ca151c55723850a662cd860505320a8c90c92c6a3870cc42ee8cf399e64a625fbc5dd25690e8e341854f0b3e470c60491c3074605342ab92cf17ed470e1d1814d0d06153c2cf91c30aae2afc9678ac6a3870e8c0a686830a9e167c4b985570c96470c35887cd0fbe1da429e861d2595470e341854f0b3e25cc2ab83ad23864b3c58f51c38662155c96791c306b204945f452cf8cc64bdc36787e52597177434d50e9a1d24bda8dfc6630cca2e3a8a2c64b1a7930162ee92c6964f198c3328afe87470e8419883370a9e31f419e8b270746451428382e10176032c0ef8191237e3012695c24504e52c9e1d0833118fa159c341854f0b3e0e8c8a282e9164e124c6954c05a55209cc6104a6f94de301291dd23b258f166c2e552c3840e23ea960c2a30c094afe1f290fca57b232430352bb87ca12b2936c49f24da2a52641c49319054ade0768194a56b124c6d2929ca56714645e7c3e5093e2f3a6a8c67f0b363542955c22f0b61470e24f853d0eda1d5c8e1850d12d5470e24f91c2a53f12ec6e08dbaa2ab2cec8aa8b2ea537192c56583ad04164932944c3ad123132ee65d87d2a50743ac4b35281840610c28f3c42d07ce43f45fe8759029a1b048f383a4a4e70f441f8526d8a320ac258ecbed163a28c455e52698f72022a933c64b0509499687e92639b8216aa930c5030a0a12042b6509387c2425c84984411da9111e2478446a48f02f42b7523786fa250a912c107028d46f68de857ca43b43ac48d521784fa2d92906c47d24d5480e2548644a3e7127c198851b23e61db46a3814d232947ce3ab91c2a3bb109c1ef8458a387470c25b51d58ed214f28e4c5131309321628c8c852259470e0878358a2ab0f84246851922aa43f26c5cd8b153d46f636887aca3730f8469d46298d9e18a28d4c5e30c0933ce3d287a30f32434434d861b19e5453e2ee86650d3545361f0912c9a232b7c688916ea2631f1435d85b097d707c45f550eb893e) (ReplayFast.packedGroup 6 0x6dc27f422b84560cdc554422b98f62f8c1158aa90b36003c2a48c1d094613341ef8a26983b003c2a48dab0f7e1e146dd83df099a18d460e4a1d943a24ba63dc00f045614846498aa997c619cc5548faa8b9f09f42e74be3955231ec5f18637066e3a6a5f1c22b0ca6003c760834918f62aa43258f6d1d4e28cc77290ef074205345f14f6d9e0a003a793c5490d213b0676089ad169a24a2782c5490b293b960bf83a09d8331ec6898ea7801e08ac2a48c7b074216540bf8d9d997e43ba5f1c49b17c6260a63dcea7066e31ec115800f0a42367262bc6630cc2315a2e7c4270b9d3ab657a820b16b53a9e115800f0a4e2aa43144e9ba2a618a2689c63722a52fce568820b16692f3e1e584048b93166c2e44b0984f21c5413a4aa99b0e08ae5ee822a94470f9c92b90fc845708ac5118968912b33c496345338f36448a1d1c5dd1a2636aa142cb4d131908ae14283270c5e0cc419b8ea704560d2429983a3112a192c2cd849f07ca49946c7820b0cca2aa244ac64b166a2c241f3859b093e19946c743a3801e074c2a48add18362d04105859b085a0f8c44a900f021e0e8a299c62f06920cdc198864b14662fcc299859b093e2f3c7508aa88a6728cc2994bcf841649941f38be684570a14753822a8a672cd474d8a9a84570cdc1988327179e192c56e8b41171a31241d6859b0456177432586b102161f7c299914e9d4f003c6c1800f190e2f3c19b83311a1e2af26c5c5db2479343e4998be916d230562508c1498a3175c3484285850a22946284c718f0a4a72628cbcf131d22966c1800e850b0a144524c35875a4aea60ac66b1b1522964528bdd990e003a452c3a1029a22944c291e717b922962ad84a118e225a2142cf7b001e1524687828503a622942e88591182215c4064847d090a117c00785d10c2a0c542a481d30b22304404a85bd220930460ac8c50914b305445282b118692d268ea87cc914b198c45285418bba26b2142c2850d0617447308a3318222d242a08ae2982328cc325853e850b30442ee82850cc62292142c28515c536761d0839f02b2141c74b4d0f801e1524341859f1a1d1d9635d87649b17166c325820b0652493a687cbcf074205346c5898c914b156c687869b029a1f7c45283a49b171774687828515a5343e331855b0942343c34d4d3d817a15c2671c49d056131c629e876d0eae4afa60ac49f094230d2603c5db050921562a684ce85333ab486a400f801e266c007885505320cdc19889d890ab21545238c9310ab215414c800f13b121566b88855148e0a640078c0713b325341bd893890ab31ec42a800f0532301c2ab864912720dec5528b8f075a2762603c00f053247cc4c443a38112065214ccc15001f0e8c0078299066224da1d1c3a3001e0a6419b8bde912b082c1d68c710b55003e1d1851f001e22541d14a25a2662a6246ed20d11b9003e14c8337001e301c198892e8b87192c51243a3801e24a4007864b05320c9c198859b0746190c49f854d144914fe2ad89d88533338c52385c305322f7c29f4ce38b8614fc14c8bdf192717b42838c7b1d81170e14c85c2983b31ec1cf83a10a0e056475349d989421a5436789d88a7f14fc14c89368a7f14fc14c8c93183a24841ac83a102fe32ec4848da3169a267a65dc37d1295324e14c896c8a7f0a64007853f16a12e5602983f1164f00ac11044e5a592139229fcd7107450a6629f851f0531188e311853c90db043c59345778c960eb490f4299853214fc0078577172a21b45238f0490db155c32583ad1eda21b25caca47180d21b62ab86590c96082c1d686b10d0e21b43ef86dd0d360ef42e28ce28aef31ec2bb88551e0915de2cd86590aed0a6629f851f05312d362ee828494331efc3b589d9a4fe14f2452c27d0f324b1a14cc2990a7e22562ab8dab0f8e1b4496e857e90ab17b42838ec085330a644974135826a0db23cfc2d111291dbe2cc916f21c6169a2bbc20b143114fe14c800f074615dc52384a30a9a192c2ab876f0742053429f820b075a1f4c34a86cf13b214f229fcaa90b3633c42ab85cb15ee2274568842d192614fa3b7c3a1029a33c42cd8b090aae172c65d8b5d0f3e22743678b35085a14fa314cc07127d15de1d1854d001e0a64325876f0bda3d5c283814d235a18d42ab8629114a1b3c2bb853d04160eb430f862310a922963f28695075a157457a46298aae2d245ad862925ed1dbe1d1854d001e0a6432583a1029a1dbc4528b9515c6166c194866504160eb43e98b4d21cd1dbe2ab8b4925ee1dbc1cf86c104fa32ee584859b0b9e172c2168cbb16b9229625088a49977227459a49d98c3e2762593c3df09a90a666b882988f37084c10d802c8a770e840bf835885330e8c28f865905310e8e00789a7001e0e8c5758cbb16a2082c1d68d1b164d0e8e65d800f164e192c29d8a9b0b3634f431783371552127c591876d0f361f8477283a3085a2bdc1a48ad09a7b003c1d0814d1a8e1dbc3608b6315e92c8e19486650e0114ee5938cbb1a7a0cdc31783271646003c3258b090b36199424f85570e021db43cd87e10a760e8c2168b5d06922cd269ecb2719762c8c00783a1029a351c3b786c116c62d6a671c2ef055132ee65d85c299c317442314cbb997630761988c7b183932ee0078b27066219542ab843104060e840a68d470eda1b3c37a87e51f0a))) (q (ReplayFast.packedGroup 6 0x9c09452fb804a0fc297cc1fd05154bd6821826a820f041c0a552ef811a24a2975c01525d54bb61bd893c9d2701f403d8e92a3330b4c8cc8cfc8277079c14b813aa5d700a41f852e983364d4c8d5501380fa0b3414b919a9e670d847994ffb9ff61714809500986ca402261fc557126d15d62ba8c3ea5cf07dc173823ca40303ec9008142a2ab040c8aa52e5869e05dc47152e3808604ba970c0ed03bd1e060a4814701721e0296fc21f02a617ae197804f06b10026004800d0bd54b6e23c846d0af94b669548272a5af174c16152d381f6051a5b3cb6706f62c6a967c05304493a7e74f9122a49b192c8b4861b24994b2e09287cea53b080c3d050998c8618dc2814fc18bba31c46b94ee98bc6236c66d48c9891e0f8c3b1c603119216921c1c36123061d8c1c14d518c6e448a697c3e50a3a325650085aa912f335c1b087929123225c2d7479f88d606ac3cf47cb84520dba36dc6bb0fc50ee60d583b90db51e4e91a925519b51dde21482748db70394235919a8dab166c35686c1253a169a34fd10b213113963258d5089bf018464a81030059057e0d6815e86eb45cc12041198db61b5408c42278eaa1d02054c5d10f25000605480010ce614ba054c2271059000606480c50ade20b400080a9044f4b4c42140a9904a018403280630a2a4b2c1ba90af20523dcc774916b015107ae06980310e49000641292cf018e0324062856f1086006c00892d70ffe031c448801b002204a4331882d0a2a018c81480611ee6019485784df09ca0dd40f5819b06fe4bac000822683d7198c416851500c640a40308f7300ca42bc26f84e506ea3f040bf81871f3a3b8406985150cc634bc2bf846f0eee43440f5869f06fe1f2a96bc16902514b262ac882ca2d716b486944e5a59245ac1b284e4a0130d8c80452d5905a4b4e96580c6a5a3103c84d52cf905a4b2e2ac8824a593018c0308f4586c60d847a252bf822612f27c8c6711f214ace66a85b2a5471e143cc8cdb253b4b1c101827d0585184e2e9830f0c254a0617783be99af198466b4cfd85a633f2519c66d2501057604d8a32822b04540ae51cd8c9e473294dc0fb1a191176325915c88b71174347845aa3070d848c152998336435294bc64b0d614a0e18682ff01a144ae028912b02554a06292843aa4ff085c891526d866a0d6292ec3ab0d61495e10b84308fb71f6c6d5525185920b1c17f8292a49f24cc1bf8904a2af155c8ab4c0b8106020460544618102021c230523d9b863972913c13f0a0a487e0ab85029ebb0cec7ae521d81ce028290cc1d31b45485e28f8830a4071904319837098af196462b51f383a621d28f3c49f0975475e05d925ca3ab06b48bd4d07832a064407e8d06a393014409751bf89520f728d6c6712405439e7fa8e5d049a40aa7f2cfe512e940be2ac91629fb348dc4804fd382fe4652154c28105511a4e21686929edb3db401e4ec59e56185a605c0b5017e302a75fc08721cd3ace759902f1d8a0a7c7ec4eb39d660a5c1528ebe9d673acc14d8fd2a3470b841474d598b3a17a46ac5155836605128a7c0cb25f5452e0f88290a1d306cc0818142a1cf0f340164ab1875a0e9c55850d581ea04e282bc4d31fef190c1ac4d3d817234f27f2cfe5125d055e2409118821b055c0c781af02193fbe19787118e220db27c2ce2520a6103c82b4f6da4be49aa74dc3cb1dc9297674d8a5c98df147c6374f5d8ce2489a782c11b00593b96199833500590cee19c833a9d8313e4753c4ef0c890cee19d802c9d4317f430b4e9b876629926f4c2eb047d36765dc83b316e92f5e2f48bd6895719c4255833b0c893626250855b22c104762a690cf005a04742674d298d4234a42ab8c609afb026c6c44d718c860dba687c517126933062ad89349823155c2ad899097f714648e44b69975a0ecc5b44ae39a3a308447d4a478cde291a564c5490e852afe07f81010c89291e19d836e9467153c3ee489583be063229fc0fd03210cf64b4850f12d50a1619e851112d506061158181001e072e2a4850b22950606115850b001e15240e58337050a17442ca81810b190a1611581cb050a291c29f8a33112a145c55f453f8456142c0e58a47066e192c5648ae322be14fa44ac3371822082c6b987830d56225428b8bfa912b177444a4c118a2e2c7a571c1cb169a26b494b822a95930a140e58a33866e35c2142c22b14660a145f44a3384562b240e5453f946614fc5714ac98a16457c5238c9286932b2488141cb8456142c0078549039617441a485950b1a18bc0c0c3a10302117c564c73b0866442a0e5c1cb1592361c50e4be98a3a2472564c919039608ac142c51d050918a628b851d13090cf628b8be88397072c314822b0a16003c19e92510a9218d431b84cf1dca165219ec33d039608ac0078d830b36192c6f48a8f15a62a7c66084a11d410cf600785490456142c5648d83067a343c007433d8c860cf419f8c73099a0fa4889858d182215c2687cf051dca3672564c00f1b06072c1158d0f0c9635f4452c50f1269072e11581cb114a2b2411581cb114a2d344d641cb8a16072a649cc93131d37a6287891e9927143c4cc453b866214ea0e5c00f0a921654198800f0a92072c772835b17ba033c63dc5710b192f765568b6484572f741154c1d9eba37a42098f5897c7254c1bc8910955315248a544ff8a0a) (q (ReplayFast.packedGroup 6 0x39ac13083bd14c9003617880bb002a0034123825119fd00369ad84851cfe11e40d1805b0206399c03d82db246248bc96691a526b21d3473b85ad04661c34006835f07fa135c0a4474d85e2033c0564485890a11b473d4485a6b639cc0d181031cce01ec17880cf00521d3473b85ad22e1068e0818e67034639ca178ce730206399c178934b090a11fc9028e7ea69717f417852058a6e39e23b3d3691cf111ce27e8ace85e34dc474181031cce068c9b58e6d00b601ec16d8473259a48c48d2922f0ece135c9a58e770b5a0ff400682f08ecf48149b58e6d00b6040c733807b05b6068c23992cd234a00a43b38e770b5a0d848b882310492094c7358e7109f707146e34473820a040c23c847708e639fc73b8e7909f610ba9b9c3a105254dc698f8e7aa6d7009c11f936b26da39da9b7d3531cd14db673d838b26a14dae9b58e73027e00a4567808b1d06120490242db85b60b2c013823f25e239c41688e72a6d7009c12242db9cda0b6c739536988fe369a0fdd369194632840fc81fb09da39f40158017223202f420e8dc704d247429b4c02b08094d9e20e8e7ca6c7055c1e58e751cf633dc20b8e7ca6b34d8c6e393591cee033405c90f726cb006488c53639cf64d6473b80cd0dfd4c7e06f80e3263d4d860f882af05194d6673d93511cf602e49ac535f83fa0a4a9adc0e101ba4c7e73480e51b8d4bc61338e80a4e307bc11f5245819608fa903c54509a534163ba8e7499ff47446e3436781e20d9a64fc4131ced1bfe2b58699883239d21c5c2691d010bde1b18e6485e71a6474140e59d020bcc73b80e51ce50bce07682f31cda09a467f801923a10bce07682f31d061eac17ac01921ed0bce07692071cd6456c1238e7323064a1438b82711ce233f473d40e585ee39b4072915a852f4d4c73d413d80322b3a072c0ed240e39ac1239183250a1c5c38191170dfe49141388e7106c20b6c0f2931f1d060394737808505d204f406681ad035e49c46828e66827b0ba404280ed00be39ec9ad80d081cb4c7c07692071cd6327c14b92f105ea0bcc1c580e51abd001e002800702794d760ce8e729df7104c73d4d059df6399267fccff2231119e1e88d0483330174233807f01c6102c208935f1cea39f473f80771ce20b340cc9231250a4d720ccc197033606647328e6709e6040c0a2535d99ee39dc8938e6b26ba4d3e7a1934ea6bb091c134935ca6bf01fc740840b1cea01dc73882cd26a639a4071846900ba067c96691a526bd0b3616582cd059e39bc73681f704d208fa9afc40b1cea3a040239187224e091c1348e6b26bb39b48c18e72a6b702f49acc40b223e39d29abc0bd0056446217bd31f1d0603b4175826905ed4d567bf8e70a63f3dfc738931f1cf549c6076805f06ce034473281b124e14c7e740931f22b54d4e209840b1b8e10ac73a531fa63e4d462098dc6a69f102c73a4249849239ac73d934d9d02104c8938dc6a63f0b4c300824701ca09a41378e6d1cd616b47a59285263d4d2e27e92058d3239fa72ad2050a1138fe72a8e3f0826425a72ac40b081e39527d6cfad266314749985349a2461f3c9a3c04f025534a634e86591a5107fe1d4832d03fd4cfe2e9830b267d2c2e7df83a91615462e5b783b3176513b627a84ed0c8943b654e83b3155517d612185f504f53f3e48e88e10226244a7dfc3ad074e2aaa7bcc54f08b13c868c589549a33346478944439ef23c842218e7a9ef3111421f8e789bd3120c6f4802b01151c3e3878c669e8b011c8e84ef986160c4403a4ef79f9e096470b4db19e8a36c26a9c4130816390a07ccf9b20fa3dbc7df80f91dbd308e00b802b07e521fe18a827a90e70494611487190e621fc1d4887098471534611487d8922161242ec0810106063442e887d1aa5352e04080851a9534d669a8ef690e70e9c1d688729b97039409d4c7798ee372a779c14506e1042e325810a9dd717548764879916621e43fe4d619ac23baa751cea31ef205c477c4ddd9bba3bca7bdc3371ef532ae25185210a0922ce0428083195521f643e828111654d162e98742a6871974500ca011b7522ae231845f07be109c4555341858e03ac04f533f842e0b0a99ec3b10d61438e87185a894ff295c5a5820715251d2e029874b07e522264448ae5040a29fa99dc44d1a8a16aa99cc207151d4cde28e8932a66b0dfc484533386fe242a45fc34d069e22fa2c7c1d30b1d4cc628f8986a35f46bc2d24a29875e28a2997c1a721a93176621851918b9477e28e91dea65b24fc10589a6a33324d44768113130933160729198873b0cac140839c94df29bc66252ab8cd24aaa995c1ad23194ca618482c8a64f0bbc36a47bb8ca61eea992c2071ae54c8e325910e85530ea41545321995247fa7f4ce03082a3fa23a3c0170e8d4c761999122a6372f7c49b4f5d9eba00b295ec25904b64af42d5531980ae016402e8deaa62f1a3c0c853158a92058290ec68f05890106020921ca62740fc1e6803ca62336fc28e8a00a61b35ec2a285212617014426651479bde12748a353098c9a193c49953078a9a134a982c5e30cc244d26b8c6351ae14c0e5da83b316e133b617482928ed3155c868876919da1a6a781c54b09a93bfe2db86809de73bcc73b4ef79cfa3bdc0b68f029de73bfc0b68ef2954b4c0c581820515494c0e1048207150d4bfe3298ccca5fb) (ReplayFast.packedGroup 6 0x44f400b81288c4b166433386248c471f7c395876b0c460e6a38bc9c7075227ea179c47d05e51c4e0328e9a8c8f1934323470d9c7a110471d46f79b6e3d6a374c6e90dee29da381c017004e04aa37fc0bb23b11bde1f0877e8ddf01443c346e987ca1dfa35fc8f31316044c49d46af81d2028a353c2811bb51a8e1f3929e8d3342f484f84191cb9189e0808dac8bd7145c1fd91eb22dd179e1d58c768b3f03f40b0456f81fa06b40b0456b8092027a27ec7b9080913ee1f1859b1ab513e632a8ee5207e1912277c20b1dd1121677b82530496382223dc6270c6243ca23bc02b052111ce0138015044111c6248860288db152c2cf446b8ba243621cecee506b50e661f59114871717ac3d0413f865e448c64d821d027e00b21abc6490f510bee2ea82c885ef0cbc3d087cf077e0dbc0278d3085e70f346d342f18a8a1652175c48f1abd0ba6014801902510b9e043847d1a490b761bf893c85b744742b742cf8c6a190c1b842cd87f616d2155ce3f0832392214bcd810b790946328866f200a457c9078371077e18ac75391548467099c1df4231a6560efa0fdc5990ec507961ef8a0083530cac1d7820b073a0a04155817106a5068e140832d07660ea41cc419987522c42081c21d024e0d6a07fc5d51af90396153869a815b448c1ae80ff0092062c04f854b0255001e4a183b312a9001600380bd000a371c73d84191cea104c2b58e76800f001c9ac81031cee02b40cc84811cfe06a473280e5028906660728e7b020639dc0028dc708323412072c0ad1cf6040c73b80051b8e039473281a90345039673d81031cee00146e384f726cd02b673d80051b8e1a640818e770796040c73b91191ce603940568e6d059e4d6c0028dc700ae040c73b847b1cf2120473f84710e2639ec2418e830c0235e2056c0051b8e39ec64f8e7b015a033c11940ad9cf63a040cc80e5000a371c0039359015a39fc23582511d0607ec1698245083a0d7c0f28e7d224a39e403f86a3046109469ac8483033503960728e70849315141f64237a5be4642081c0051df6371a072c0051b8e040c73d80051b8e0394736931f046612042418e7f1d060b7420c8e750796101420e8e7d09ee0bdc7324233800a1bfc6e342319e9e39920d3c6a70d7d066e03280d1004a4462072ce7b01ca066673b800526a1039617181a71cf500368b9823e800b3a040728e69001a399402c819b1cf64c7c119824704e209a41378e711cda39ac166836504621c0c94291a5222e1a5c38b91ab03320bec002848b259908ce1198e83046e39dc3d58019230d08de9a78e7a8467071c73882511cee39ec1198e6d049208da128ce7b08da071c73882cd263e0394734800d1cca066c02c93631cfe15e40cc86f70dde1abc3748cfd00fa00141278e6f25d239b41af92e6838f03bc03a400d801a39ea0ccd35b038d00360728e6926ba4d5400682cd01ca066473b8e69263e001c9ac814509ee13f473f859308d620bc41591c08333039473481991cf2001c2058e7500be011c75f846900ba4c7c9ac8ca31942104473e91271e860514735824709f213bc80981fd1cdd00360728e69000e15e42bd800c846f39dc1198e6d269a16b47358f4b250a1c5c67e423387164d3a0f2c1ab1ce5069e740826703f608fa056ccf726cd003673e930f1cfd002629385b8800f02b473b82eb1cf60024741848526e2001c0068e6505b603cc0d38e6903363402004c0ad1cee00540f28e711cf60024123841306ae371a0d3c0ad26a639da004ce7b015a39dc0d38e6d0b5a4dc4003800d1cca0b6c004819b26dd07960568e77034e39b42d69371000e003473282db049207940044007a6e202b473b800d1cca001c0f2c19b052e39a2003c00d1cca069c7368365001a399426b82db01e6001c74184852415001e11981a71cda02b473b800d1cca016416d85ad000e48c43869285049208dc73881e51cd639ec20984fa800f001c73f801b00424d6403f8e7908fa0bc2119c0071cfe4d640678570834f001c73f825105ce39bc03e82db05c639c49ad800d1cca016473981a70dd21bbc06780f326b208cc7348d01034e135c93b8568846709440068e65019e001c73f80ad1cee08cc26b84dd1a4239f2119c25105c639c49ad800d1cca39cc0d382e71cde01f423941039df639da003c0071cda009c1748e73015a39dc079800d1cca040c0d484e105b649d424282f2800f08cc0568e7708ee3a0c2d6800d1cca06a427082db01e64dc4003927488ef11dc242c02900fe1d9a23bd371001a39940d480ad1cee1384239c2db01e6340217bc1a90015002639f800907f90bc669e80d085d711a473d42e9a6b639c417192f1047d09460568e77004e4db411f40ad815a040c7394233801a0d9473240ad815a120473f800d1cca11940d48e7b263e03cc16d847b1cf201fc90541a39cfe13c49b3410385ee003601481031cce003474181a31cee11cc73f93692409068e178800d1d060b9473882eb1cda093c73982e91cde179c178800d1d060bac736805b0206399c1728e7126b6068c067807b05b600a4942923108de08ca006c2f1001a39c41708e6f019e00a42e282339b4e39e2006c00d0e9a39da006c1031cce068c03d800d1b8e015c23b825b198a39ea006c1031cce0bc40068e6d1ce60b9c7378397020a0e9405d80150f2e03949ad82ef0276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafc8a986370d02457c40591931f6d202e40982bf06b20f1413691830d1e151480447e990ae3ccc79a42bf90261fa446580b71142194c2a6880b03a61a44662812521b20afc1ae480b905a210c8ce881322b20c5417788411016147c30392a70f4d2286450853100ca017c80148a18fd2321c40947e9908645644098cc511423e44402865f233a0c1c3fc87e90762019402f9095040609b441a8d2f103e468441685210e0d468628f924ca12b45644098cc511423e44402865f233a0c54420806500c2006c008835d224604ac31b90251956154c899882c998b425442148a180c601841b688430fd2468445087c1233a204c8ac83070ff219246625159a2b21fc28d2c547191d289e2cc8a26a343145c412519d877e204a84ad09500c601841b68804a12b0dec3ff50039ece0aaa7c6c06500be3e3478d8f13081e3792712d09500c6017c80182531c494566421806300c20db48ac5197824a31ac32184cea29f232c008801d229e41dc11048a1914219da8c1c8131196004400e9183191d3f3612c82531f99460e1e282bb044145ce46580110d220aec3e8502580ca0184812517187562d228acc37d100945462e88c8ea29f004400e8222a12b018c02f825b2129445e0c48be48bf7232c0328063003e00443288d83222e11ac1f8883510320f8c7e385fb2029449e1408b2a8de30f942cc86f0a22f204c05b8063062a16dc58450f38c8643ba86fc125260d3d4e2f4923a9c73049474744dd89ba3d4a17dc09b05f53276032806300c238e464e50d9824a3fdc98346398c9a18e2863c599093a199c1f291aea14b16641fd85a519aa3df2804c8cb00360044564812a9e9b40247a65095849e38426fec24f1bf941de2e98c8e9e8f0d8c1b08f46a07715142c64f4b9e96404279fd0091e9a0d8479f4fff89ba3d424f0c64b245927364e68a95076227827c5c7830f1a49bc36e86df03513e064e883af1531228632e865f11413d761f1933a9aa7354c72c92d121593cbe02987d0872f3e2c1b28f2e87230e441cb85431e0315048434e4d9ffe094c70e4c9587c632526a9cf811aa63932755c3b122213a8e1d78f5c849b16641264e8f8a9a135253fd08720ee171481d4889911229fa6b0ce8f1ac105c6751817102da3c02751c00502d63aaa747cea302ee05ac747508981da0f12154c6dd05512abe1d38aaea103071402283c49ed7427c858840b21793d7695f81131ac9098613092a096f701ec5bd4e8b86c641ca6dbc64b0c9a310a685c3e71a1513868d68f5c89bb137427084db20dd137683884dd210103de28d89ee807300e407b46f79b6e1bdc74584451ed5410612c9150836316540d8858c849b1ab435b86bb0b52108412685b2a027080c3c94b1b96360ebc505444787c6111a6eec3fb1bb93d6e10b835c857f0afc0ca4f558b3208242d4485786ca215a7a7d0a52082171484a423da3a202ec11e4f4b86ca3d524e2c3a713893d0e1bd89328ee323d4089893c836706bc1e0914e81ef03dc0b88770831b06cc0c64efb8a8e186422f80eb1d013a9e32184a5094e1e6c6354e9b87ce23646cb4e938aa620aa741c4d909b63d32740c45f22421162113c50f225a089c20f4daf8b3236ba398c513094215543984e719ce21efa73fc4910c0d39f628d8d6c9cf707cc1114e7980264bea73ac029003204c24fdce7513f539de1088219005939d61d989ea9ac7034c6b14e738946331a738c7551ad939be4c788f7022624fa736c1771a1539ae9548f4308c52d9e6578b6697cf099c8f182c096cf2d9c5f34d659aca0d4a317c6370c5e18f4321935e9623486c1d383af140d280e50189df14060eac588410982120592271c4a10ab6138a054c6530151280632c8a0097f719845fd46cd8a1e1b32734c6632471399e4398c7c99f3151467c447b8a8e11ea585c29516151ed62e887b49ccb0c3c96b4e498496460a2b7c17f0add01e603c8e929c8f128c98641b3836646826c7c64d1b1d2c8e3278b22945b0ebc5164c938a9a4922399c0150e6518a63148c929c7f013c8ac4e3d8a8e16520c2c1b501fa06140b04e398c6a4672155c2ab1c7e1054208840d1c790aae1558e390836105c7234e39a112107471c42ab8556422a71dc3e70a364c826edc6490fa645a437a861b1b5d1cbe28f8d9f0ef21dec3c287c10e5e36ba592cb25218d14362cc850d1b82365a65bccb70b090a8e33682a29b8f174c3dd438d871a003a6d6c66b07f6166411785b2871b17541c64cb7996e1df26bec313168535e62ac83b324b1356e32d91689a631adc3be4d258936494c16742db83620b6a67cc527099d1bc667c925a820f041c37884ce969305445a4468d8baa1eea29ec49f1ada14f4087868c9a0b0ba41f8458f8a92163a106c20d0d8934062ea8e2699ff1664955484b8c9616644254cfd893a46e267ccdc10b4933161d887d29947151c2c84ca18b3216ba511c51d14450aae15590a8993f10a41cf4c778416336a638c07900ae465a5fdc59d19f129960cf819d0fb5271e1d8808d21be0ab2415c59925221b6c7be47978bba31c46dd42b5856a180a0fdc5e303f51dfe5fd9223130d1d9e2a584cc8a0b141407d84fe84a31a0c19b82511ead1d8e68991228e9b149c34046a18bc61a8239fc6fd1ef91c6e10587850e364aba350c6050f464344350460b8c161a42395c2e90b42) (q (ReplayFast.packedGroup 6 0x2b1c1d48bb69f033e0480183b113c935961d78d6497bb032c5ee514f87620eb44eb49af87560ea44d75141859244fe954827a984b0f846124bd190a62f42559c3a7075a2aca882c51d1311433e05e8320a12b0b9413c5025957e04aa804c58f0999400e1a083ad1f013ff61839242956b2a5c1d483b1162a003c4f149cf875a0e9c1d78ab5001e273a7cec42d1665083e1d683a71f02003c55b41a7834e083a7b9c55b228d3b8621f859083d730447708e5b1ee607ac7ce4ff7813a492c7624fcd8ce2489a7e3c4c50d213ede53d83be8a2314444c94fb391e225f404689229df7320c4bf42258d06089274ac42d1d2926de73985d1136e3bea7c8cac307522eca5dacac507522ed27c6c3af247d3d9e28a899495570cbc9a484aba27a12aa38bc71707560ec45554f35805600641104693a2aa0db2167c69312f90036167800c947f28fc1d683a714853cce1978f058f424b7c1b74eed83920f0251fca4f075228fa772c0b9017a15b275fc0b9248d3ade99989389d4f38fc0164e8d8a2e241a6ebc1271bad39de09484ce9ce717443084e259c8e389271fd30b099d38ee72385211c4b0fc47394e0781ae368a6f3c4a10ab645c263cc33718f23d5a6ebc11f005914462888988969312842ad8b489acb12740898d65096d37563cd87a09ba707546e3c3130789362e1989123043635a61d08ca701fa04aa6abc58f003d34e61ef810f260d349e2ee8470998b124469c462387560ecc8ab855702a2188a0bccd7b021e05e264ec5d10c3131b62a28c6c992714847394c6d8a4216320bcd2dd02f130a61d49296947b174473048cb850230120bfc5dd02fd1ad60a886b523c923062a38eec9177131c1ac41fd83fa0a421bbc3371b8e0e7c1d08d33147a0dda456c64b1aad0a660a884a10531229e6e3800e9143014c2c74299853235a2449c31306020342433c7830d564b1a42cc68f05910c2617e830901a111160d78148887f02f406681d680230044460843f088a3752031c063032516062aa8580908709dc3c48274908302e4538483b824a3fda41ac42b255221d2416c70306b5138607580a2800300042704825800238fa40fc0011d4d20660008e76873b00041ce42e780020b9a09fc001027d189e00086269027000475b44f9800213e2233c00108cd202e0009282900b000475f411d800204723ffc0011dc90cee000833a8ff300048a0479b80021e6a3f8c00118511ec60008c928e1b000494a46dd8002349a312c001115918760008c6c8bf7000489f45f980024412068c00101a100b6000802c8b1f000486745338f321e4224dcd0103010cfe294915e857f096c70642bd8baa1d0a0bac3e71c76186c30e81750b490ab67d991fe8553194423542258caa11aa07dc0fb1ae507862ea809b058d05fe35993270c09059e94e926681f70aa43c640c9885a22a2063d2110789031619f8331025102de000853280cb365c6e085f880c747540ca40618ba2078202fc1ad02fe075a00fc3e90ecd007600081211e09006e07d814480231c346e940018022204c15f801d0002006c1ae87630a4e321c3c7401b80020afc6c1800110260afc465801b0022007c293812f0ffe20947b39309103e3e3424e8e8d069e0d341a38ac9248647cc1778089057a1fe4156883510761b74312401f803e154c00082bf003a204c031915f22a618d4412805f19f2207c24e806111263eda030c2bf0ffe457c40283290c9e454c41d865710824a443ef87b10b3220d202fc0011026006c0088c870251007e00082bf003e18d4008801b1026017c2c7812919f2207c7468065104a3f1c2878f1c80bf0afc337801d00c6017c33c82771f6d007e00082bf003a018c02f801b0022454c293812f0ffe20942ad801f0fe23f346f3834f1c0d007e00e881300ca018c02f8273060e3f1c41a87f904163fb2000c81307820afc000801d2246031c2a990250ec60d7406280b71bae14a486c81d880030afc0638553003a018c030801f003600440008867193a04bc1f98f8d103e1ffc402883507ca0d3c42c401d857e17ec00e8d831049007611285fb1016080c15f806500c2031c2a98819108619b4284902509360d64087801d1176207c25b87590d5a16ac41a401d9026089400d85fb1032004415f80c70aa620b47b38843204a0d64095865111960324062801f003a3bac1108da704da116c0b383c490874b5415f481990320afa416c2bf242a20664338824844b17ec41282bf10ce004400d812f1ece00741128f8d1d1a34543ff9309107620d445d834d245917ee2fd84d7057e206429392d49033135c15f92d5057e17ec101854510863bfc8a745fb905a0afc45088a70bf6228466282bf1026362c8a98011003a08843f883c110260afc32888cb003600440e9858b0256323c8b985d51c4a210424788189b170afc40984751a0f09b41df4cc59142204c00d80110c6e0d64643812a9143135c00088a1057e204c4658011159215240e992431a0e3ff467548a19ece004400d812f1d1a3e32434c40f202d20b615f92c9018d202e405850b10d20afa405c50b10260afc00d80110d02454c31b880b03a620b41ac812b0a8a22848a785ba91430afc28582031dfe210a42bc59d1b15210e409883b106a3ba4420482d9026142c40581d3057e454c31a8caf003600440948cf9103e143c412480b9026) (ReplayFast.packedGroup 6 0x477638a90f7024e0d7215ac5dd0569471e3948dc70139465e26485eb87d217aa862c9a10a26266255bc54b156e1d9c26783e9023e42f68cb80b69ddf4a4c950835c8c03431482e86012179368668385ba99c7033c05e911d1b41313e8c8853922463bbc1ae4bc58aae313a56bc64107b914ce4cc8ce3134d07860f08923134614cc4af46a7978a0a0456b45338a661a9a8dec3e511b236fa8d0c66323c1464e1408adc985712346154c4f8ab6313a8c2d1bd0c0d2f0e56a8c37224e2f0a62ad267188230f462a50f5a2460d6402790f4a2170f94931925a9edb19bc17b4e8f99ee0f7243bc87706b936ee46c901e9ab70c1c7ad9257042e472c3c74d158b7611d431b847b233920a628b88288f6b1ed46d3910b087e328a5fcc54724fa1ed40d8922a97c3145c4c945c98f0a1e646dd91dd0b9107864d281e113450d261a4927c8cbb196c32e8bf890fb080c2d447d78e521652238c5a50c3e12ea169c49108e221f48db860725b60b4c0cf91c682671f5c0994bb189461d9a5d5cabd0a362b02590d22916412dc68c9845a873b08541ce4b6387664612560cbb1158117ae8cb8358818b03144a1417587be043c74740c5818a2eb40ba41e5801e2f0a062c1e502ea142c4b78b710bd6324c7238d7b07be36ec3c1837b24de1aac49791a1107603145b1897083cb05d45d68b71143a05d428588170bd6324c72381e524fe18dc3898b1296e305d428f896c96df145c4bc4b0b8a2e23b20bac94302ea0792500c53109fd27ae31b85311625226603a92a925264ada36acd15100a03fa35cc9fd024a3cbc86c41e586fa24020bac1e50d7205d436a46b983ca1ae444c46d593d6356c5b846b983ca2dc45b786d522dd05d60f2817516161ae20bac17503ca226612382951b561f143de86b321a2226444d8abb16e505d60f28a1d02ea280435c8a1d02ea28040f28b0b84562dba500c655042e18fc18585d305f63db20bac1e502ea003c35ccb0b140105d635c81e5143a495c4a38293129a252c0ba89449403356c4a746b983ca287435c83df1402253255dc5dd074646145f0879f0c051dc63b8898c85fb124c56f41e585fa079432f91ea85fb25bc0f2865f045625c448c8955000e0a047a942ad95760ea45d541e592de287410b81e50cbe192433b87bf11d210c492e895483cb28740f282170cbe49fc218833324160ab44b341e592d2287417e865f12de07948f5d22722d107960f286b885fb19cc10b927f1eb60ccc093923b108610a412282fd23d51b563e2830b0ba61b5291dc10d0b7148e610b810d8ba60c2c08646d58daa176430a522f85c609121d2d3730749478e32a8f268d73207c86f410d85860b2421492d8820b051c0a48105021917ae35c897112d616742f485eaa2ab174c185854522aa18528e9c40507aa13328cbc64323a5229e34188a682eb146c0ba449b8a9e126a271c66309c51c6e1d6871a846f0c3c11b514f8752453a820c54d232d00d601a9040903f21cc40f4db78c9236da45fc64f117d28ae32587d290af1924515423784da08da2e7c51726850e0e125838289bf323426f41e18cce215a0aec1e10b9e057243bc0510f1d18be969926d028d0b1e7ad812724ae0c1c43b862f058e478c8f550e5824a43925d6c51d12d12af655e83a9175920ee092883b10a9489e47483b1123127ae4f583b11539488e4aa83ab11d1282e5d583ab1415025e2ea80972651026604c805108c5486e8398e35081e41a28e5c04900862f9c13942c7860e3d6c10b89fd024e18bc5f391cb013d0a4e2ea82171eb649fc199920b0f1e02641648293058d482e0f082fb05270bf41494877842e058c8f1862fa4fe085c13992a921ee21dc05d862ea40b425c82a8601214147fe30e818ea3f70f941f18976a3d7085c89f8876a3cb19540819272894f190c25384a50f360d6a5ddc3e507c62eea377c51712d50a7632a86ef053a1e1a8ecc51f1295068e0d18b8aa3ab44941798508a3a70ccc6eb83990ffd365e824873520552f1e2ee88c4962f19243e986f50d621efc33b861b0cbe2c5c4a38d9712892c5e32f894c956f190c2538a43894a02da4dac3a9075a2c5a4d7c9af136a0ec4521453f83a6152429f91f2955f0e9c48b4a8995122a3c1d48b0e95130eb4557470d8e1a0e7a107c00f041e2c5c1d48a98940f003c56349d19512281c1d489d095130eac1d88ab683472b6c0d18bc6864b0ae419249d7829206bc1e049c1951227041d489d697372e6c28d8b8a96032c0428d8afc8d6b0eac35a51b9875e27e28d6d1d323f546ae8f18278989b17d413c4bb7877e0f040e485fa8d73196c35c4ac58aae3132509cbb71425285650a83b115893fde0258ff6826704cc1ac4bb187522ec28d0d1a112853efe559821b042600725afcb1306b6048431385049627190c19a84fe9567448c1ae81210ffd2a565598b1307522a5200ec7ff003a0d62585cb5f07522a72545cfbf16162a2a742ce851289468648c81a312a92ab61988431155a0e7a8ced12306b211cc9a3482d866620b28c9c01901392a261d883ab15111dde99f821706161dda35cc65d0cbe2e42225c6b908952ad64e78ab4a30735ec1748e24a2e717543e151599a7a16428abd2ed12a1455683b933f258a00f22b2c56518d9400e47e837b11f52ece3ff8dd706b12b0e561828117652ede1d88ac2958f))) (q (ReplayFast.packedGroup 6 0x116c2eb81b9191d0a5e03c80370a4e341c2e041eda4964ab201bc15f00f207b43d0912308620d7431e83330ffa049c5d98037052e13241e584cb191e36cc383429783da448c03c80370c861a943b184cd00d21a3c14b923d0c23348c308429783da00dc3528763052d1a9603c835d224618f429784c71d3e36cc3a1403780f207b4891833306ba049c0af87a108621ff45d9863d006e132c1f484c18bae323a01bc1ed006e1d8c034869903da00dc3b185b8806f01e40f6912306660d74093815f0f4210c4148863d0c5e19541a0852f098e19cc74f86910982471c1df82670bae116c2178567006e304412b438f871e4ab2260c1ed1ac511b66f68dea83db07b46c081ed00f211b42978069081202a40af8b95098211b42978a448bc32b3c30844c18b7a11b60f68d8103da057c03c84c122a618c431b8f3508da0d64202812707e20aaa260c15f00f222ec0af8f35080a07b40af8079058e19e432a91eb0bc2005c0f984c10fa1178679a82c723d611b421c867304060d041108f6d024e012c31780ab194e452c01b80110bc20f14352911d21fe227a2f0c01105de1bb201bc4990bc200da0f6ca731c1a01a42dc882d1cba2f3c0f64e0d94e636843404a7382be01e432a852f14e6086c1df826d08ea18c431b8359098e1a442648e079a5e0e3a6e6c8b3107d29ce03c852f02be16ec45dc2c708ea18dc1ac8127044200ac049489f94e6095a352c499049e17847118f8508163882163c05309921f420afc0790caa0d0416386a5113e1e84891843106ba47a4317863d0666090445d8ccd0b763a7c2428a4b077e0acc6a484c9056617cc1e0815f1aa610bc7a78a7f1ca610648138f9b029e411a45dcd630ec616fc45d4d639eea14ba539ca750aaa29ca35ec90912062e7448746a5a3d201e435e82c70caa16ec3524d2f885e354a525ce8d12211af610e821500f20b1c8f485bb0d7a021c2178bb3079a354a35ec6bd077d2916340882c8d7b01e416385bb057610dc35e88bb8d02387c416c0690d311af629784750e8618dc45d46a58372333432fc2bb077d0e1e246849313010e0626583e91aea375a034cc6f218900de1c386a50d7a0e040348d63006d184e3098e110836405a309c41d082e383212bce41221a392a01bc03706ca3a1a09ec8f111ee2394475865f1a5d01e603c8e07027a095c6d183c3a4220d7212bceef027b01e46c08e0708620efc03c8e070f4220b47098e9f0786184c09e82910c5214b429c8c9d0d5e3acc12b89af1496459c52246139cca33b430943c39c0e10c403c8e071c263a7c314852d078504f67038e131d3e01e418c86290a5a439c3838bcf0e0e10bc84f86e90ba2116c308813d01390f0e4168be505221e841e183411b9a12146a44e139c0e384c3b186291f9637341df87630f42313c79d4e139f960f0403c8db31c250f0e29c83c29f8701448124e059c0a3fc42098fea9c9b01441f94e0780f2393470392a09c9b01e46c08e4d07823f2c7fa8ffb0d1e4674199822100323f0c3834ffb9c9a3f2c7fa80790c224674199822100322b3e56787069feb01e429684750c6e36048ce4fcba3d201e27e1c08b22ea44727a8c3ed055539361df83c100f20c54187860f046e37341b68e131c9a18a479dc6c51d7b254c47289150762150a726ce4d22a5384e29685290b16467431e87428e6b1cd47094ebb809e1d1239ad0190832408a1c0c2530e6a0e0435286bd1ac63aec20c8ebc99bb03548e048499ff60d8c42485c51e751b16362836506c23d42362ccdd2019126624c86c484af39747fa90e704ae14e482e4f75a24618dc4694e4d8c6e4672593cb2707e5386e231926a9ba346441df40798caa01e4339852d0c52374470d8dcd1c9a448c1ae863d0c6e190402190249c9b091c1a0826104de084c10b8d8b0522352270dceef1ba301e4339852d1ba2386c70fcbcf0e0d386e33986290a5a1a62707c029003204aa701c78f06b937de05d80cb03b1374603c8d978ce616e26a4cf7520560d946cb453381ae352203cc0790a653736317832f21e914ce314853297d70abc5f545338a66263a68ac7b9222649a203cc0791dde373423a863722460d640279215025600a42028d1507de354a6e7ce5304a6393481685c52041373603c85ba9ab7096c12c82531f8521a67008e03081637fa362c6c51c211d462098fca8ddb255c4be80fb12351b16706840b1c1d17861298499893210642099014893321a480e4033806600c40024079a14e374c03c84750c6e448c1ac821b0e2a04ac01483f3012710146a94079a08a429c6e991850e16091c1a086ed214e46143818dd324560e2c02783bf04ce0c043178019080a4c6400a8013016e18f4024802f1ab6362c14892290ae6091c1a083c10be607342c585890faa034464781a508ca175c21e807900d30e1c35286bd00d2358c06f8ed9081e3b4a03cc0790ea21b1424c80931b9a373c1c18dd08933386c6fb8e11029e38ba13fc419081e3d8a049c0d9012648c424c827f0bc2387a915cd070f1d1bb63768386a45342e41f9802902564616683835ca1730144029835ca14f14a490a90459a0e1d8a76fcd631dbe106476b4e63a08a104c76f4e539ca638742e28e629d53124c8c24dc39b863aa23bac58d0e0e12043ba438f8bae0e3c22d5045a172429c2e29044a3d7100c1ca840b076d) (q (ReplayFast.packedGroup 6 0x3142299ce1d1c2e37e40a78e3488db448c13b833304890e1e1f68d52851f0a3c3e842ffa24612141998538851f0efc07a8009189e16fc1c3835d194e0d6441f8d1f051e449439a82ff043a1ffc1ff85f71b9e1af2147c38706ba0d6419a8637077e002425186550d4a0a3c27f82bb1f8d0e1e07a85bf077e313c00487950c6e0cc41998355107e375c2428713079614cc32f90271cb2426c27b846d06ca0e1a3cac0f5077e049c08f85bf0012195489187950e6a085479887b9079613d432f4735863e1cd23cac3bf0caa1a9414784cb0f291f4607a81198a623eb408c4713823e128c27f84c90d491bde05a80bf25190a3e5ca86a481eb002407a866d0a6a0a3c19786eda1ea0dc2147c0f5001219b46cc8535077e0c3c8ce882d0c860cd40f681b300323cd47e241b3860a0c3c2fd91190a0103d600483bf062a0c3c07a87a10f9e0cbc8ce86710caa128c75d40f5877e0c6407a80cd1b2903d61df8315061e0c1418c882d01a206cc07a8009078214c436e9099233903d60f683bf062a00242518319061e20b418280d1032e06cc14783590c6e1404892860b0dd900ce22186f7002200cc07a46ed861e329c1ae83410012135c2578315192e142c27082ef04061f440178ebd0cca1c4c5a180f508861bb2389c9af22d22442305d0b90e2514060d983c10dba1422147c3bf062a0c3c1828319105a03440d98c4f001219541e081ad0dba46549358501051e307445d84c7191e182c3078dcf11fa21fc1b18a7e983b426489187359e6a4462280c50111761a92309c6130e692d0e37b894506fa260a567c1e924da050a53cd0e51f5a1022539ca7314eb14c432f41198b820462539c4a321bd1a7e89284ff00521a7a46ec8dd005210e2522c9a507ca263245dc4c922550b8e1718efc863f033c05e831e914341e420c90648e931c1c3a4865e913f227c03cc079081e1064836489fa0c638a4209905e90ff11b46f8411987da1a6207ac0f5023243523bacfd51e26103c78d46b99bc63792221c4431a323c42352c5bd1aa50ad633282b48cbf1a64317c62f0836105c72c462f9c86107484d45e1819a078a036c5331cb241f482d8f6f00da409a299c533091a124c53c45339506123c53a403781ae0f0a004c009006e14cc1ae4009806e002409092112526371c87b40378012321c004862f0bc214a486c803713fa341c2a6812506b218f464789fd0cbe1ae2317c5e10012321c29745e18c5e1d8c34085e11b4118be352887f00a600243ba862f0bd721cc09285ea90ff1a9485c8009208218be31783f307961c1a3bac6a50eea00223ebd22f04f51dd63e483ed1cf21d1c09290411142133a100c28f04011a960048e390c521a64317c5b90bc31784004862f0d4a1dd43e48873024a00dc4fe919706b216dc5ca863d26891a96004852d0a5e1a9443991968d4b074c90c86a517ca2e52352c12523e601340e98c6b0c7a2f9497f86a514e118be2f080090c5e454c318863714d20d6409283ec8c5f178400487d710fe0494820862f099d21fe2f0862907da10248a847d78bc200243e4c54d0a9e0fb22f0c5e1001243643bacc870a511a966758b428bc31a948f485e10eea1f2418a8d230c2d1f2679a84048eeb1a94004868121b218a491e45e18bc20024352868121b218a42048c8f0ba21e848918333247a427c43f86290dd212143ba85390c2d1dd66f490e68d4b178400490d9190e1dfc2048db3191d1786004854d0a9214a434787751b0a1dd48f486a50d1e3cd42f047759b021dd41ac863722a616f23bac6a5001206245f28f35080a0aaa352c0090d161a3c32a8ce706b918be31d84a500a602a605483f0898324a44a989831ad62592236cf6f08323d7a1c3ca6107c6297a03cce2b081638ba004c07900124774777831321110d2647b89a71d5624a2163d0b9010e0f345d94297a24609ec13b8333060209120f7c40703db44741e0415f870e267c247897a812707341e2403788ea1a0431b84c906b1002603c815f006e151404987a122460d74416863d0666049c6478bb300120fa42eb8d81012610c43d0835d00f2057c891800909921d8c19982910c5e0d040f685bd090a292c6a44009806e024c03c9123052e07bc13985450c7a323c13b860f0c8600246634297877e07bc03c80370126448c2a2863d191e057c199843105221e843178655052e182c30784851aa610bc47e8a7f00de0d84424429782be00dc0498079224618f41ae854507821f243528037012601e48918643198e149c2e041ef80f200dc04991230a8a18f4647835d024e1e840af81ed077e0c541338e0683db313c1df409383da36040af81ed00f200dc04982c700a615145ca87d10fae0a5a049c03700f207bc6638635094a454c049427f86ca307413f846c852f17441a441ef80f200dc293815f1e6a024e2de809283db057c14b882d00f200dc0f6805303de15142608213156e2ecc2eb83cd007a323a260c1ef0a8a16ec3ba429780f2057c01b81ed03de457c2dc8e1e83df151426487cf06b220b431e9197098107b603c80370a8a057c82b81ed052e07ba416c8b30ff907be663863522a6151431d8c8f03de1a942e085d710f22ada0f7ccc70c6a454c31d854520ae0d5408f81270caa0dbc0f7858f1a2a16e491e8829108d0a5e14b8079006e151482b815f03da1514352cd53085e) (ReplayFast.packedGroup 6 0xa5e50084750337183c67340f3805e448c31b835d023620b44fe8009006611d42dd802f001220b45598301062603cc1ff8eed033507b662d83e5187504e61f183e5182503ce01791230c6e002441689fd08622acc1ae811b00660c4c1808caf0a161904321810f05de19541e081bb039207a40688ce70a1211f42a983dd07be03cc754813903662f2c62c83b30d4106ce62f91bd178504e65c291bd172d03ce2eb80f3027206cc0f1845d075215fc88d8bd483c72f4462041b3974246f45c5413995b646f488440f398b6317c5e6912715d100ce31b86431f5a14c4500860b0b721a62017c0090066360c01780f3027231d40d9413981e600bc31e9123006600246c1829702720efa079c02f0c7a448c00480331b0603cc10b81b3a3d203d2079c033005e18f41ac83bf001218c401e912501e600bc892863d22460d6402780090066360c09c8d81164e47aa09cc1b301e903ce2b281e3195502b62908c9307a23892017c3bf001200bc338832f006602b417b8c9311824792056c671065e1e8487a8a7b06e500be1df8033005e002418a830f060a20b41e081cd189e17ec2b18c6d015a2b3c32a846b1b062e548ce86430c6e0cc472a92f9086a120c2de8dcf0dd23d3a056c033001200bc187882d078207342fd856318da2b3c32a846b062a360c43b85bd05fe21fc37488fd06c641a2017c0330012360c01780ad1182085c6e885c101e60f1468e81cd159e04e41f686e9203613147af41398a420c6438340f3801200cc6c1802f015a085c2e0821d1182195415d8ccd0782323c2c58748815b0efc41680ad01e60d6431b8643005e00cc00483c1039a2b3c39a8e5481e7002401983591ba60c0401783350f3618dc32183c1039a034456783ff1ca902b6056802f06aa20b401980091b06170479a919d0a42389439a83da815b00bc416826d060200cc6e98247009e492c8c88009078207a40e680d10ac631b4095802901e603f41f99195034a347c26b853310fe04e48d88ede805f0efc01991230c6e0f04321800906ba07a472a84310faa07b4460830d0ad6195405682e30c82360c2e082ff063240947e186e9005e3b5c7cb8f5f1c8641a480d836101a61c9218cc52119260f2c71241ed877e0d748918655015a18dc321831f105a19040198009078207a472a860b19264d9481240ad877e0c0401980091b0611b2019c009006618f405681ed0a6a43d464d41ed815a00cc0f691e9052f36043188f3283db00cc0f680f483e71a2c344803d2626386a0f6c0330c7a448c1df81b384da06e2056c0330c7a0d64891804f001210dc056853503da476c09540f58b8206e2056c0330c7a0d64318863b001200f434f91250a6213248f540338012195407a866d0a6a00cc3e7838b065e409487a9202806703d401980ad23d200243368d990a6a07cc1df80090cda14d46cc919d0c86373418c81ed071e06cc8928b7083e742e45938876815b03d400485350cda11d401985bb015a48a40f940ad857a085c2ea91c5012e02b20f9c00901ea19b423a85bb006621e4004866d08ea07b41e08df7077e0c4c13686dd06ce07641ae9123231e190c22d91250a1103d607a80090ce20cbc37680f50f420a5c63a8215006617540048671065e1f3c32a84a30a96047c1c0846103e50a5e07a8197801219c417b40f5877e03d414b8033061e20b4892819706ba0d64925860b08b503d61df829701ea00cc281819706ba0d6492583350c16116c1e9879b09e9065e01980f5052e44940cb924b009e1402281c0130102021c280c72708b5065e00491230c8618dc0cb44f58b8229d214bc3bf01ea002414b84f4871f0c1418785010bf50a5e07a82971b020c3c1c78355233913d64f58358871f00244f59122852f03d414b85b922460d64027812b0a623eb401490b11cba0fcc7e4429793d6002207ac0330012152c8a880f5052e13d48928503071e0d6430590cc871f44942a59151024e047c1c791191e620854671438f8a960fa41c745038a9613d41ae9123024e182c1c7c45908b617541c744f59166140c3fe429781ea00cc2a591510012128c32a8879156e465c27a90db023e0a5c41283550f710a5e2dc829681eb03d46e680330a96454407a85bf07b714e438341f383e63aec2338645104a17541ed84588a73465c6a945038baa35d207ac0330a96454443c8ab7232e16e46a94033801200cc3d0832f0ce203d429a90f51f6e0dca07ac009006619c4197838b0f9e1e8432a80f50f72140c0ab8531204a43d48804503865e19c432a87b90946047c0f98f3081eb03d42dc80330a721f3a262c36511f90e1e09580fd07410a3e33688d2806700cc004866d08ea03d42dd8535077e0c1c2eb85510e8500ce07a83bf051e0c04019846d043609b42988748832f14c43c7801902ae44642f0850280670e1c1df828f060e0c4c1808879001217dc109821b17660ffc0688bdd077e0a3c180887906260e1c00485f70426086c5d983ff01a2065c1eb83cb01ea09b42579125060e028c17784d70caa0d04317865f09da13dc1aa84c50066260a2fbc3bf051e0c0407a846d8b7211b2262c6490cb236ac3df87c50d6613144e89168898b181c249848f11de49745de4387898a0e1c07a85b8898b03d42dc84c506b214e66a988bb0e0d131614783bf01ea16e400483070caa18dc5898d53098a)))) (q (q (ReplayFast.packedGroup 6 0x149c141835d20ae080c1ef829283db03140f642938e2e150c1a44283829e149c290800909920a0c39480c51b3a031444f842f08b607b2141c4c9029e15140a7800903fd08de2c8920d1d1d07fe14b8cf70b21053e0a788b3101220c440786230fd9053e0a78f5b042e07fc3c7927f066248e4149800907b6472c17780072446057c6c68cb912e507fe0a7927f0c7a085c32183310c6e007491c8f5b024e07fc8a9823683ff053c7ad927f024e18f410b8643066218dc00e9239001213240ff85230ace3044003907b20ce106471941ffa4fe0ccc10b821c829f053c6c5814f050607fc1ac8637001211b20ffc009018a07fc017804322fe03bc3c7826f04c20c9477f8fad0d8a2dd2192c0c51a0648547d68601032d07fe00480c5064a3bfc00381fe864b00240628655000e07fc11685f30ec6086c095913d157e19b43bf90850bba25ca0ffcfad125225944a98d9103fd0a0e141835d0406002438b926712dd0a0e0a785310506010c192878e8507053c38185290a6219b41eb821b0256189c0148283013a02f489e84f8850719540048531025614a433681db050644f481243d780121c0c14888770f1e01241eb8009086d0f5e1c7800702be3f6c764903520c63ecc14f82f68533032c05c828e829f0a64004814f07ae3bfc06284c487af00240a783d706b20c9c31b8d9907ff0314003892912ca269c3258d4c87af12a410d814f0012132426383d7251e02942e883ff08b11316003892912ca269c4d5828109890a0e11692f505aa0a0c0b689fa87af12a4109821b176600240a780c507ae00bc0e2826f1d890f5e26484c719c20d5401482130012195427a829707a60f5c01e84ed0ace101c0678245000e30447658db11d0913d6264814709ee14d46ce889e895300240a780c5224618dc6cc84a9005e4aa40778d9d1252269c4d58d77098b19847a944a9a24618dc6cc835d09920ccc2638127001212a438b80c519c2260c4d3884b1355053e0a782998662329c556811f01960bfa0a7c14f0012080c14c414f8012448c31b814f08db454c0628974829f448c1ae812708da00bc954863d0caa190c31b81fd001203bc19980bb048a210c2dc85231d7e001c0a78c111aee40e2254c719013a09cc23ec0bb048911b6004835d22461324199812708da09cc10e82450a46033c203829688db00242648333024e0a5c10e8523080e033c867445d914238c221bc45b07ff449414b43db800e057c83e401d8caa00bc95480ef017600721c7c5290a6219b46cc438b8cda14121bac5b724290dce6898358864b09bc90a431fa482269a180c0cb01720c8217fc16107410b8e87483a08533001c4b9896f0f2625c214bc007113d0a3e1908d2a846f0ccc10ec5b90fae210a0f6c8f7133225944d38983053224a20f2c9991342263c4d389ab0a1a260a072cc5701c907266b68c40832f2bdc5ec8ba910a631220a7c91511c2245c3118920805f1c5487b804306b900769af82c08013007400481c5006e0f1200ec00906ba48441e280090f6e0d72004c02f190e002400e8671005e4b2c197838b0f42053c0198caf200a0efc1368197061e08dc593837309ee47aa0cbc01d0f42002401792cb029e00cc6d09004829f00bc00e87cf029e065c88b9076829f00740048671005e4b2c197838b0caa065c63a8787029e066e2dd9004832f065c00ec02f190e007208cd1e90b750076004802f003a18f41ac868b0c621a2431d83c103922b3c0c3803d23aa118c46e40338a6229e200ec03323d2002400e80331e7a1f9c2dd406d90160efa00ec02f00120074009802510f221cc2e083f314e500760178033003a1f9c0cd806d078900765598215043a0072036c02f03922b3c0198009005600a400c86d50952170432a8119024a0d6431b83751a3a01b20cdc0330fce00bc32a8eeb023227f415d87ba827307b41f28b85187219a453740f3a3f616ac3c1878b24de1b1c20f8493071d00ce1df802f001203cc14b8033062a04e41ac8121164e066c79e8a72833700cc017813906b219540cd4139805e20b401980f3062a3cd45db80cd0c6e190c23982970012050c09c8f3d0a62487c500413981e600cc18a8473005e20b41aa8bb7019a050c0048331078206ec79786430caa0c1431b92f9052e464410182ef0c1a183c73088dd24c2142c09c81e513460a3c4c482e3091a22f44a642e3977e2df44298acc851f1ba44a6806f045e21220f2c1e50b561e2c3688cac83cb1ba417182f68273266c0f2813924c9012e3c586cb21f900ce0798297005e002401983590242012c593828f029f1704539404b80120d04123830104da3cf48c88fad0a624d848158d49209243a47cf814f210500ce07983db105a0a5c01983551e5e0ccc110804b08b60cc417f83f904060bbc0048119195e142c1e081bb063e0c943a086c70f0a1eb42d5899b23de078a1edc0f306aa20b414b80331e5e449417f438f834625444b18853124d0e065cb8bcb19d22b920f1caef03c62e820f2c1e501f62b52192c15f083d0c7e8fd8319063e124c65b431f984a310218ccc37061b0f8460f42ff8b76354a019c3350c6e0024136847500650a5e017854d024a43646c38359217217ac19a832500c503ce416802f001219544fe835d22462acc08d86430c6e03cc14b83ff176d0bde1f183e515950b8e5dd820701f5) (q (ReplayFast.packedGroup 6 0x43c0c4818b032e3e440f183810cfe124c35b803500ce108a0cbc19720c6419c0d985791f4d065e5dd8d4d05ed053e1418ac715822e74156404180d6010401e814f0caa12c20a7c29b00820434035800921b20e2c1ac810f029e065c21d86350c660f720cbc50b043a0bfa0a7c009018a15046ce8db7071641ac93f91230e1e065c809814e8537010401e806b0caa0a6c258c7c907da04947ad8c50853701041c59123053609bc155438b8c862b5a14dc06b0b7219e428590d900820024014829b113e09bc42d82e485370a6c10e91bf021e19041ac404180d60f3486c83d900560024020838b24fe085c31e84838c6e007413c438b85fe11b4213850b090501061ec8009008249fc10b863d0c6e00741e68296808312c403583cd21b20f640158291098e010444f826f06ba11041c592d30989010603590d9001243b4155827104de01042208eb2898f12c403583cd21b20f6421380090052142c33c848305ca227a258c3cd021a00240628d9d0a8241d483f840b20d5120e8c58b6905060f944de8ac088830d741c5877e843b462c5b4930307ca236410e42e5805e14a405c8ee50dc90a6e8c58b6909821bc4981410d80d604340c6803d096204343d5806b021a0634241802b0796342486c85f3053636642db863706b23cac2fe870b21290a6e0158ced267e00240628d9d005633b41e58019090606dc83090311e5617f405082e520c63b1c826844105362b420c6c08707a63efa086c06b021a063401e84b1947a17ca23fcbd317462bc44298c42836b19fc3238d3b0d5a12c20c6c10d00d617cc0c68a690c6236620c6c06b001204340438fbf018a0f3486c8d9d0be617442988fad1b263982086c06b021a17cc0a1ceff1b3218dc1ac8125071d04360a18217021a06d20a1c06b031a11fc01e883b0caa3eb41f682ab098e00bc1ae9123017602e408d86430c6e4be40a184c487af1b1408441b580d6063441d8f511a0600ba0c6c00900d6205c7df818d042e27f4298418d803200a403580090a6214bc09290d90a9a207c1ac818d218218dc2848f2b036a29c40ef8194831b0f5c0a18841031913b655e8c8305590a4e3258292898f0aac137846c898b0024155846d255209c4134826f0d8a3acc54e44c196d60ecc5d742ffa0fa0bfc839447f88fe49aa254d1df18b911b67b5846d21361044847446d882e1034856427f84fe126222cce35086f41f4209907287ff38cc838841320f50e1e71b906b083241fa196d34105850c062dc8f00836f069c0db8c4285e303146ce814e852719343538d6684f309ec9178276829f2f4c5d1832d029d078683281e1206d07b60d385aa83c3069c35381b787c20f9461341a787c60f9460d414f97a63534578413d83c22b7201acfa91fb63b2481a8e2f006a00ec14f81a682671ccc0a340f981960c0462640a58b3226aa035c009014a00bc9548037017201ac07c81331c0609bc13c8681027904ce0a780a5006e0bc407cc0a5005e01ac0db8e03042e029401780b9001201ac0db82790266380c130826f040602f495480ef006e053c0f682931b0611d4203863706b2383c39e8ec5000e04247a680f905ff102c834429384f204f60998e03040604f213cc3311ad107b63998142836f0294017814f006e14842a29158821325444a78793129902960528331194e10c410d8387014a329c08f833124fe042417f416d993e09e2084c0cb155902960528009102d0296004814f03da0294084927f042e3d6c3218637066a21dc3b18e0f02da001c22e86292132055c27f416d87ae06dc2c94109814a04241ac863722a600240b6810983da383c726810883ff47ec88841e19a9a2f22084c00903da383c05282ab021210fc88c4109814a0aac0f68e0f029e055c2c940a583da02947ad810f24fe18f42858009029e04246c188c103c2488c14982cf134507868c59303050616648c48e9b1415042693f863d0012053c460850b2446042458b89a68213488c58b92bb131d029628581ed0012053c084843f014a0d741ac82030c6e07fc6c18d99080e0ffc1ef871724ce31540f0899287ff002414b43d7835e2b3a145c0c51b3907fe101850b018a263c4d383e524c9042600487170a1607b40a780a506ba0d64101863d07ae360c003828b03fe151c08483df0e86444422b8d3711e107fe6c180070e2e142c145854703fd0a2e7578109051634dc95d88ea87af0294004816d86b20c9c1ff40a582da053c05283d70b6e26da1ebc14f02da360c28581ed00121c5c149899303c226921a4c009000d02960b6814f1b06002438b850b03da0a0c052804905160a4e32592bb130a25645a488ea814b043c38b878f014a080c145864b26460d0c34a8cdb0c3e1b2c25b898a85173ecc4c988f112be32d45a44283a3164c0c991821d8b3216946d783e517b505b600481ed021e142c062898f237a269a09ec0071f5e3b347ca816d027907b60a781ed24fe085c7ad91550666049c141876304390a0e0a780090a4e14840629223134e23dc4b289990c962d220f6c14f050607b4879835883db0a0c0a785450012047c09383d7099a0a4c1f88747079a0d2401e828b03da1d0c77f85d685171bfc14581e91b06091406284c087b741e4718841320dd0f5e3218a4286930a0c178814e864b38d4839841521050a4e1f490bc8507053c2a280090a16) (ReplayFast.packedGroup 6 0x348c30b825f01b203cc77d40d992b225dc48e8d6b128d03461f68d2e814303142a48d9d014204941ac90c1064e05344b289291ab226aa03cc00900d6007432a806f018a360c6ce80790ba211ac6bf803d045a3efc21992a90e7501e6004801d1b06010403580c51b3a22c410b914b04060fb40db9031053601e41ac810f036e36dc17881ed0f161b2c8f340798436085c2a4833506aa430403c806280830024035801d0caa01bc062912313fa190c31e86370c7e11ac6cc81fd1b3a0104050c3ed0a5a18a40f0404180d6007403791230c7a27f431b8d991b6e002432a80c51b3a11ac793863f064e190c46e82f1027a448c32186550c7a18dc0fe8d9906660d7409089fd001203141f683e52062418402086090b8a069a037c06f066201ac004801d24fe1a0c32a80c507422ab40ac80cf12ea360c56484070ae2175c24d85f3132626944d185dd216d01be035806f1f7e004c43980c3016a002488c802f07e60a5a04ac5dd134901be00e80951b0600a4004806b0a92051c0508f5b06ba0d6403182030c8618f4193863708ea33e456482630bae036422a84570716101c67a80cd22f604241cb806f0a6e36c2050c01d012a360c014800900d615241238037014249fc003822d1592175c09b868101f245ec89d80d1031a0f2c67a845b030e1642068c02922f6175c0158291028e00942f98d53079a115c98b8589090e034416581a5210e0ffc23c810d18e2398a09bc009003a01ac2a480951b0600dc0508007045a195409b8cf50f7219e42c6413780d6007404a80a10012360c09291230406001c1318029028e042409b833d0d8904de2a48d83006e08b40928679053a227a050c01d00d6152404a8d83006e0494014802b0be60024193863706aa454c28580a103660a648bd913b051e033c20380d9113e0f7c0d1818b095a2d62086ce2d0a6e37d206ccb6923164c0c260864d218d028600e80950c6e11d48a9806b0c7a2b241aa86410c8615246c18037024a00240b4824707da08dc00385d7030e0a545f382730566227c0c683ed0be60e1c05081371d8e106476440a19c32171471640958be600240628d9d060100de017803722b101e605080b922f5010613c884308fa00ba00ec06b003a0cc493f800e806b35b45f6401d80d6002400e8fbf021a302c34780c51a96153c73380870046010403c8375029e00d203cc06b003a3efc0048e671816153c3478d4b010a004c08680c50082030c05a83ef010e16dc0a79119059e00bc03c4041918e235c87588ce803b010400e8777001201ac00e8143021a01040628d9d012a0f7c0c49086812b00ac1488009018a43641ba8d9d08fe069c06c867c80830074086800900d616dc0209239018a065c2a785d1027217ac1e683cb08be025488f81a317ae19f42f48af510a62e9a09cc01d032e1744035802b247200240868291018a01042db90d908fe069c33e83e51ef20f4c82f889f027216b41349006834f41ac81e83e50535065e035801d2472002408680c5008216dc0cb83df07960fb44fe826f034606260c485e918cd068e83a907f082638da0cbc0c521b211fc0d3906b031317a409ccbb52289010600485b7051500ee8f8916e803b00ac086800900d6007406281b3007604e41ef85eb07960f3c0cb8301210e01040c44139821a0074035803b043a002401581b321b211dc09c81e30bba2b0c81e4139a1b2421c5ac80d987ca41a2048c5990b5e33542d3403b803a01ac015810d036611dc0048283027217ac14981a3021a0074035802b036604e42dc83cf079617ac1ef8283001200ec020c18b16b2444495d82030a16110201dc3df005606cc0048477207a00ec10185ab0f0a1e94356826f1c6e0f2c83a82930826180c020403b879a00f421e81690682091c7ee81e71cc2115c767907f01b200ec048829f04190a6e8c98bc8827301ac86c8283003a00ac08681b308ee0024149813903473e440f183810cfe1acc24990a2827304e4035818d021a007401581b3050611dc16782830272043400e806b21b20f945ac818d070e4aa422d4139801201ac86c802b003a04340d9828308ee00a414d838b2246080c13181a3059e04e40f1838109260ad408442cfa0d640c42e290608347051c294877f07ad04e68df85970b4e1e143d2878324de0f9409c81a305fa2fba14dc06b003a16e486c8283005606cc23b83d9059e19b414d889e859f01ac86c889f04de0d7496985290efe131214dc029004a00ac035826f05ca2d7a141c06b005600740d98009043a0f7c0cb421d801201ac00e918b005606cc86c8b6907ca065a0d9c2172415065e8c5864b260643b480f86ad180e0106503867e803b010400e806b031a00f41ea802b021a0d2401a927f042e120a01ac29114fd00760048007003a00d2079c5e9070d00d616792f318ca33bc62c401d801201ac02083d507964364086818d006a00f410b927f0c6e0074003838701e60f940af906281e717745f8403580820f2c0158291006a0024035810d0b7243640a78763040609bc07981ff03c60e045f6851908b903ce0c58386806b01ac0868041031a0f2c86c80090b72175c0158291007a0fe432a82470a1619e467b87b90d220c9c0a78035040609bc079418b958e176c5da40f3829e0e1c28583f901e606262ee81e281e7499c0798ac0806b4364149834106ba))) (q (ReplayFast.packedGroup 6 0xc7e99b854285ef0b1c8f487a11b020bdc18f816d04350c7e17b8eb70ce60c7c1bf89031496376a18fc54316de212c49d42f785e20bda18bcbe10a850c0e6878542860325f41f0898885ef068c8b3924e85e723ec49d8d5512250bc62909182858f0b1c16ec00905590b1e163801d05b90b1e16382e50c920b8a172c01d22ad0b8e3588bc685bb1f9c0d142cf9e86251a165c1a30a850b1e0c482b59b020ab2150cdab05421efa156d1f92412400a150c2390a850a762678e3f1a0a13320cccab1033103e62cc80f885370074777401f894a007a14cc68306ed0a5e32591ae8527198c6bc42918a9247fa09ec13d0e6d0a3e3268d0a841f083c7c041a183422dea145c8e3075624b2141c3af074e239a13fc78518fd097e2f6827d180a3e744684241945e349c51c421d8d5e0874051423b8a3e155c6cf42399b36069201bccb306fe00da11bc5dd06ad08b63418337239e05b43198d2c82db0cdc2f6850702d908960d7836c843b15142c885950a4234f210dc9c1229e0ebc4e24217867208fa106c4a3192238fc10642139af6391c2518521041b0ba47e681288403493c28d9335201507b616e890e83d7147c49b41e7951a0ea4586419983322a4a0f1c48f089907861d783a713d106ce1d783ad1385069e07782c8834b06941d783ad1391069654783b113b906360c689da8347068c1d783ad11c1068e48983b111c5065e28f819713960eb44ef419787620ebc549418d87620ebc546418b89820fec9814189801204220b3c081016a225209ec01d0caa1d1209cc42d1305049e7ec8974824b219c6b9402d873a00b2088c94d06fa242a086c82105a625da084d237003a2402080c519257503e6334822f25663552068c59b0b3a2a1205bc01d048202ac98e40918206448c10a8bb280d732ec48440618a3e248201bc9090a2a241a019c52722bd007600e8037006501061fd8090806700240198974806f19bc197836f238604f201ac55b0e4100ce0198c75003900ce00e832f0066329c1d080fd021100ce00e832f006a02dc01b80330082008c0cb40418f9e047c2a592cb0ce20cbc6ea83e919c21e840308ff68067002401a801d016e00dc0208033175619cc0b384a8808319c42e8832f00821f3c89191e30242049487b81b900c3098c1b740418a8e174400480410f9e03e470787b48067007401b8035016e1744197867300c2448c1c78e61006609bc6de4061806e00d405b85d1003a0e3c02086550d162aaa020c7cf1c1e03440808463009204aa01bc035016e174400e800902724b2c2a580370a1631bc71e81b1024a075a01bc035016e007409c92cb0a9617440048037024a01e4020812701f2062403040418a96007496580350ba200240358040806f00d405b801d02720d7c33982470a5e00dc04180130042020405a80bf21ee051408640378a964b2c2e8832f0f9e049c01b818b04720dbc3198213022208020c5c1271aae375a09cc009050a04e2092c3170249062604e80eb024902de00e832f001219540c492cb0e2e063433881a30a861f3c08f92170f4202dc0c583cd007a0f420d1c6711926230c01e80ac831b063400e81890a16002496581a310522f8438b813d0426086c2c78cc707be45120d1cc6f031b1964004801d03124b2c38b9168831300240c48f91157a2ed415685e907ce03220c4c009003a04f410187cf021e06249339104831306242768f90831345a430d865b0686268a0b6c693074104362b381ea806b00740b692cb065e1f3c3d08213021a0074197816d031200d43d08213032e4b2c00487170319065e01280870b4200f4696418d8f9e084c08f8671065e19540c582c7007a119a0c5c2030946142c1978673192613343458d2d0b2e0d0c18f4189806a002437741859ece2672037c11f024e195401683d100dd05b601a801d00120a1433891cf003a002401a82850ce20cbc8918203220a05b45638133176905b60b3801c82671f2c66b410182023f3201ac139006a10c4101801d259600240994109865e10c41098109155a08ec388414f9a7a01e20a1ca050b4d04f63d0801c806b0074197912304061f3c08780090cb219dc3df8755006a1e142d38cdb0c3e1d5425b8bee8273002400e832f2246080c09c8f9122d2196c4d141398272186c32d8bb5068504e633b91690f7e1e147c88cdb176904ce099865b142a150a09bc5990b6104ce33b87bf0f0a45a45098cdb142904967958614821b0e842cf8109819621ba083c185074103e626480d081e738d4834841920f90366067824480d701ac740910301d24562020c461008103467078e4c80d3142c3d78068814306bc08340798362075c2ca406f824e4022035c3cd05e63b846d34041894e134a01bd28f21ee00dc22f80bd07d2369a01bd28f08c500be4fd84c11bba4c0a00ec65500d600742a4806f006e0a845568549066210c41128303017614ec1718d87001203141f6802f02da16dc13189530b2a164429684f104fd00de035801d0caa01bc03c803708d635fc318863d007a3efc6cc8359079a04942968bf8806f002400e806b0a9201bc02082170436452c03c8133014216dc3a68d990c6e0d64003811b07da18cc31a8eff042600dc068911322320bfa068c3ed0a16452c0688d2f07ba348c30b825f12be25f44918d6b129903461f68203021e001c8a580d107ba) (q (ReplayFast.packedGroup 6 0x4aa4139822917f507c610186ea82ff05ac2ea896d0a3e25cc6d5817f0f8907864088815233505ae4b689670a3e0f8c11c4143828605ac7fe86ef03e217546d587bf1b2e0c2c4b885e9254505ae339816b18de050c0f881e10ce614bc204868d12d20f946cb830b0cba25c417d86770b32080c87141f1828607c47fe896707c61bbc11cca2712e107c60f891e91b2d07c64b3896d18221cba0f0c27104de0bea0a1c7e7028505ae8f485b8828719cc37785b90cba25c42e9830b0b32050c0f082410bb236ac86987bf0f8a154c3c286bb24fa328c2d8852d04520db46b891072536481c0b5827283c3050c00e89710b32197437788e90cee1efc3e287550d7607c40f0896907ca496c95f893483e308a42d983fb12d50786339852f003e10144b886ef1822159c857916b2051050e4b885990dde028c101814283671e443ef83348357011c1f9417b8012029c15a8c8702f5061e0f8827282f7455c17b851f263505e66d587c50d661aec3df87850cb2166480f8adf0bc6102c2d7413b88b6061c88a4109a392118a07bc579111102b60158a08814f029c0848a1d014f002405380f706f604ec0f540a781ee029c056854302f605e444e915682f32c448f4821a81ef03dc8ec813b801205e41bd837d015a029c2a586530c96238c35a813b125905e605680a70a96194c32582ad048e05e41c4813b913a34048ab81a3027505e60f086870da623944a08de702a205e44a4417b96c606ca07bc0ad014e152c32982e51a020b2a053c0a705b9031634a86cf0d0e1b8c36986b10fbe05448b885e70736435c0bd81ab076a3372053c0a7003a0b3a053c01d1b561efc3e387550ed61b44150823901ee0dec0538b63018908e66d587bf003a150c8f48238854336ac3e2801d015a0bc415085d502fe455a178c0ad0a8e36ac3df85d1236a17642e442cf8a3a0b3a172c65903c245a211bc24f19ad06ce6d587c50d661efc3cc86590dd617741d18c050c0609546e5413b8bba192c933823709ca372c6af40a7848e19646d586eb0f7e1f143de87990d66434453681b3169a0e8c6028abb014e04ea0d9c01d0cb24c4459f40f7803a0b945cd8b0103660bc41d780f713e506ce32c81b3169a2a7c8bb8aa285cb007432c80ad0c9636ac17991690f8a17540bf82e485ef4a041d142f3803a19646d591690f7e06cc4ea933d150d0bc605685d50c96150c33f817f1735090693d8e7283c3078412042e5a3722c1a0b5c3df10f903164f28b3f169e146c73e8d4702d632b2056c0c5001202b2163c785178d0a2e7c58d728463013c39c812883131d1c96740ad943a028c1018d7324ce1e145e382ad034647a417240a3814625bc0518189046202b43d08b1a815b06243d080a3046202b414583e30b9d0a2e58f83af141d02b60518231015a2c84246842d09f502b60518231031246b433883370d06288c5068653015908c6051823112cd0a0e7388daa84bf0f9c25d42318146212c4b8419782a24bd20c4c0a303123f620c6cadf08163df20c4c0a30ce600747d540a3831a028c0c487a11d6d028e0c6819703121e84051823106fe24c2118ca51075e26e2051c23103121e840cb818d01460a0c163825f0bda09f414581ec84bf0624051819704620a0c3d0837f058e2c4424882f10756097c58a42f1832e06243d0828306fe028c11882c7162212444f1825f8cb22b7c2f1825e85c727741d58b0e858f0dfc3d08a03169e17b413e8c050bba1e6409287a504aa1812141c23103121e840cb818d01460a0c16383af069626fc2488fc0858f1e8414189b114b60eac52785ed04fa0a2e6028b611a4d08c60c487a1032e028c8f4821b1eae08c41e0428394ae0ebc4dd425f84fe1e9a0cbc18d0146097c0c487a123d20a5442b819684ff166437a86fd1de2336a0cbc6490d621e943ef819706fe24da0cbca830fe61fbc0cb890c84bf063432481890f421f4c37a82f306fe23e463b890c831306340c482ac84832be41d589d484770a0c145421d84160d0a0f1c01d126d06360c6801d03c608ec10e8b2f075e286a11dc0a3003a063428f8a2f075e2d2a10ec18d003a078c4e68295048e028c6d587c50f7a1acc868821d047622345aa888b157508ee1d78240843b063400e81e323d227320f1c0a3043a06363f3818c832f178c56f923525221e7c1ab418d831a00740518197031a147c051897b0c921f4c37a80a303c61b8449041e39b02028c0c6801d032e147c00e80a30c921a543648b2d11de2a4c5a7808d165a0f8c0f1418d8a86091c0518dab0f8a1ef435990d1031a0ebc1d688ef1b0208ec50f8851109e2aea11dcdab0f8e1b4411d418d9b561ef486887c50d66150c00e824704be09fc0c68885110e2ccc14a8aba84ff36ac13f87be84bf47a42a1801d03450876920854281470bdc0518649043a0dfc46f890f075e0b8a10ec2c70f42028c17b8eb70c9224f45e387990d62097c14540a38fce0b1c3d081a301460c5c16387a10606068c178821d01460bdc1988542866b4a4426c8f7c866726a463b8926866319cc5858b6f2302023410585b91d690c0e16387a103460b1c3d080a306050c7e2cc88d485e3028c16387a103460bc4288854285e30b1c3d081a3063d028e16387a105e204b41988ea51f6600146e980a286630b1c3d081a3058e1e84178831f863e47ec2a1811717d1) (ReplayFast.packedGroup 6 0x15e2498b311b4a4ad428c87410ef21e9496d84250b0a181c02b80dd033e1b9a0dec48d1909063628c849d0ab245820c2cfdf1fc2104c43441738be616e42a090c3012f43246158c6280df192c037922d15e901be3258173245a2d6a01dc49303f500060378009030a025c99b803b00de061464380970002068c33a864b0d2a1f4c365818d1f9e247424f811f09760d142d18700831b192c33f86ad041605cc08f8cdb0966262a04bc06f007600040c2850b190e084c116821b0a8a192c04b8061122e247c6f388e0830b00ec03780010a86321c0d1417584164b0a04bc92d126a379c47140738c96334a01dc06f001200ec9988097126e00ec04b8001126605d46d5849f0aae01ca0bac913125a0ea42a14097807600042bb891d0a860d341414061841605cc436811e8077025c0f58097007600040d180610a16082c0b9811f07be043c45f8c970309025e01d8001059500ee01d80970002018204bc03b03d6142c1d6820b02e605d408f403b800200ec0de8dab0f7e025c0c683ad0a85025e19b85ed1eae05640ad8d330e2100ee0378001007619646d587c70da2025c5498cad0aae06ec6d18a24812f150c0078aae8077000400781bf007636ac0c687be807736ac3de875f0f7e1e1432c8673041600ec04b8cdb182234944ca41bf80de00040df8dab0a861efc3e287c70f0a1acc36881e115262a346568557236e06ec6d18a9883c305a40008aaf12421fec3fb891b05a6229c19941bf8002003c000857700de36ac2a187c70332079c3688557195a46dc0dd8da3136906f6489837f11f10636614892c82a7082c08fc64b256101ce19b8a1880df01bc00e811f00e60cbc00089191202489c1038153233a33cc6494153800225ac913813f8a2e150a08fc06f25961f3c0878969175a0a0a08dc919120235544b8407380e619c4037832f003a000478240e382a60dba039c06f17ea36ac3df8785065e448c1018cdb12e101be000864b123201bc4b48073125e0eb410587d3068644448a1862109660d4a037c0e3000224640378c9307be05cc49740e38dde01ca04bc7850e3634e44304073800224642bb892e80df25b428f8001123225b41af86591b56150c2ab87c707520eb486987db0b9a44bc368888311024b6c16f80e314ca01ca01dc7850e36218408783df21b637ca01bc73f0f4d000601b800101821e8400e80bf065e008493887108003047c01b87a1003a025c01d80010baa046c03791a5210206e208dc7a1042a1f3c027811b027d01be01b865900761e8410182850dd5000601b8009007600dc3d0821504061f3c027832f0caa025c4b38659053606e403780010b2e169c35687c5175a36aa037c6730c52325201dc0370f421f3c10a832f012e047c14d81b900121514101803b0a1601bc33886ee823f00dc00480370f42080c32c81bd0baa259c0c6811e837b00dc3d087cf009e047c0108081010e06f422f854b1f2506f608f80370f4219641018967031b485c64a411f806e19643d08203023e4cc4375411f806e1e8410a82030f9e013c1978655012e2ecc08f803b0a162fd4338829b03721ee42338dc2807719643754037807600dc6438211031a493c01d91e903da147417b418d812e00ec8f4821103da00dc0c685d50146080c1638d72831b194c66681b902f30f040ea8074806f00ec8f481bd05de0c1c0f681e10cb600dc10086770f8a1acc8d44037807606f418381e10b3247a40f682ef006e19cc2a685e30c0a1e943d387850f8216946d583df00d100de0df803b23d2028c0bc82ef060e07b40f085990bc618143d287a70f0a1f042d28dab07be142c01b8bb1040105e601d91e903e207b40f0818d040205e20c6c03b23d207c40f681bf014607842a58219031a05e210cc03702f107c60df80a30baa0b2404b913e837f00ec8f481f10422080c0f680ad028607843b7850b006e080433884a30a9a38fc0df42118fce00ea0f8c03b03e20c1c0de41f184061c240f0876f0a1600dc33882010ca6324464b84a30d16014c73d41e1921a0dfc49d41bd877e00ea0c6c50b041904d6074809e80f316cc2748229026900ee0de818d0ce63f944b8807912e607844b4851d0075078632d8c9307be178c0bc901f03f61e0c20886a9194106fe19d8132837b19cc4b8896d0a3e45bc3df87851b5e259c2ea87c50d66196c7f281bd013606fc4b9830b03e20bea0dfc49319b648cc30341bd8ce625c44b6851f22de1efc3c28daf12ce17547f28247012e0a5447481bd12e60c2c8a0897112da147c32d81f0837b147c8b787c70da21f14359865b092644cc2c286030c0e11e40de81bf0bca07820c6c9710b321bbc0c686731fca025c1858c9d0abe259a0c6c6ef12e216644b9916f0f7e1f143c286bb0d66063480f417f850e40ca0b5c32f004202fc779413f865e448c10a87cf1c1e04fa08dc11b0da9025e33980970b79050e01180130445025e0a1816b1b2e47a403cc30b0ba619cc4b885990cb608442a382410bb205fc04b82c905f601e4954850b04e619dc114913082ff25c432d8599040605fc4b4851d07ca438c33b42118616174c4b3821105860b24954827314464c0497f8968842325c432d85d3040605fc4b4851d192905fe10c8211003a084c29087bb0f6200f20b5c7e702d617544b6851f02fe0c2c4b88dab0cb61f1435d81f10592))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce0c2853522be00d48ad81bb197a087c2858a3f02660b5c53481fe830b457c802803522b6087c294818503320b5c6d987ba833322241038209152e2a4433085e904fe1f847344185a2b6087c02d82d714d22424483890d0246240a006c66f0ca200341b64175877e00d40b683c082e700d402d416d8cde37dc88e836706e2085c1b6415b849612620a0c14106d905367eb825b1bfd04ce325928b111101be337806f047e047e112829680df009c19c821280d301a4037410d87da47ec0c2406f9ab637f46fd406984aa092c12c8e0a80b705d447c82091225012680285bb006b000401a8847006a007433780491ef6016c8a9850b0a4e01bc6b78801237a08b202dc035009200747bd88710fce31f48d6404980b6012400e866f22a6149c2858d8303e1016e02480350042007400980bf016a077c3d98129010e020401280231e62016c1f9880108b6110c40e405b809200d406180bf00d215b43964049806a030c05a80250042004c00e915f223243dc0248d6f0a4e04a41f9880103c901263f3803522da457c80280bf009205a41df8267052e14d46da805a809300d4009801d22da020c7ab80b5017e0084325812903b2217402482ef0bba1ea2024c6f7006b000401a916d1b0225d201ac035003a0004024810d02662ee419b81331772303c08f834b165104ce1d38b28821b01240868972823f17a46788124821b00d4024806f021a0074497410d806a0cdc337834b026625c2037c01d1e41012601a801d0002012408687e700dd043601a8049003a360c1428c870fce086a037ce9d190e28d44f340498fce00d4024866f003a473c55a820f0332178c95a806f1511012600e80011d3a087419b8f57029a01245a88b5d13ce2a6c5ad815b02b2178c38882290ed2335c3d192c080933d5c0a68001075a0d2c5758af715ea336c2f187690f0500d608f80350fce0124000864b03da473c338816c8093012401a8c87006a1f9c024915f0a4e0074000864b02e61dc435f92970bc619843e987911a9e1bd40864173a2be149c2858d83003a4aec32587d30dfa07f40a98adb15b20c7c5694049806a360402487e7006901260b980010c96003c02481ed8f9a1aac4b289ad119624a2086ccdb03da04da024d15f0a16012400e810d257607f41a7926683fb2cfc59e8c07151d043600e810c823f360401a410da28a4aec32586b10f4a043459c8b3f05fa2cf2086c64b0d621e9408f85a30416084456c82fd15a9016e28583ed077e099c138836d09ee4a5c3bc87a52576126402d8987021a26320f6c34f070507963ba86b882e701240008173003a39bc7d6898f07ca191a0b9c035200a05cc15083bf0282099c1b64173809200d419f8c2d0002192c0b982a703da07942a786950d961b3c29e898e83db36040dd833f185a0a9c32582b482e70cfc2958c2d003a04b47378567054e3c92072c2e9080901c61c287230bbd0126024803500df14d40379005078244740f681af04c501be776900504660a5a024c035000201242f68d8104fa15042724049806a360400082c701ca00740b9854b041a142c2dc86710ca60d7c2a085f31b8a12ac0b28fa1228a042c1ef8427219a04a402487dd0c961ac43ef87d30dfa15042dc85f31b8a128c329801d03fa01bc038904b219a012402783911dc63fe414f8ab881cb000432586b10fbe0392163c0010ca600d4325835f0fa61ac437e87df058e15042f980e50ce2128c63985b91b8a12ac1658eed22f50b2e2dc85f30a8244e47d090f700e20c1c8d5886a80e315042f98dc5003a091c0fe813d1a52412c7fc807117f63ab2072c54101c90b1e0008172856b1ac48ae87df18c64a44630406f87be01ba150c3bf078244744494297948e3a5a080c01d02010a163f3816c84c708cc1b642139a1a0dc20f6c893077d0406643821281bf082c0204035806a098c6c1916d0a6a040414280df03da261a142d1491319098e01a866f003a098c8a9850b0a4e07c2131c03500d3159c3378c1100d218f4001847504d20dba0f8c64b12d225ac497859b0cc607c2064c49f019104064ce8101131506fe0df901e8193363c87e83450eb21ab42d44069a2da01a42b38c1112da16648b6801d0c9607b449e89970cde19441fd8731064e0d1427e836f1fda098c85a4069933a2b143258995135201562899164806b000400e8035050a263a01ac069003a000432980350ce235ec64980c917721a0c19b805507a21cac24d8e3a8193007400089ab0bd2324c1ef821301922cac45489670502109c07f8928806b00044cc89ab0cce192c2f4803480d3000403489ab01be263a034c0011356268442589670a96155c33085990c961f4c358922d06861c8492c86fd0ef20f7c2f785f100d232b48b1819d092a102c45b88b9246216cc9428e4882470f8c5928dae823b007c08e83eb02461352145c3e322890a1e105828a850b192c1428b5b07ca48b2142c3e504810a0e2cc8296837f06fc3c542418c9644443e9834f0dea1d5c238423994522d02116c9ff05c5015e1f28056843b087454d83a9163108761d683a7157108662cc821c83db124c0f64211843a2b6a06fc3e513c1002e06f85f1001508062ac882a83e31274622863883db192c0f5c5e31abd079e354831e83c3146433083fb0ab2451a0dfc6cb097106d692a901e833f192c323834f0369) (q (ReplayFast.packedGroup 6 0x441c401b807a002400d40338bc612741fd86671bde451c11387590ea6158424b86b70d7643443af8421059a48d493c84e6803700044b78033003600040438119200902d60b88f8302e2350c77a40a58d0a095c20984192119024e1748f40810f3adc4d3408590320b02041c55900f102062ac804989260122019c03d0fce006e000896f000200cc75b80830066006c64380010cb212bc3248573139a3a9404089930ce224e4419883711e231e424f895f06560312041c033003600044c48c87000202040808992810300044e6813e8067006c00080331b06269a019c03d0002269c00d8c8700360004019898904a22a548af850b1d4a18e44c940738bc60baa036d28f09c23abc13d401b803601cc01e8d8100da00044d240798cc6157436d91e08037006c00089a680db01b4000899a80e7000475b406f892607aa036c493003600040368b570a3e34445a9406d80364734000806d0a3e269a036c49300da0eb442b81eb18cd01b65768d1115e1018e28c85590d9a06347c487e50ec21bec24a84891cd24ae43aa877b0be233642bf81131e51015e2ac80498afa3344948401b8002006c4b7403d800225ba00dc01b043e006c683900480370f0400d915f00c601bc294916d22b600041288a9513360efc182804907da015c01e836d09ee012e0368498807b457c802862b047e00ac19c8439007a012a024c305039e45b48ad8a69007a0b9c024406fa2be148c8b683bf060a01ba031c01b22da018a036c24b04a621a200dc01b0335018e1e0816d077d006e03683bf200a099c0a0889322be148c128850b00020f04523920f06da463431e84f309ee06ec00d8a950ca201cc2a78691133617cc2a787d30eae121c22a8063021e4a940e44073a51630dc18c84ac80db40141df8267023e0f0202bca59150a29dc3278e94809719bc3288ec106e1006e326864f16750036402845e8003006c006800112e901262ab80028037002400d40358c961f32012cadd0226274a00dc01b001a000449f401b806a00347f2801b23d200d400680011222082449483ad014a0d0a010c3ad02a5006e0068001003626b4006800100ae26aa00dc00d006a0004488400d803602fc010866f006a003419780251b063bca012c0250042004c01187a104421f3c0958009017e02040428c0b243a29ec7f740258a6a19bc0b5400d803602d401a801323a2030405f8025004219bc0248d83028a454c29383f310460f941ca800c8093012c01a801b028602d400991d1017e0204010808300da04bc02481df02ce23a46b082591b91012600d801300da012c01a80b523a2030c0608025004609441f980491aba21c411f911902b6021c009802507e6020422d81fe80db00d400d80c1017e008c29a823f052d012e00d80350fe9006e33791530036127c28582b0803700d4337804b1b06454c293804900360324285865112d2094403985d3061e2f94921809322b616242c58691237601b492f840080e7046c03c80730942261203cca8f166e2cf46aa85831b1101ce4c58959065603dc039401b865e01e43e7801b042a1e82064c04b1b0600d4337814d093e454c285890d07ca166409984b501921d4c52a875f1b11053633791530a4e00d4482411b84124ce206dc3e7048102466e0925a80e30824885404b8122012c3e780090cde454c2858969021e46f202bc6610bc609fc3d3860504aa08da025c057012201c4497866f22a6142c4b4897107ca012c7aa4071806a23ec33791530a1600d448283e525760d341a588d90b55015e03891e9012200d402b896d12e624040b9814d12d1015e048807122be142c1288057126e046c4c383e5033d015e01a915f0a16094402b80db127a457c285814d126505d669d861f1159036e10480db131a258c1f283a72221036e06d83a712b205361f28da509261d0495e842480af242414a814d14a6296c42f8056829b241447f83a7257502460388035029a0cbc3e7809100560cbc337853500350536038866f006a012414c91e90a6a24bc4b6864b12d625c44aa859906561cc2099c6610cc629f2090c7a5233e161208dc3a712b9036e32580db03760f1417791ec81c7496c126875880f30cbc03c813306b611cc1b7927106e2032c0a24079865e01e2038c14d0cde454c285807101c6261c4ce83e50096336a071c5351322267433385e9008101c608d803500e20cbc8ce832f0cde01e63d087cf0242038a038c0710a6a19bc03c9152823701c433791530a16046c48c892f186a25a208dc66f22a614d44b680798a1600d44b5811b12e2198c2ac87830b320fec3af86a900f105ce28c8968829b080c3d0817282671c0c00dc37106de491400d410d94d20fb207bc6610cc630c206dc64b254901c6004915f0a164014328803506be087c65e81751dda012409983c50ff2468c7bf860f0c1a119407b853500e2066416b84ab14d245ec1f681d923f63e8c6ff8fd11fce3e1c79b80db05b20682038c03522be40141e28f7f0c1e194407b8535197a3bb410f800106be016c16b84ab14d245ec1f686e9021a3e1c27b80711e6d03de10f85290ace1eec16a840305ae03dc0014133809205d401a821f22be142c8ad81850a6a04cc0cc82d714d207640a68305001905361f691fb029907662858199006a087c27b810c8333081c1258209152e2a3c5fd8d9b0f21) (ReplayFast.packedGroup 6 0x123c4d383e30f2d00ce002843d0e9a0fb401985d31466184430c8ef91aa500ce23a86570d02142c3a68a33087a049c1f68033131a26a452283fb1ee500ce21e848f00da26244d183e1006501b68fd909a800b029c002892914661d3448f891d124a45343ac86ad1b5e248a002c43d014e01d4097806d000a028c03989ad02b2269c18a808d087a0f8c0b68dd321ee1c540238eb082db007413d81891dad056600e80a7007901ce097801d014e001401e808d014e123c7ae89a6800b01d421e812f00da007404683b10e9a4c2409680050d7e05b4499834f12d201cc0ac416d80ea00743a6812d011a0014340850b14660ec40898cfd1269056623a86570d02142c3a68a33025e00740ac8d81131905660ac893512760f841fd8cc1228d056619483e11d4504be1d880a702b205b4488812f0e9a1b2c482864d0d2905b6101837902da28cc340874d08ea04342858d5119fa24ca0b6c0a70146002449f4159811a10f40ac80a700ea19340b689110e9a24120b6c16d030a1384661418599623abc69f416d84b6330c4268c9882b302341d8843d014e01d44e3869505de1b2c097825b049e05640b6884d1d5e38220b6ceb504c237620accd1d0b8e3ae2097c91114661d34483914d1209029e33980a3001201d400080a702d9035e3a990d10eb21aec2f1869d06c216d203acc87014601d406b410d826a007449a40c380020612058c001055a2f8c49f4075817a033c2a48001025e11d4318863701620e7c3a18429018643dc03a801716120acc14640c3800204bc23a8c87019e18dc058839f085215243188743017a030c18d8beb04ed030e086812f190e033c0588a330186329c6a98fd319ea36e2086c001025e11d464380cf0c6e02c41cf84290a9218c43a1874d017a043458480c3224642e415b9178816304bc6438001146602f406780b102b217d46268d1d14ba1164079cbcf01e5056651980870e1620d40ac40c3800217d46268ae2816304bc23a86310ca21524348812f08ea18c40678c87019a19442a480c30b2244dc00e800114661d340868159080a021c0158279057602c20accc8700020662086c0bd019e04341fb8320818704bc643868100021d342a485890902030c00e81330325030e06680bd019e030c18d85f9064504be64380a3814604ba099d2a90265035e06b854908ea18dc5198001190e066c64683a1073e056421485710b22204c0e8856f05c2329c5848ae28337321c06b8a33080e00040c9c00708b1035e3a685492552035c9089293003a04ca06bc4750c6e035c41a819281af152406b889883274aa48f98a330002101c0cc40d7a55215240008875032606b407680d7193e1c3413a4199800e0bfa0cac92f000224ac49d8939077e0bbc182830f062a090c489805b043e23ec6aa80f9045e1e3436c875104b9064695d893882230074088418d93f2178c4fb4185984224ba0b9c92312720814485412b81c20702027c12d0256013c218417182ee1e7494c416b813622aa07dc20b250203ea0a6c683191645f2088c001022104fe33185dd14d504d6000894902d600244b54127932626544bc8985132e0f9424781fa808b004400e903b24fa164c09380450785049e1f68025024d03261ed814d0191049e2de83ed0cbd028e00e8126802349f481d83ed0b2649f42c6868f0a92004405181712076197c1558d23086a04d43068673077e000463441358cbe1834051813f0a3a424c1df800116cd00462c6868f207649f42c98011026a05c41f6802482e307149438044804b009415541358022080c2c68549207649f409a81b702e205cc5108a2d183505ce0b8903b24fa04d40db8011040616342a48e6f24c6479c11c81730f1a1b7c1a9800106522e320b9cdaf188d05c609a903b24fa2cd45a08171093e097c3ac86ad1b5e2d6a09ac13516ad05c681d858d0a9239ba09ad03b0022080c2c6854924fa06dc51d8c43075e127c08984bb0eba1b7c1a9800106522e8a008d27d2076004409a81b707da3f942c685492076164c0ea812d1cde01d47898f15083a378207bc0f71ffd04d62c9802524fa40ec1f6915b055500966578d228023004430686810b1a152493e80110c1a40ec1f681b7025a39bc78c4011a4fa40ec1f6858d0a921a3c2c986190b6e06dc09a80111fc605c4155884d24220b2489480251e2905c681d927d036e0fb42c685490f5639d47378f14826b18642db81b707da04d415587ab1cea39bc7894135a0a63f84426921105923b4c09a8f12802349f481d858d0a921a3c30c85b7036e0fb42c9841d0822004482882ab1fbe213490882c91da23c3c09ac2a5069e2a6a008c58d0a9249f42c987ab003204d42c6868f0f56006493e8435207606dc1f682c902e200446ff8bf3184d05c687c859282db00044ec416b920e0de449a416783f20e7a0aec01725f9056e7a38f4a829b107420a906c804b009454d4145826e1e0c80f41378bc6199486886a9246a0d8409b41439c0a3fa420e84111c0105060768f44827f03a464441278002049a099c195032203f4971412f80023eaa08fc64b228a499c33f83df04061b040ae411b836a4a4208cc64f075e19fa080c9290502259207bce8309b9032671584111c5d03162e985c700ea0c4416440c1931a143c4cb4087880e101405e82f4807b4cb4494401b8ee2178c35f40018036))) (q (ReplayFast.packedGroup 6 0x38e8a98637021e0d6432b8681195e457c2db817315fe2c145268b0307f605ac0718afc82d7454c31b83590c6a33e43a7816a82e7043c8a98635195e457c0b98cf90e9e252c4a78949129a048c4a24173a2a618c48af817303b229a40e441d9a2be05cc5c38b89195e2e0c5bb8123130e321c0e4c1c913dd05ce34085b722a618dc08783590cae18c4657915f03b2252408986810b6e454c32b915f02e627dc5bf8c870332252a0b9c11302e627d45be8c8703322e5a0b9c50f07f61274327859902e60f9452f824d068e19ea0ecc11314d226cc4fb89f102220fec071c50f07ca038a0ead15f00c225420e4d1530c6e043c1ac805722be044c4a341119606044c4fa40a38146044402741c187521a520dec017230d06e6029813c836f06dc7108253200106de12782be836b174c2db86c28323144c81740618a260202022c961036e01840da895f0cc2192c022895d0aae1c82030c96100c2255c0db819112c61744330804512ba153c2ab869b0fbe17244af41b78bd22582030c961008a25744af812312b6018408f852312b20114875895c832301144ae855700c2142c022804912b901864af811f008a25740308559195e256a030c19112b201844b18045166225720c8c1b700ae047c0c883df0372255c2a587671e0618ec08782bd0042245a0dcc3e3032301144ae855700c2258c08d896080c3047c340811f036e015c2db805b22be0642022c955023e011428585270a4a25644ad849d0562257a022c009008a2aa411d4045808a25648a4895e808b06dc02b81b90a8e047c293895f00c2047c02280ad12c506e64ab828b12bd06de0048954836b08ec004922283670de402d41a19ae64c9402d801d0416015a08fc9650002047c4a0419186f2250208fc37b06fa030e02b801d00b502b60488045015a151c2ea8e6b0baa1d0c2dd81b8815b02443f386510a8e3404000800712e2064491a40918122360c48f4091815a247404883e5203e2492056c045124e149c49280ad03ce1e0c80f83df197e1d9a056c92512360f8c8524045808a00142db805b00020de448a40458ca215cc1a085d3000201ac6c185b700b6030c09a80ab06f20c3c5f2894f018a0fec03480ad080a0edc728858b00890416034805b9216016c08f8105120a240c0cf80db00ad047e0cf80b11216243402d89031b5e1e0c35485352342241a02dc19f020a242c325811f00b61f4c37a8cdb1219047e08f88df020a242c325859b0fa6068400088fc8343067c02b890b0c961ad459188ff093e1a0c8b98904823f067c02b890b023e28c447c411f9216166c082811e814700040514105820a067e0048900820b015c1d783a711be23fc0d081051212242c328849b1206067c45381b2833f067c48541b3a1d624120d0c057075e237c2a483a711fe1a0c1d688f91216041415e93451206067e487859b23ee23220cdc00900ad04ae0ce812a83330f840de411d8a9a0472051c673014506560008c20832738d41299010818b4a8406240ab815610a473241918b32178c3ef87e10fc61e1437e86b3203e3df420586028313193c1e34185a03e1e143d2878321a2178c91a81fb25220ee4302416d86a600041948952814705ec051412f8ce602c202bc93b025e05b429a8195127a061449b8493126a350402b4185825e05b40ca893d0a4e24e449d81850c6a19b4663893507be42920c2c12f234e05b60b689351266229449c83e5030a1e2c3658dee830b24e46df893282db04bc499893902da06545fb893c82e7496c6e08dae82d724dc498804f127e24ec091816a80cb0f9c2cc901f00ca1e140d9416d9b0624da027c673009d05ae29a893482b333fc66a901e825f24fc027c04f0145043635f83fb233104160518009016101162c380450c2903ce4c192ef11ed00462c585870021029e2ae86db17f502365528a4d1482082c530405b80b605ca00fc01f1d4d01e62a785d502d501d6000895280e743e4908839880db4b4c912810480d700140368001134201ac5ef81e280db00cc002800108ea18dc03683b312ba0e7c1d0842921d2056a036c03300da00144b684750cda26444ce868107f6142c1bc89091b02267c91a87e10df6138a036c06d000a24da036c005001225b2027c00102f62762019c033014600044a9817b129900ce000803305462524002894b0ab201e44a7403380022534002921500170004051817b12a5001600080a7000a254c51986810e9a11d44a4850b128e195c4a783fb093a00cc8a3912d0ac21d643a986b70d761d7c273894d0b3232841138421001616ca019c3e5129900160538075000a23dc51986810e9a11d4476850b11d6195c47983fb11e20f947b94005800a00cc519874d009e25fc4bc89770de225f2027c03308ea18c42a382bd006611d431886810a161d345198075009e068c036832900e60aa4493898d132e359410589a480e700cc0278075034601b43a684750cae1a042858a33011a01cc4c586bf0c7102364c292bb132501ce039891d0bc6037c4c4407387f6044c24e80d7096d01b6340850b0e9a0644499404f806611d431b86810a161d34519807500020d04004810d244e26dc0278007053603cc036404f994e0e8407e804e80db17cc843921b16b20f7c61e40338146002405180b10fce029c49f89291462269a002c0050066029c05191e9135a) (q (ReplayFast.packedGroup 6 0x2f3c32f40118012015c008806f004a0d048a986350d0232bc00d8cc709a23d240208bc50ace0ba420280a4803700940088caf01820094008806f0682006c0108c87025a012a010c025002201bc65780208097291478a4021978a159c522909c802301bc1a091530c6a1a04657915f0b6e01cc01080110efe13440208f490e120ba420280af00950046010807700e6082434085b700de0d0400d91530c6218d46438cc700220194096821f1e0e106c6ef402180ee01cc10486810b6e01bc1a080210036454c3188635195e457c0318c87198e0044096821f1e11018e1bc8135100e200c4a5812300c625143b3894680e701cc3404077811a1a02037c68100ee01bc046d15f0b6e25341bc890a80ef01bc01289a480df0094037915f12a247a48af8caf0d0201bc2db8077179e0d0410f808d028501be340837900de01ce2db805a80df0de419480210b320f7c012801b121e01bc2d4878d0dbe0d4c3f383ad004a249a037c0210b320f7c1a588ac804b008401283df00de051465789930ab601cc657899280e7008494887e10dfa1bec03785e322a6195c16683fb015a3df2037c02507be008403780730236154c2c6903b0a8e0fb2039d15f129901be01283df004232bc8af85e300de236c80f406f971e01845cb402580de457c8a9801b004a008403080730121029e35888c4812318d45cb8c87198e27d45c383af0a1e18e2039c02107f6156c415406f804a17fc0108681195e457c2dd8b8f0fce13bc55040258bfe193c010868122a618d4657809100e6178c01280610082038c95a806f075a1f9c57040738eb61a02012ccaf22be009403940918042006c34091530cae18d46578091014e01044c380c71896034644b834b0069031e1fd80d7018d01067bf8040806b04dc01a40c78a1e3a62053d15f0d02454c01083790122006c31a8caf190e331c05340ad86ca187c27540a78bfe0d04096805b0f02021c13480a707f6264c0938897041602b2053cf0b06ca3b9a048c021195e457c01285e300e701cc04890b32142103c72f40918122424420a8e448123103420d8e4e80e71014203805500520334309814b06ca3d847bb84171ee10156202840700560362020c0c709a10086657801b033601040488eff004201543f38af280ab32bc0cd804101223bfc00d802100aa193c039849303222652039c7e700e501563f38ae680430eb4010815318b100861d6864f0042314c632855900a902460cd801b22be02440108b9f06f22a12048c0410336193c657915f01222a0453e8a63014e0e9c14940a78122454c0208a81149232bc53e91e9121e15648af8a630c6e299c0688cf10b950246020819b22a6195c657915f01222e445cf8b99154e156410490cb23d22e92048c379033501ce02089cf033501060cd834122a618c431a8c87008215140399173053901ce8a98635008233e466380510a8a321c0cd8341195e04a401392cf179e0a741e080731346024410581428023194472885d317ca0c3c008861480cb1a042db81788083262c643819b0036454c0328c8711e60ebc020815312fe11ec4924065833632bc6298a37093a143c7c64041875e036a00dd1530c6e043c1ac80570c9e029c020801b00ca454c31b810f06b218c432886bf190e037c1c68eeb139e2674149896081bf006c4bf80a70036454c31b810f06b21afc6438041131606644ce40a7803601948a98637021e0d6434080a70b6e015c1bc890c814f043c8a98635003633e43a789a9133a2e744bf4041995e265400dc681003616dc06f401b995e006c05391530c6e043c1ac86810c6a043467c84d107be01041a6834f2222264a03bc07702820f12086cb3701c730cc2dd8c2f0fce13bc5694041968e2d1461f811a8037043c00d91530c6e038a00dc0df1dfe029c032810f22a618d43278329003601043a7898700c231042cc87308083006c06f8eff014e454c0878635195e01042688567179e0fec0af8c11215501064c380611832048c620401b869e037c77f810f22a618d48778c87014e18dc1ac865711d6006c0208e9081bf016c087915300ca18dc1ac837900ad029e08880df093a029c643864d095e01948a98637021e0d6432b8caf0652044c1bc805b1dfe23c400d810d0b32224206fc0a7190e32bc088811311d9029e03291530c6e043c1ac8caf01be05ac49b817314aa08bc2ab80a682e732bc77f8b4700762d120b5c0df195e05ac77f89911326265c01dc3e5007505ae0d9806481bf037c0888065095e06cc77f899f148a0782088d1530c6e043c071c35900ad02be05783be81bf1bc4030899a80cb32bc8af80e302d607240ea8173022627c44fc806500c227ca032c0e322be07540b58173022627e465789f1031a07248a98637021e0d64088865700ca27b423d80df138505ce0b9915f128d075664380e3039232bc8af894903aa252a0e4d15f129d05ce0b5864f01c6043c8a98635195e457c42a8cf90e9e13441ef8173172227dc5bf8ba517320ebc2488e6d0b0105ce8a98635021e457c3a78cf910aa05ac0718657195e252c3278173172627e45c08bc5119905ce0b9806116f105ce2f184910aae44d20b5c0e322a618dc08783590cae18d48af8b05160e178c0b58cf90e9e24dc57d8c3f19bd05ae8af91530c6e043c1ac8afd22be454c31b8359160a32bc57f86f11605) (ReplayFast.packedGroup 6 0x29c3f3834b006a01ba056cf1f1e2e102c791406f934a01bc4d140358002082c48a8927006a2492055d1fb0601029e2db8004814707dc0b3409b81aa05c200fc54b003d0266260818b16d243c48c540978b6e01a2048cd9900d102362db805a804303840104089817a07ca016c1030059020e2a3807680ff0d3c44b400d87da014c1b585470baa003203ec8ed0942239447688f111e60ca4335828280f738f41248594807b00f40dc4079807a0e3203bc03d0d2100fe01e803f027901d633680739b32016a005c00b018501c6325806e809f0074005819e807b1954328804f007901a6051803c80b7002c02d40678aae4c12010c19d05a204ac34b8020807301cc0c2402180e61142005c001001602dc034400b801601c412385ba8017002c01c836504960084123800100ce121479c920106ba015a033c00b00720d841278193038a413a01cc00b0042000403b80671dee34740ad80791f4a07a47868075052a0ae475c80d3007243a47c7407580ee019c1238ef7043e002403a407983760f0403ac07700ce3bdc68e824700e20c74010819300ea015a03bc02100ae01dc70b8247000201e49008ca7000e404203cc15b001501de004806880eb0abc0008b65000d01c6034800900160df401e800b12de25c41178069000202dc14d82ed00ea14d44b483e500e101d64b8896b244236b407c879112321e143aa90771b5e496c4b3854b12d101c62f4815880430dfc0104069848e01a2005c00b0002250a005c00b0ce600840cd400b848e01d40058009025d01a6097802100ad002e005896e804301dc03d807906f20d041238001129e2534038894707ca008448a830f015603140db874b00d101c6000837900e2253c29a8083129101ee038800106f2254403c80110a16253c2ab804880f3091c0ca4071848e06541bc8001129600441bc80011b06149c4a4894700e2253203bc37900e9012e2938010807b012c4d0807f135a00f45ce8982807b269c03d805700ee25d401e889d008a0e9c19585d10a96193c2cd80790c5a1f4c2e181dd1252080c18782fa80f301ec02b807712ea00f444e8045074e193c47b81190d0e060c36f86e3035247a4494403d80ee152c03d80570a82269c01e88f7075e28c48a2810b015a24a201ec9a70a8226b4025807b00f2003c01e8101024901de03b807b00ae01f447b83af1cde193c04680890baa25d403d805700fa23dc1d78e6f0c9e269c34386df02da08244888307058609f427285e91355023610180ae80fb0234025800f02020114494807b00ae01f44c7864f03822f0436586cf0112153c29b809103763eb429e409180f6015c025808d1252003c022810113422f0403e864f0a6e07043688fad0afd0236044807d084e03fa044c13900fb01f413e804b131e26848fa89a680fb25d403b898f009601ec02b807d040639944d3820912220c1c0b182c11306025c04483e7051e0d4404c407d92ea01dc4c7807b00ae269c2cd807d060e02441d788f710d602344c185d307ce0b14044900e8123263c03d80570c9e1a1c58e86df130605b44358e6e811b26b40258cef134101de03d803d00f6015c04689750c9e4a0403b408d925201ec02b83ad0096193c0078e6f015d012e03d804b011a024407981391306269c01e859b0dad024602581391306023447b809112ea026c4d3859b014e174c4d683e3088e35142d240a78a8a194c97f8e27208601140a8826b1a2e213421c802b24a1026e4d3898f093e023403d8e6f00961a8c4c14099930604e422591e6809702444ba807b00ae012c04d8929134e060404c409b83a6151c17d85d5013633941878307038e14fc07a868d0211012e2a3809112ea01ec02b864f11ee0ebc058804b023e1a0c4d3859b014e17546809173131e04b4667820912224714000808912a60ca48d981bb0cca127c227817c814f269c058807b00ae23dc1d78929007a029a025c0b1009624a447b89a700f6015c1d7864f041602ba025c0b10a8e01ec2ea804b025a25d41c488f7012201ec02b815101661a444d38ccf199208248dd8911039a46ca059d0431995012e2ea80b111ee02448b9904302a2332c135804b008102c647b809100f6015c0878e6f134e02c402282871252175486e9173073201040cb40b1821e01ec73789a70b3635ec4cc86530a8e340444e803d135a169c3c190d1027d0246048897500f61f9c05840af83ea05b2056c42707be02ca048c07b00ae24a41d689a704060244053c16d0e3e1ab40d0409180f624a44d3897500ae043c0488e6f1af626640008c1512a50246048809981f60112048c1cb04550236643897480ff25d46c0807d816201ee004897480ef24a4022810107524382039c07700120004039817b11460dec446407780e6000403b889b11060df400e886480ef01cc000837b113501ce40a8073108a0044293800900f6074c2a4813300fe01f403b868310f60e4c1fa8ca5029901ee422800900f6015c008850b02de1faa03dc073108a0044293882080ef08d45644073905e211400480110a1601ec03988210a46209c250855525ee1db437d9161107901ce02b807f00f622bc3b986e30022142c5fe8c810ca2044c224880d0fd60e341f0881a80df178c0534065879211bc1fe406384e60412025c54b0131010695481a721ed00960bf800e80430eb410c401b8e0e)))) (q (q (ReplayFast.packedGroup 6 0x16dc0da8eff001201ac48c850b12d60eb4817401f800625cc0248971003e25a41f281fa803f000c4b88973000202c44b583fb005a00f400f90a91ec6136c982402d800601a44b880b112d60fec293802c8093000c4b74043932e4c144ca4041812a0f945ac403d802602c45e791d28073000c03480b10a4e15140a78154806b469c03440119b0601a2005c00312d1002603a8068800701a401c805b006a000c008838f134a01a4001805b002200d41c78039131a01a402780030012016c0088035071e00e43b8800b0a160f9425e87590d5a21843f38926807301a402d80350012002c008850b007a01041f2803902ea0ebc4774041808601044d1404380b600d4249899a80830024478800b0c9e0ebc0f5403d80b6000c004804f007a1f9c0d2403d80b600d400189870926002c32781eb131500c61f28dba801301a400183c103a606ec0b4800b0022142c01e8079008614a426b8041195a155c3bc877b0efa1b4402486f30eaa1be43598189015601a424980110a16000c87e8009083e305c73f844d0e0a0374018808f07760192020c3c1007a074c03c8041009a057c025404d8782074c0018987007a01e41f2830c809701a41e081d30006261c02180110a1643f43ac86b32145011633086631329010e0018041131a0f040e9803d00f206ec020899f00d200442858cad0ef21d5405a8980807b00041e081d3037601040058045074e00f40208951129e01c44a6403d80160e9c33283b3007a26744cf803f81a2266a01ec0690016193c008850b21f6353c2499212807301a424980110a160f946548779024100262be8d310849000e0048003007e00e4890804d111e03ac1de4009801200e63f3805a8013016c01c80091b02249a004c03900d200fc1ef80030022002402580b10a162494491891f1242068c1fd84930182107a01cc00100d200e401e85b7016500f601f80030012068c02b83df007a01a40258003007e0f7c00480570346193c05881171336264c45a89a2807b193c4d2910f10c100e603480110012015c3278003034600fc25f804b0162018c88e8df7085634842228d8102be0184201806d0cf200f43a38245008600e4028406d80d200fc2158003009637dc0588475189a18dc99583a1008a30440a88f9880c701a4008800900ae193c00181a3016200fc5e784c907be012c2858da302be0184031806d07f6265c4c88cc512f101b656289a9133a36a44bf40639e363b640bb8fb880c323cc47688f5116a23ba01fc061007e01a4001804b016207bc2b3806c80c3018c1e2806900c6016c23a86350006002402580b106260c5403092a90f12021c0e2870b0732159c0af8c11015a3ef476e92e51fe50186034805b062a11d431a804b016201bc88a806080df01a402d90050fce000c004815d046209e2031c06900b61f9c8028003009602c488e844505b6101c1df831500da02c416d8265006600e66088db0800701a401c80030a9a012c05884750c6a134c031806f0782073c09d842f016e01b660880a480c701040348039009602c4030c5671822057c85f40419b02016a01cc03900b500fe7bf83be807301a4000854d009600240588c110ace015c0368069002219e46cc83bf0fce1f641368db100a2010a001c0690a9a012c05880390e86159c02d8d7d223e3044001403980d215340588039200a01b423a8637179e016c6be911f007e10a4019806100820d8c21b406180660e7c02283b31c69014e6f583631c5500fe0348039200a02c42a6806d02b600ca01cc069002219e4039806901622f3c1ef8009009616ec1238d7d0002447c4eb931900ae00fc1df830704ce010c0288039133626944d18061132500e6105892700722492028c91504162532021c7e9129a2544774894e807f01a400886890a9a19e425f87e7007d01067b484131edd007e00992d3244a133a009c0690d0201a42a6854b01620044009801f22a618d431b866f09a2043c02d801d0b6e024c08a84050556010c87b81291a0603f41d080af228a0f8c02b81531235007e034801301622f3c04680690a961d1c26591530c6e0d64967854d0022045433792eb10c60f7c00f911f017602e46818161074a4514057401f80d21514008854b0162454c337863706b215340ed805702be25cc327807d1972029c1778165193e018a009c069003e132c1b98012803f01a465f801e802701a4008854d0a8a152c05883df09861d1c00991530cde010410182230b6e057c02b807d0c9e25cc1d79111012a357a020c06922a619bc2a584c3002602c42a683df00221514347832d008210a4031805705de193c02d85b7018900b64b5896d12e608044b7401f816213347a484d10ece016c034801d0d02007c426826f04e2216200fc0e5055500668a9806880270064058801309a2010c2028050802701a471f8053009a216417784cb0a9a151400b8013002a007c00c802d22a5031e85590bb082a395a016c06907be02c400886370cde00b402b864f032a3bfc062c15f12e601f41d78cb880a3014415540c3800e0c92060c6f9145502de17380cb0e3902d61f0851921f902ce2e88d84816314d403440afa316025483a907f08224212053cd351b92107405a406f913235f4385403580d2321c00e804b2612029c01a87e7034601bc68d8001131a262c44b8946806b007402b804b2612) (q (ReplayFast.packedGroup 5 0x6c05e800301de02ec75080970379006e0008009017200749ab801a803b009c052814a8037007402180030056006c0d5401d803a000c015801b0042008c20b841103563ec2011c01b000600740158fbb081606ac7da4021800603bc07380270172007403c802b002e008c3f88089004a006c14d8131012a00b4010840b03560172010cf651db63c7482c805902ee008403e848b011d00b620b84110af600b2044c595262a0e82016c19d0536009c00b808900ae261c01281310132028c04d8f0f04d200b2051c987033a026404d8f0b06d2012a04dc19d0136044c9978ec323fa04aa04ccf591d123b9c17c843d038502262878513130d01e600d8003017a00ac0d580a5223201de04c804280bb425c78a908b20aa3ed476a805d08d205dc010404388a6010c836840d20c5010e20b841120bd006e0048013003a1654007c06b09260192001c01b0006025c02d40038056005c01180030fe24a24001801b0b76003c0518272801f02f401591190556308c00d80030d06004c007860f00ed003e00d85bb003a004c2ca80bd000602e40118309001e004c0278027002e006431a8e768037197c00d8c228007010c05e802b223200040014043800202e400e805b012e036405880270296004c05e802b223216542b48007182203dc03c8042803b00ac05e801d014a022a00ec0ed003a022400dc0b10035022661182aa803b03b4155801d18450216063807980f2392c2088e5a80f3107470a401d81da0aac00e80e9011200ac00b80a90b75007601580bd01b602c404580f101d2009c01180a701ba021403c801d016203b400d80971a060aac1ef80190c6e0e7c0d180a7015d01e607480f1004e008c01580db017a02c404580ed00360aac00b83f1012e029c06e80851a060f7c00e81d100f20314057d145015d037607680f10852061a06dc0ed01b302f40158c2322320aaa061c02b0a92030c61180170b2a074487b82aa81af03dc04340c382ae1632001c003018502be00180ae8133000c04c402f800600ba06ac0030315034e00191d6818b000c54540c1800610fa02fc00300bd01a60aa8068816f000c37f40b59dfe01a2003c003000d02ce00192e0815b000c79640a7a2be01a2052ccaf00d102563408068812719b4034408f80062842046c0031801021e001896a80fb000c50b407580063022039c00317fd01c600181d680df000c0ed406d800623a2035c00312e50196001896c80c7000c4b8406180063032028c003128501360018b728097000c5b640478006300a018c52700d100b60238c230479007e00180b112d20f94018834d02e900260018069009e016c02b864f003e) (ReplayFast.packedGroup 4 0x144c2ac8017009a01d41b083630b3216cc3b284e8802f010c67a8574801b0184249808c801302d4001807b001d000e0008003015a00240088087000e000c06680cf0182052406182450d8a0142004c0b1002600f40048001002e00d431a84cf2422003406a80c8802f02b4001400d8006003401a8637017a017c1d0400d8026133c31a80350159002605880b5009e005c0048001010e00740064009812a005c004841d007a0d7c00d8f3f04d2014a00bc03d0002000c00d8017016a02b400ec001207601ac4a68e93129d006e00980b10141005e7b2836320dd00362898057008e012c01f808c800f143c0054003814a02d42038007001a034c87f877f002e06bc0008003048a1b144a4894f12a202044a5401781663044042400d800e101c05380190c6e005c006854918f5005e0d881ad0a8e0e841f68076801b101c00380a7000602dc122804f00e2189407880ed04e60aac00692ce800f004c00e8001002e43fc2038445000d005e05a801700423234004801b023a057a010c013003b01a40d885708037009481982890c39005e01c806e800f001c06b40039846000c00b82ab23a20aac236800904d2025c13885f30036007490290a1211640642d68060803b17cc208909116b2143c28c8c5f0022021a00dc5f30816105c02090b28007))) (q (ReplayFast.packedGroup 3 0x51c0148149019a40fc00a80b9013a027c2ea87c3010614a2002c0090016016c0038093012200140318065009200ec03540098162001e02d8007012e018c019808707f6002402a815a80133a2c7b44007800a003c035806500ce018a002c0050092016c04b806b00a2018c027805700fe000c01880110a16021c0058049093a0f940df80628007016c0528087000e000c031804907f616642f180370c05001e05a806a800702940008003016a013c004800d0b26165404a8e3d003233d400985490c6e0aac426808704e2001c0218077020e02ac02e400d801a005c02b804700e603440254017801a0114249808707f6) (q (ReplayFast.packedGroup 1 0x52406580cd017e11149698cfb000e063c148854d0a51001e002814700520524066808b000e005401384df088a4b4c67d802f1a6e01b2003c003000a) (ReplayFast.packedGroup 0 0x40278003000a015c024850b003e018a002c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39895 : (runProg 6 (evenMask 217) (s39895,get4 s39895 0) p39895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h45 h46 h52 h53 h54 h63 h64 h76 h94 h95 h100 h104 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39895 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3988 u12 12) u76 76),Z7580,(R u1 Z5 1)⟩,⟨Z859,Z4970,Z859,Z859⟩,⟨(R Z1813 u100 100),(R (R Z5633 u32 32) u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2888,Z6799,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4261 u32 32),(R Z7791 u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u53 Z1032 53),(R Z5173 u115 115),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u71 Z2021 71),Z5972,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z6899 u52 52),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4755 u12 12) u32 32) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1213,Z5320,Z1213,Z1213⟩,⟨Z2237,(R Z6228 u52 52),Z2237,Z2237⟩,⟨Z3501,(R Z7077 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z680,(R (R Z4856 u12 12) u76 76),Z680,Z680⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5461,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6516 u104 104),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3763,Z7300,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4011 u12 12) u76 76),(R Z7621 u52 52),(R u65 Z28 65)⟩,⟨(R Z913 u114 114),Z5010,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5736,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u57 Z2946 57),Z6831,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,Z4334,Z7814,Z296⟩,⟨Z1084,Z5213,Z1084,Z1084⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6030,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6931,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4777 u12 12) u76 76),Z483,Z483⟩,⟨Z1232,(R Z5345 u32 32),Z1232,Z1232⟩,⟨Z2269,Z6292,Z2269,Z2269⟩,⟨Z3570,(R Z7158 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4887 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5496 u114 114),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6620,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,⟨Z3823,(R Z7397 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4038 u12 12) u76 76),(R Z7665 u52 52),(R u65 Z62 65)⟩,⟨(R Z967 u115 115),Z5058,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1928,(R Z5776 u114 114),Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z6860,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4530 u114 114),(R Z7847 u104 104),(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),(R Z5240 u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2166,Z6092,Z2166,Z2166⟩,⟨Z3372,(R Z6983 u95 95),Z3372,Z3372⟩⟩,⟨⟨Z538,(R (R Z4799 u12 12) u76 76),Z538,Z538⟩,⟨Z1288,Z5380,Z1288,Z1288⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6360,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3653,Z7221,Z3653,Z3653⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4921,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z5537 u115 115),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6706,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3860,Z7483,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4130,(R Z7770 u95 95),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,(R Z5096 u114 114),Z999,Z999⟩,⟨Z1975,(R Z5845 u115 115),Z1975,Z1975⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6881 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4734 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5279 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z6160,Z2207,Z2207⟩,⟨Z3428,Z7031,Z3428,Z3428⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4821 u12 12) u76 76) u115 115),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1346 28),Z5420,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2420 63),(R Z6444 u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3718,Z7271,Z3718,Z3718⟩⟩,⟨⟨(R Z810 u76 76),(R Z4946 u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1723 36),(R (R Z5602 u32 32) u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u53 Z2829 53),Z6740,(R u53 Z2829 53),(R u53 Z2829 53)⟩,⟨Z3883,(R Z7541 u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3992 u12 12) u76 76),(R Z7598 u95 95),(R u1 Z14 1)⟩,⟨Z879,Z4977,Z879,Z879⟩,⟨(R Z1817 u115 115),(R (R Z5640 u32 32) u114 114),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2905,(R Z6804 u52 52),Z2905,Z2905⟩⟩,⟨⟨Z247,Z4273,(R Z7798 u104 104),Z247⟩,⟨Z1060,Z5194,Z1060,Z1060⟩,⟨(R u36 Z2035 36),Z5988,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 Z3197 126),Z6910,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4761 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1220,Z5325,Z1220,Z1220⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨Z3519,Z7091,Z3519,Z3519⟩⟩,⟨⟨Z691,(R (R (R Z4862 u12 12) u76 76) u114 114),Z691,Z691⟩,⟨Z1447,(R Z5468 u115 115),Z1447,Z1447⟩,⟨Z2487,(R Z6576 u95 95),Z2487,Z2487⟩,⟨Z3780,Z7320,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4016 u12 12) u76 76),Z7627,(R u65 Z32 65)⟩,⟨Z917,Z5019,Z917,Z917⟩,⟨(R u45 Z1876 45),(R Z5745 u115 115),(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨(R u121 Z2950 121),(R Z6848 u95 95),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4352 u115 115),(R Z7823 u104 104),(R u7 Z304 7)⟩,⟨(R Z1098 u54 54),Z5220,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2123 121),Z6044,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,Z6939,Z3322,Z3322⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4782 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5350 u32 32),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6308,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3589,Z7173,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4895 u12 12) u76 76) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1509 62),Z5506,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2585 u54 54),Z6644,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3829,(R (R Z7456 u95 95) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R Z7683 u52 52),(R u65 Z66 65)⟩,⟨Z971,(R Z5068 u115 115),Z971,Z971⟩,⟨(R (R Z1948 u46 46) u54 54),Z5786,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6865,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4564,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),(R Z5245 u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,Z6106,Z2177,Z2177⟩,⟨Z3378,(R (R Z7004 u95 95) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4804 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1294,Z5388,Z1294,Z1294⟩,⟨(R u126 Z2390 126),Z6392,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3672,Z7226,Z3672,Z3672⟩⟩,⟨⟨Z787,Z4927,Z787,Z787⟩,⟨(R u1 Z1672 1),Z5549,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u53 Z2740 53) u54 54) u61 61),Z6715,(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R (R u53 Z2740 53) u54 54) u61 61)⟩,⟨Z3866,Z7494,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4170 u115 115),(R (R Z7774 u52 52) u95 95),(R Z162 u12 12)⟩,⟨Z1006,(R Z5120 u32 32),Z1006,Z1006⟩,⟨(R u7 Z1984 7),(R Z5860 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6886,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4738 u12 12) u32 32) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z5295,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2214,Z6180,Z2214,Z2214⟩,⟨Z3447,Z7050,Z3447,Z3447⟩⟩,⟨⟨Z652,(R (R (R Z4828 u12 12) u32 32) u76 76),Z652,Z652⟩,⟨Z1358,(R Z5433 u32 32),Z1358,Z1358⟩,⟨(R Z2449 u109 109),(R Z6460 u95 95),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3733,(R Z7276 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z823 1),Z4952,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R Z5608 u32 32),Z1743,Z1743⟩,⟨(R u63 (R u53 Z2836 53) 63),Z6756,(R u63 (R u53 Z2836 53) 63),(R u63 (R u53 Z2836 53) 63)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7547 u104 104),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3997 u12 12) u32 32) u76 76),(R (R Z7603 u52 52) u95 95),(R u65 Z19 65)⟩,⟨Z891,(R Z4984 u32 32),Z891,Z891⟩,⟨(R u36 Z1823 36),(R Z5650 u32 32),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z6813 u104 104),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z269,Z4306,Z7802,Z269⟩,⟨(R Z1074 u117 117),Z5199,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6919,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z450,(R (R Z4766 u12 12) u76 76),Z450,Z450⟩,⟨Z1224,Z5333,Z1224,Z1224⟩,⟨Z2245,(R Z6260 u95 95),Z2245,Z2245⟩,⟨Z3534,Z7146,Z3534,Z3534⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4869 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1455,(R Z5476 u115 115),Z1455,Z1455⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6585 u95 95),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3786,(R Z7334 u95 95),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4024 u12 12) u76 76),(R Z7652 u95 95),(R u1 Z36 1)⟩,⟨Z938,(R Z5037 u115 115),Z938,Z938⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z5756 u115 115),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u121 Z2954 121),(R Z6852 u95 95),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4404 u115 115),(R Z7828 u52 52),(R u7 Z316 7)⟩,⟨Z1105,Z5228,Z1105,Z1105⟩,⟨Z2145,Z6057,Z2145,Z2145⟩,⟨Z3331,Z6951,Z3331,Z3331⟩⟩,⟨⟨Z491,(R (R Z4788 u12 12) u76 76),Z491,Z491⟩,⟨(R u121 Z1268 121),(R Z5368 u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6328,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3596,Z7185,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z740 71),Z4905,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1520 62),(R Z5514 u32 32),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2635 u52 52),Z6664,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3835,Z7461,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4079,Z7705,(R u65 Z70 65)⟩,⟨Z976,Z5077,Z976,Z976⟩,⟨Z1957,Z5800,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6869 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4595,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,Z6116,Z2186,Z2186⟩,⟨Z3386,Z7009,Z3386,Z3386⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z4810 u12 12) u76 76),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1305,Z5401,Z1305,Z1305⟩,⟨(R Z2396 u109 109),Z6408,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3691,(R Z7261 u95 95),Z3691,Z3691⟩⟩,⟨⟨Z799,Z4934,Z799,Z799⟩,⟨(R u65 Z1695 65),(R Z5574 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2812 126),(R Z6722 u95 95),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3875,Z7504,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4192,(R Z7779 u95 95),(R Z190 u100 100)⟩,⟨Z1015,Z5138,Z1015,Z1015⟩,⟨(R u7 Z1992 7),Z5906,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3060 121),Z6890,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,(R Z5301 u114 114),Z1195,Z1195⟩,⟨Z2220,(R Z6200 u95 95),Z2220,Z2220⟩,⟨Z3470,(R Z7059 u95 95),Z3470,Z3470⟩⟩,⟨⟨Z657,(R (R (R (R Z4833 u12 12) u32 32) u76 76) u115 115),Z657,Z657⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5438 u32 32) u115 115),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6476 u104 104),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3739,(R Z7286 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),Z4957,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5614 u32 32),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u63 Z2843 63),(R Z6762 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R (R Z3978 u12 12) u76 76),(R Z7557 u104 104),(R (R Z3978 u12 12) u76 76),(R (R Z3978 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4006 u12 12) u76 76),Z7608,(R u65 Z23 65)⟩,⟨Z902,(R Z4989 u32 32),Z902,Z902⟩,⟨(R u36 Z1831 36),Z5714,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z6820 u95 95),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z292,(R Z4317 u32 32),(R Z7809 u104 104),Z292⟩,⟨Z1078,Z5205,Z1078,Z1078⟩,⟨Z2054,(R Z6021 u52 52),Z2054,Z2054⟩,⟨(R u63 Z3231 63),Z6925,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4771 u12 12) u32 32) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1228,Z5338,Z1228,Z1228⟩,⟨(R u36 Z2253 36),(R Z6276 u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3550,(R Z7150 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4874 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1469 u61 61),(R Z5489 u115 115),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 Z2509 57),(R Z6600 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3803,(R Z7389 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4028 u12 12) u76 76) u114 114),(R Z7657 u95 95),(R u1 Z40 1)⟩,⟨Z945,(R Z5044 u114 114),Z945,Z945⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5769 u115 115),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2958 121),Z6856,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4463 u32 32),(R Z7832 u52 52),(R u71 Z320 71)⟩,⟨Z1114,Z5233,Z1114,Z1114⟩,⟨Z2160,Z6076,Z2160,Z2160⟩,⟨Z3352,(R Z6969 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4793 u12 12) u76 76) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),Z5375,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u45 Z2313 45),Z6348,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3620,(R Z7213 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R Z754 u95 95),Z4910,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u63 Z1571 63),(R Z5519 u32 32),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R Z6684 u52 52) u104 104),(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3841,(R Z7469 u104 104),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,Z7714,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z984 28),(R Z5082 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1971 u104 104),(R (R Z5838 u114 114) u115 115),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6876 u52 52) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4683 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5272 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R Z6136 u95 95),Z2194,Z2194⟩,⟨Z3422,(R Z7017 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z628,(R (R Z4816 u12 12) u76 76),Z628,Z628⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5409 u115 115),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u63 Z2407 63),Z6428,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3712,Z7265,Z3712,Z3712⟩⟩,⟨⟨(R Z806 u76 76),(R Z4939 u32 32),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1703 65),Z5584,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R Z6729 u52 52),Z2825,Z2825⟩,⟨Z3879,Z7518,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4216,(R (R Z7787 u95 95) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1021 u92 92),Z5145,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1997 7),Z5956,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3105,Z6895,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4751 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u32 32),Z5313,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2225,(R Z6213 u104 104),Z2225,Z2225⟩,⟨Z3491,Z7068,Z3491,Z3491⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4850 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1396 28),Z5455,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2463,Z6492,Z2463,Z2463⟩,⟨Z3759,Z7293,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z851 65),Z4963,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5620 u32 32) u115 115),Z1765,Z1765⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6777 u52 52),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R Z3982 u12 12) u76 76),(R Z7566 u52 52),(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3989 u12 12) u76 76),(R Z7583 u104 104),(R u1 Z6 1)⟩,⟨Z864,Z4972,Z864,Z864⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5635 u32 32),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6801 u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4263 u32 32),(R (R Z7792 u52 52) u95 95),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,Z5175,Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z5976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6900,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4757 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1215,(R Z5321 u114 114),Z1215,Z1215⟩,⟨Z2238,Z6232,Z2238,Z2238⟩,⟨Z3503,Z7078,Z3503,Z3503⟩⟩,⟨⟨Z683,(R (R Z4857 u12 12) u76 76),Z683,Z683⟩,⟨(R (R u28 Z1416 28) u32 32),Z5464,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R Z2479 u64 64),Z6524,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3775,(R Z7302 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4012 u12 12) u76 76),(R Z7623 u104 104),(R u65 Z29 65)⟩,⟨(R Z914 u114 114),Z5014,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R u36 Z1843 36) u52 52),(R (R Z5738 u114 114) u115 115),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u57 Z2947 57),Z6832,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R Z4347 u114 114),Z7816,Z297⟩,⟨Z1087,Z5215,Z1087,Z1087⟩,⟨(R u121 Z2112 121),Z6032,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,Z6932,Z3318,Z3318⟩⟩,⟨⟨Z484,(R (R (R Z4778 u12 12) u76 76) u114 114),Z484,Z484⟩,⟨Z1233,(R (R Z5346 u32 32) u114 114),Z1233,Z1233⟩,⟨Z2271,Z6296,Z2271,Z2271⟩,⟨Z3581,(R Z7164 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5497 u114 114),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2570,Z6628,Z2570,Z2570⟩,⟨Z3826,Z7403,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4042 u12 12) u76 76),(R Z7668 u104 104),(R u65 Z63 65)⟩,⟨(R Z968 u115 115),Z5059,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1931,(R Z5777 u114 114),Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z6861 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4531 u114 114),(R (R Z7848 u52 52) u104 104),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),(R (R Z5241 u32 32) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2167,(R Z6093 u52 52),Z2167,Z2167⟩,⟨Z3373,Z6985,Z3373,Z3373⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4800 u12 12) u32 32) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1289 28),Z5383,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R (R u45 Z2321 45) u61 61),(R Z6368 u95 95),(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3654,Z7223,Z3654,Z3654⟩⟩,⟨⟨(R Z780 u12 12),Z4922,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5544,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u53 Z2731 53),Z6708,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3861,Z7490,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4132,(R (R Z7771 u95 95) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,(R Z5097 u115 115),Z1000,Z1000⟩,⟨(R Z1976 u104 104),Z5850,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6883 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4735 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5283,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,Z6168,Z2210,Z2210⟩,⟨Z3443,(R Z7036 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4823 u12 12) u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1347 28),Z5422,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2432,Z6448,Z2432,Z2432⟩,⟨Z3719,(R Z7273 u104 104),Z3719,Z3719⟩⟩,⟨⟨Z811,(R Z4947 u115 115),Z811,Z811⟩,⟨(R u36 Z1724 36),(R (R Z5603 u32 32) u115 115),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u63 Z2830 63),Z6741,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3884,Z7542,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3994 u12 12) u76 76),(R Z7599 u95 95),(R u1 Z15 1)⟩,⟨Z882,(R Z4980 u32 32),Z882,Z882⟩,⟨(R u36 Z1819 36),(R (R Z5641 u32 32) u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2908,Z6807,Z2908,Z2908⟩⟩,⟨⟨Z259,(R Z4289 u114 114),Z7799,Z259⟩,⟨Z1070,(R Z5195 u32 32),Z1070,Z1070⟩,⟨Z2038,(R Z5996 u95 95),Z2038,Z2038⟩,⟨(R u126 Z3198 126),Z6911,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1221,(R Z5327 u32 32),Z1221,Z1221⟩,⟨Z2242,Z6245,Z2242,Z2242⟩,⟨Z3521,Z7100,Z3521,Z3521⟩⟩,⟨⟨Z696,(R (R (R Z4863 u12 12) u76 76) u115 115),Z696,Z696⟩,⟨Z1449,Z5470,Z1449,Z1449⟩,⟨Z2493,(R Z6580 u95 95),Z2493,Z2493⟩,⟨Z3782,(R Z7323 u95 95),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4021 u12 12) u76 76),(R Z7628 u52 52),(R u65 Z33 65)⟩,⟨Z919,Z5022,Z919,Z919⟩,⟨(R u53 Z1877 53),Z5750,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 Z2951 121),(R Z6849 u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4360,(R Z7824 u104 104),(R u7 Z305 7)⟩,⟨(R Z1101 u54 54),(R Z5222 u32 32),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2125 121),Z6048,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,(R Z6941 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4784 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1242 57),Z5363,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2291 u76 76),(R Z6316 u95 95),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3591,Z7174,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4896 u12 12) u76 76) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1510 62),(R Z5510 u32 32),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6648 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3830,(R Z7457 u95 95),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4067,(R Z7687 u52 52),(R u65 Z67 65)⟩,⟨(R u28 Z972 28),Z5071,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5796 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6866,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4566 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,Z5258,Z1129,Z1129⟩,⟨Z2180,Z6108,Z2180,Z2180⟩,⟨Z3382,(R Z7006 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z545,(R (R Z4806 u12 12) u76 76),Z545,Z545⟩,⟨(R u28 Z1299 28),(R Z5397 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u126 Z2391 126),(R Z6396 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3675,Z7232,Z3675,Z3675⟩⟩,⟨⟨Z788,Z4930,Z788,Z788⟩,⟨(R u65 Z1689 65),(R Z5566 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u53 Z2741 53) u54 54) u61 61),Z6716,(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R (R u53 Z2741 53) u54 54) u61 61)⟩,⟨Z3868,(R Z7496 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z179,(R Z4172 u115 115),(R Z7775 u95 95),Z179⟩,⟨Z1008,(R (R Z5121 u32 32) u114 114),Z1008,Z1008⟩,⟨(R u7 Z1986 7),Z5874,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6887,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4741 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5296,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2215,Z6184,Z2215,Z2215⟩,⟨Z3456,Z7054,Z3456,Z3456⟩⟩,⟨⟨Z653,(R (R (R Z4829 u12 12) u32 32) u76 76),Z653,Z653⟩,⟨Z1359,(R Z5434 u32 32),Z1359,Z1359⟩,⟨(R (R Z2450 u109 109) u127 127),Z6464,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3735,(R Z7278 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z825 1),(R Z4953 u32 32),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1756,(R Z5610 u32 32),Z1756,Z1756⟩,⟨(R u53 Z2837 53),Z6757,(R u53 Z2837 53),(R u53 Z2837 53)⟩,⟨(R (R Z3975 u12 12) u76 76),Z7548,(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3998 u12 12) u32 32) u76 76),(R Z7604 u95 95),(R u65 Z20 65)⟩,⟨Z892,(R (R Z4985 u32 32) u114 114),Z892,Z892⟩,⟨(R u36 Z1825 36),Z5710,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2926 u128 128),Z6814,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z270,Z4307,Z7804,Z270⟩,⟨(R Z1075 u117 117),Z5201,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u36 Z2047 36),(R Z6012 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3228 63),Z6920,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z459,(R (R Z4768 u12 12) u76 76),Z459,Z459⟩,⟨Z1225,(R Z5334 u114 114),Z1225,Z1225⟩,⟨(R u36 Z2247 36),Z6264,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3545,(R Z7147 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4870 u12 12) u76 76) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1458,Z5478,Z1458,Z1458⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6588 u95 95),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3787,(R Z7367 u95 95),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4025 u12 12) u76 76) u114 114),(R Z7654 u95 95),(R u1 Z37 1)⟩,⟨Z940,Z5039,Z940,Z940⟩,⟨Z1898,Z5758,Z1898,Z1898⟩,⟨(R u121 Z2955 121),(R Z6853 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4412,Z7829,(R u7 Z317 7)⟩,⟨Z1106,(R Z5229 u114 114),Z1106,Z1106⟩,⟨Z2151,Z6060,Z2151,Z2151⟩,⟨Z3335,Z6955,Z3335,Z3335⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4789 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1270 121),Z5370,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u45 Z2306 45),(R Z6332 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3609,Z7202,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),Z4906,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1566 63),(R (R Z5515 u32 32) u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2637 u52 52),(R Z6668 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3837,(R Z7463 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R Z7707 u104 104),(R u65 Z71 65)⟩,⟨(R u28 Z978 28),Z5078,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1959,(R (R Z5802 u114 114) u115 115),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6872 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4596,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5268,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z6120,Z2187,Z2187⟩,⟨Z3388,(R Z7011 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u45 Z618 45),(R (R Z4811 u12 12) u76 76),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1313,(R (R Z5403 u114 114) u115 115),Z1313,Z1313⟩,⟨Z2401,(R Z6416 u95 95),Z2401,Z2401⟩,⟨Z3707,(R Z7262 u95 95),Z3707,Z3707⟩⟩,⟨⟨Z800,Z4935,Z800,Z800⟩,⟨(R u65 Z1698 65),(R Z5575 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2813 126),Z6723,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3876,Z7508,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4200,(R (R Z7780 u52 52) u95 95),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1017 u92 92),Z5139,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1993 7),Z5910,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z6892 u95 95),Z3071,Z3071⟩⟩,⟨⟨Z387,(R (R (R Z4746 u12 12) u76 76) u115 115),Z387,Z387⟩,⟨(R Z1203 u32 32),(R Z5304 u115 115),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,Z6204,Z2222,Z2222⟩,⟨Z3471,Z7061,Z3471,Z3471⟩⟩,⟨⟨Z658,(R (R (R Z4835 u12 12) u32 32) u76 76),Z658,Z658⟩,⟨(R Z1391 u92 92),(R Z5440 u32 32),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2454,Z6480,Z2454,Z2454⟩,⟨Z3741,Z7287,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z845 65),Z4959,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5615 u32 32),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R Z2872 u115 115) u117 117) u127 127),Z6764,(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R (R Z2872 u115 115) u117 117) u127 127)⟩,⟨(R (R Z3979 u12 12) u76 76),(R Z7558 u104 104),(R (R Z3979 u12 12) u76 76),(R (R Z3979 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4007 u12 12) u76 76),(R Z7610 u52 52),(R u65 Z25 65)⟩,⟨Z904,(R Z5006 u114 114),Z904,Z904⟩,⟨(R u36 Z1833 36),Z5715,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u57 Z2939 57),(R Z6824 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z293,(R Z4319 u32 32),(R (R Z7810 u52 52) u104 104),Z293⟩,⟨Z1079,Z5206,Z1079,Z1079⟩,⟨Z2083,(R Z6024 u52 52),Z2083,Z2083⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6927 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4773 u12 12) u76 76),Z472,Z472⟩,⟨Z1229,(R Z5341 u32 32),Z1229,Z1229⟩,⟨Z2254,Z6280,Z2254,Z2254⟩,⟨Z3564,(R Z7153 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1470 u61 61),Z5491,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6604,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3805,(R (R Z7390 u52 52) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4030 u12 12) u76 76) u115 115),(R (R Z7658 u52 52) u95 95),(R u1 Z41 1)⟩,⟨Z948,(R Z5045 u114 114),Z948,Z948⟩,⟨(R (R Z1923 u109 109) u117 117),Z5771,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2959 121),Z6857,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4514,(R Z7843 u104 104),(R u71 Z321 71)⟩,⟨Z1115,(R Z5236 u32 32),Z1115,Z1115⟩,⟨(R Z2161 u46 46),Z6080,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3353,Z6974,Z3353,Z3353⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4794 u12 12) u76 76) u115 115),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5376 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),Z6352,(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,⟨Z3644,Z7215,Z3644,Z3644⟩⟩,⟨⟨Z758,Z4914,Z758,Z758⟩,⟨(R Z1574 u32 32),Z5532,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z6688 u104 104),(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3854,Z7470,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4096,(R (R Z7725 u52 52) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z987 28),Z5085,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1972 u104 104),(R Z5840 u114 114),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3020 57),Z6878,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4684 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5274,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z6144,Z2196,Z2196⟩,⟨Z3424,Z7018,Z3424,Z3424⟩⟩,⟨⟨Z631,(R (R Z4817 u12 12) u76 76),Z631,Z631⟩,⟨(R Z1339 u94 94),(R Z5410 u115 115),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 (R u45 Z2413 45) 63),(R Z6429 u104 104),(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,⟨Z3713,Z7266,Z3713,Z3713⟩⟩,⟨⟨(R Z807 u76 76),Z4941,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5598 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u53 Z2826 53),Z6732,(R u53 Z2826 53),(R u53 Z2826 53)⟩,⟨Z3880,(R (R Z7534 u95 95) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4231 u114 114),(R (R Z7788 u95 95) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1022 u92 92),(R Z5151 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2016 71),Z5960,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6896 u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4752 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u32 32),Z5316,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2226,(R Z6216 u104 104),Z2226,Z2226⟩,⟨Z3495,Z7070,Z3495,Z3495⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4852 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1398 28),Z5457,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2472,(R Z6500 u95 95),Z2472,Z2472⟩,⟨Z3760,Z7294,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z853 65),(R Z4966 u32 32),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1773 36),(R Z5622 u32 32),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2876 u115 115) u127 127),Z6793,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,⟨(R (R Z3983 u12 12) u76 76),(R Z7569 u95 95),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3990 u12 12) u76 76),(R Z7586 u52 52),(R u1 Z12 1)⟩,⟨Z875,(R Z4973 u114 114),Z875,Z875⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5636 u32 32),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6802,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4269,(R Z7793 u95 95),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R (R Z5178 u114 114) u115 115),Z1051,Z1051⟩,⟨(R u71 Z2023 71),Z5980,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3190 62),Z6901,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4758 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,(R Z5322 u115 115),Z1217,Z1217⟩,⟨Z2239,Z6236,Z2239,Z2239⟩,⟨Z3505,Z7079,Z3505,Z3505⟩⟩,⟨⟨Z685,(R (R Z4859 u12 12) u76 76),Z685,Z685⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5466,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6532,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3776,Z7303,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4014 u12 12) u76 76),(R Z7624 u104 104),(R u65 Z30 65)⟩,⟨(R Z915 u114 114),(R Z5015 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5740 u114 114),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6834 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z298,(R Z4348 u114 114),(R Z7817 u52 52),Z298⟩,⟨Z1088,(R Z5216 u114 114),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6036,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z6934,Z3319,Z3319⟩⟩,⟨⟨Z485,(R (R (R Z4779 u12 12) u76 76) u115 115),Z485,Z485⟩,⟨Z1234,(R (R Z5347 u32 32) u115 115),Z1234,Z1234⟩,⟨Z2274,Z6300,Z2274,Z2274⟩,⟨Z3583,Z7167,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1498 u94 94),(R Z5500 u115 115),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6632,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3827,(R Z7421 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4043 u12 12) u76 76),(R Z7671 u52 52),(R u65 Z64 65)⟩,⟨(R Z969 u115 115),Z5063,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1937,(R Z5780 u115 115),Z1937,Z1937⟩,⟨(R u121 Z2964 121),Z6862,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4544,(R Z7851 u52 52),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),(R (R Z5242 u32 32) u115 115),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2173,Z6100,Z2173,Z2173⟩,⟨Z3375,Z6988,Z3375,Z3375⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4802 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1290 28),(R Z5384 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2386 126),Z6376,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3656,Z7224,Z3656,Z3656⟩⟩,⟨⟨(R Z782 u32 32),Z4923,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5545 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u53 Z2735 53),(R Z6712 u52 52),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3862,(R Z7492 u95 95),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4139 u32 32),(R Z7772 u95 95),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,(R Z5102 u32 32),Z1002,Z1002⟩,⟨Z1977,(R (R Z5854 u114 114) u115 115),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6884,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4736 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z5292 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z6172,Z2212,Z2212⟩,⟨Z3445,Z7037,Z3445,Z3445⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4824 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1349 28),(R Z5426 u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2434,Z6452,Z2434,Z2434⟩,⟨Z3721,Z7274,Z3721,Z3721⟩⟩,⟨⟨(R u1 Z814 1),Z4949,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1726 36),(R Z5605 u32 32),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2832,(R Z6743 u104 104),Z2832,Z2832⟩,⟨Z3885,Z7543,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3995 u12 12) u76 76),(R Z7601 u95 95),(R u1 Z17 1)⟩,⟨Z885,(R Z4981 u32 32),Z885,Z885⟩,⟨(R u36 Z1820 36),(R (R Z5644 u32 32) u115 115),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2911,Z6810,Z2911,Z2911⟩⟩,⟨⟨Z267,(R Z4291 u114 114),Z7800,Z267⟩,⟨(R Z1072 u117 117),Z5197,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u36 Z2041 36),Z6000,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 Z3205 126),(R Z6912 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,(R (R (R Z4763 u12 12) u76 76) u115 115),Z436,Z436⟩,⟨Z1222,Z5329,Z1222,Z1222⟩,⟨Z2243,Z6248,Z2243,Z2243⟩,⟨Z3522,(R Z7105 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4865 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1450,Z5471,Z1450,Z1450⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z6581 u95 95) u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3783,Z7329,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4022 u12 12) u76 76),(R Z7632 u52 52),(R u65 Z34 65)⟩,⟨Z922,Z5027,Z922,Z922⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5754,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u121 Z2952 121),(R Z6850 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4371 u32 32),(R (R Z7825 u52 52) u104 104),(R u7 Z309 7)⟩,⟨(R Z1102 u54 54),Z5224,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2131 u109 109),Z6052,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3325,Z6942,Z3325,Z3325⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4785 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u57 Z1248 57),Z5366,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6320,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3594,Z7175,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4901 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1518 62),(R Z5511 u32 32),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2632,Z6652,Z2632,Z2632⟩,⟨Z3831,(R Z7458 u95 95),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4069 u32 32),(R Z7697 u95 95),(R u65 Z68 65)⟩,⟨Z973,Z5073,Z973,Z973⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5797 u115 115),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6867 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4567 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5262 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,Z6112,Z2183,Z2183⟩,⟨Z3384,(R (R Z7007 u52 52) u95 95),Z3384,Z3384⟩⟩,⟨⟨Z599,(R (R (R Z4807 u12 12) u76 76) u114 114),Z599,Z599⟩,⟨(R u28 Z1300 28),(R Z5398 u115 115),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2393 126),Z6400,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3677,(R Z7258 u95 95),Z3677,Z3677⟩⟩,⟨⟨Z794,(R Z4931 u114 114),Z794,Z794⟩,⟨(R u65 Z1692 65),Z5569,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u53 Z2743 53) u54 54) u61 61),Z6717,(R (R (R u53 Z2743 53) u54 54) u61 61),(R (R (R u53 Z2743 53) u54 54) u61 61)⟩,⟨Z3873,Z7498,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4180,(R (R Z7777 u95 95) u104 104),(R Z188 u76 76)⟩,⟨Z1009,(R Z5124 u32 32),Z1009,Z1009⟩,⟨(R u7 Z1987 7),Z5890,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),Z6888,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4742 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1177 u95 95),(R (R Z5298 u114 114) u115 115),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2217,Z6188,Z2217,Z2217⟩,⟨Z3458,Z7055,Z3458,Z3458⟩⟩,⟨⟨Z654,(R (R (R Z4831 u12 12) u32 32) u76 76),Z654,Z654⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5436 u32 32),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6468,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3737,(R Z7284 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z827 1),Z4955,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5611 u32 32) u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u63 (R u53 Z2839 53) 63),(R Z6759 u104 104),(R u63 (R u53 Z2839 53) 63),(R u63 (R u53 Z2839 53) 63)⟩,⟨(R (R Z3976 u12 12) u76 76),Z7549,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3999 u12 12) u32 32) u76 76),Z7605,(R u65 Z21 65)⟩,⟨Z895,(R (R Z4986 u32 32) u115 115),Z895,Z895⟩,⟨(R u36 Z1827 36),(R Z5711 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6815,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z288,Z4313,(R Z7806 u52 52),Z288⟩,⟨Z1076,(R Z5202 u114 114),Z1076,Z1076⟩,⟨(R u36 Z2048 36),Z6016,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3229 63),(R Z6923 u95 95),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z460,(R (R Z4769 u12 12) u76 76),Z460,Z460⟩,⟨Z1226,(R Z5335 u115 115),Z1226,Z1226⟩,⟨Z2248,Z6268,Z2248,Z2248⟩,⟨Z3546,Z7148,Z3546,Z3546⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4871 u12 12) u76 76) u115 115),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1459,Z5479,Z1459,Z1459⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6592 u95 95),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3789,(R (R Z7368 u52 52) u95 95),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4026 u12 12) u76 76) u114 114),(R (R Z7655 u95 95) u104 104),(R u1 Z38 1)⟩,⟨Z942,Z5040,Z942,Z942⟩,⟨(R Z1919 u109 109),Z5759,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2956 121),(R (R Z6854 u52 52) u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4445 u32 32) u114 114),(R Z7830 u52 52),(R u71 Z318 71)⟩,⟨Z1108,(R Z5230 u115 115),Z1108,Z1108⟩,⟨(R Z2157 u46 46),(R Z6065 u95 95),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,(R Z6957 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z493,(R (R Z4790 u12 12) u76 76),Z493,Z493⟩,⟨(R u121 Z1271 121),Z5371,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u45 Z2308 45),Z6340,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3610,(R Z7206 u95 95),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z746 71),Z4907,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1568 63),(R (R Z5516 u32 32) u115 115),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2638 u52 52),Z6672,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3839,Z7464,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z87,Z4083,Z7708,Z87⟩,⟨(R u28 Z981 28),Z5079,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1960,(R Z5804 u114 114),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6874 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4603 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,Z6124,Z2188,Z2188⟩,⟨Z3413,Z7012,Z3413,Z3413⟩⟩,⟨⟨Z620,(R (R (R Z4813 u12 12) u32 32) u76 76),Z620,Z620⟩,⟨Z1322,(R Z5405 u114 114),Z1322,Z1322⟩,⟨(R u45 Z2402 45),Z6420,(R u45 Z2402 45),(R u45 Z2402 45)⟩,⟨Z3708,(R (R Z7263 u52 52) u95 95),Z3708,Z3708⟩⟩,⟨⟨Z804,Z4937,Z804,Z804⟩,⟨(R u65 Z1700 65),(R Z5578 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2818 126),Z6725,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3877,(R Z7513 u95 95),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4201 u32 32),(R Z7781 u95 95),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1018 u92 92),Z5141,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1995 7),Z5930,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u28 Z3081 28),Z6893,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4748 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1204 u32 32),(R Z5305 u115 115),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2223,Z6208,Z2223,Z2223⟩,⟨Z3472,(R Z7063 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z660,(R (R (R Z4836 u12 12) u32 32) u76 76),Z660,Z660⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5441 u32 32),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2459,Z6484,Z2459,Z2459⟩,⟨Z3756,(R Z7288 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z847 65),(R Z4960 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u114 114),(R Z5618 u32 32),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),(R Z6770 u95 95),(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩,⟨(R (R Z3980 u12 12) u76 76),(R Z7562 u52 52),(R (R Z3980 u12 12) u76 76),(R (R Z3980 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4008 u12 12) u76 76),(R Z7613 u104 104),(R u65 Z26 65)⟩,⟨Z907,(R Z5007 u115 115),Z907,Z907⟩,⟨(R u36 Z1836 36),(R Z5719 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u57 Z2940 57),(R Z6827 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z294,(R Z4320 u32 32),Z7812,Z294⟩,⟨Z1081,(R Z5209 u32 32),Z1081,Z1081⟩,⟨(R u57 Z2086 57),Z6028,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6928,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4774 u12 12) u76 76),Z473,Z473⟩,⟨Z1230,(R Z5342 u32 32),Z1230,Z1230⟩,⟨(R u36 Z2256 36),Z6284,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3566,Z7154,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4884 u12 12) u76 76) u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1472 u61 61),Z5492,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6612 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3806,Z7392,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4031 u12 12) u76 76) u115 115),(R Z7659 u95 95),(R u1 Z43 1)⟩,⟨Z964,Z5054,Z964,Z964⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,⟨(R u121 Z2960 121),(R Z6858 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4516,(R (R Z7844 u52 52) u104 104),(R u71 Z322 71)⟩,⟨Z1118,(R Z5237 u32 32),Z1118,Z1118⟩,⟨(R Z2162 u46 46),(R Z6084 u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3355,(R Z6977 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z519,(R (R Z4796 u12 12) u76 76),Z519,Z519⟩,⟨(R u121 Z1279 121),(R Z5377 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),Z6356,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,⟨Z3645,Z7219,Z3645,Z3645⟩⟩,⟨⟨Z762,(R Z4915 u114 114),Z762,Z762⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5535,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z6696 u52 52),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3858,(R Z7480 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4112,(R Z7728 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z993 u52 52),(R Z5089 u32 32),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R Z1973 u104 104),(R Z5841 u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3021 57),(R Z6879 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4700 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5275,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨Z3425,(R Z7028 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z637,(R (R Z4819 u12 12) u76 76),Z637,Z637⟩,⟨(R (R Z1340 u92 92) u94 94),Z5415,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u63 (R u45 Z2415 45) 63),(R Z6432 u104 104),(R u63 (R u45 Z2415 45) 63),(R u63 (R u45 Z2415 45) 63)⟩,⟨Z3715,(R Z7267 u104 104),Z3715,Z3715⟩⟩,⟨⟨Z808,Z4942,Z808,Z808⟩,⟨Z1706,(R Z5599 u32 32),Z1706,Z1706⟩,⟨(R u63 (R u53 Z2827 53) 63),Z6733,(R u63 (R u53 Z2827 53) 63),(R u63 (R u53 Z2827 53) 63)⟩,⟨Z3881,(R Z7538 u95 95),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4244,(R (R (R Z7789 u52 52) u95 95) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5160 u115 115),Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z5964,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6897,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4753 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,Z5317,Z1209,Z1209⟩,⟨Z2233,Z6220,Z2233,Z2233⟩,⟨Z3498,(R Z7073 u95 95),Z3498,Z3498⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4853 u12 12) u76 76) u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1403 28),(R Z5458 u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6508,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3761,Z7295,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z854 65),Z4968,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z5623 u32 32),Z1791,Z1791⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z6795,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩,⟨(R (R Z3984 u12 12) u76 76),Z7572,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3991 u12 12) u76 76),(R Z7597 u95 95),(R u1 Z13 1)⟩,⟨Z877,Z4976,Z877,Z877⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R (R Z5638 u32 32) u114 114) u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6803,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4271,(R (R Z7796 u52 52) u95 95),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z5193,Z1054,Z1054⟩,⟨(R Z2024 u104 104),Z5984,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6909,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4759 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1219,Z5324,Z1219,Z1219⟩,⟨Z2240,Z6240,Z2240,Z2240⟩,⟨Z3515,Z7087,Z3515,Z3515⟩⟩,⟨⟨Z689,(R (R Z4861 u12 12) u76 76),Z689,Z689⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R Z5467 u114 114),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨Z2484,(R Z6572 u95 95),Z2484,Z2484⟩,⟨Z3778,Z7312,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4015 u12 12) u76 76),(R (R Z7625 u52 52) u104 104),(R u65 Z31 65)⟩,⟨(R Z916 u114 114),Z5018,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1871,(R Z5741 u114 114),Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R Z6837 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4350 u115 115),(R Z7821 u52 52),(R u7 Z303 7)⟩,⟨Z1093,(R Z5217 u115 115),Z1093,Z1093⟩,⟨(R u121 Z2119 121),Z6040,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R Z6937 u95 95),Z3321,Z3321⟩⟩,⟨⟨Z486,(R (R Z4781 u12 12) u76 76),Z486,Z486⟩,⟨Z1235,(R Z5349 u32 32),Z1235,Z1235⟩,⟨Z2280,Z6304,Z2280,Z2280⟩,⟨Z3585,Z7171,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1507 62),(R Z5501 u115 115),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6636 u104 104),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3828,(R Z7453 u95 95),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4044 u12 12) u76 76),(R (R Z7680 u52 52) u104 104),(R u65 Z65 65)⟩,⟨Z970,Z5066,Z970,Z970⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5781 u115 115),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2965,(R Z6864 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z328 71),Z4548,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R Z5244 u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2175,Z6104,Z2175,Z2175⟩,⟨Z3376,(R Z7001 u95 95),Z3376,Z3376⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4803 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1291 28),Z5387,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2388 126),Z6380,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3658,(R Z7225 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4924 u32 32),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1659,Z5548,Z1659,Z1659⟩,⟨(R u53 Z2738 53),Z6713,(R u53 Z2738 53),(R u53 Z2738 53)⟩,⟨Z3863,Z7493,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z141,Z4154,(R Z7773 u95 95),Z141⟩,⟨Z1003,(R Z5110 u115 115),Z1003,Z1003⟩,⟨(R u7 Z1981 7),(R (R Z5855 u114 114) u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z6885,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4737 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5293 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,Z6176,Z2213,Z2213⟩,⟨Z3446,Z7046,Z3446,Z3446⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4827 u12 12) u32 32) u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1352,(R Z5432 u32 32),Z1352,Z1352⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6457 u95 95),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3722,Z7275,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),Z4950,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5606 u32 32),Z1729,Z1729⟩,⟨(R u63 Z2833 63),Z6745,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3918,Z7545,Z3918,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3996 u12 12) u76 76),(R Z7602 u95 95),(R u1 Z18 1)⟩,⟨Z890,(R Z4982 u32 32),Z890,Z890⟩,⟨(R u36 Z1822 36),(R (R Z5645 u32 32) u115 115),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2917,Z6811,Z2917,Z2917⟩⟩,⟨⟨Z268,Z4303,(R Z7801 u52 52),Z268⟩,⟨(R Z1073 u117 117),Z5198,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u36 Z2042 36),Z6004,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 Z3207 126),Z6918,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R (R Z4765 u12 12) u76 76),Z440,Z440⟩,⟨Z1223,Z5330,Z1223,Z1223⟩,⟨(R u36 Z2244 36),Z6252,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3531,Z7145,Z3531,Z3531⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4866 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1453,(R Z5475 u114 114),Z1453,Z1453⟩,⟨(R Z2503 u128 128),(R (R Z6584 u95 95) u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3784,(R Z7330 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4023 u12 12) u76 76),Z7639,Z35⟩,⟨Z926,(R Z5036 u114 114),Z926,Z926⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5755 u114 114),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u121 Z2953 121),(R (R Z6851 u95 95) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4377,Z7827,(R u7 Z314 7)⟩,⟨Z1103,Z5225,Z1103,Z1103⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨Z3326,(R Z6950 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4786 u12 12) u32 32) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1265 121),(R Z5367 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6324,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3595,(R Z7179 u95 95),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z736 71),Z4904,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1519 62),(R Z5512 u32 32),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2634 u52 52),(R Z6656 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3833,(R (R Z7459 u52 52) u95 95),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4077,(R (R Z7703 u52 52) u95 95),(R u65 Z69 65)⟩,⟨(R u28 Z975 28),Z5074,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1955,Z5799,Z1955,Z1955⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6868,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4584,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5263 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,Z6114,Z2185,Z2185⟩,⟨Z3385,(R Z7008 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u45 Z606 45),(R (R (R Z4808 u12 12) u76 76) u115 115),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u28 Z1302 28),Z5400,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2394 126),Z6404,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3689,(R Z7259 u95 95),Z3689,Z3689⟩⟩,⟨⟨Z798,(R Z4932 u115 115),Z798,Z798⟩,⟨(R u65 Z1694 65),(R (R Z5572 u114 114) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u53 Z2744 53) u54 54) u61 61),Z6718,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R (R u53 Z2744 53) u54 54) u61 61)⟩,⟨Z3874,(R Z7499 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4191,(R Z7778 u95 95),(R (R Z189 u76 76) u100 100)⟩,⟨Z1012,(R Z5125 u32 32),Z1012,Z1012⟩,⟨(R u7 Z1990 7),Z5894,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z6889,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4744 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5300 u114 114),Z1182,Z1182⟩,⟨Z2219,Z6192,Z2219,Z2219⟩,⟨Z3469,Z7056,Z3469,Z3469⟩⟩,⟨⟨Z655,(R (R (R (R Z4832 u12 12) u32 32) u76 76) u114 114),Z655,Z655⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5437 u32 32) u114 114),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R Z2452 u127 127),Z6472,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3738,(R (R Z7285 u52 52) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z840 65),Z4956,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),(R (R Z5612 u32 32) u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2842 63),Z6761,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R (R Z3977 u12 12) u76 76),Z7554,(R (R Z3977 u12 12) u76 76),(R (R Z3977 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4000 u12 12) u32 32) u76 76),(R Z7607 u104 104),(R u65 Z22 65)⟩,⟨Z901,(R Z4988 u32 32),Z901,Z901⟩,⟨(R u36 Z1829 36),(R Z5712 u115 115),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z6816 u52 52),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z289,Z4316,(R Z7808 u104 104),Z289⟩,⟨Z1077,(R Z5203 u115 115),Z1077,Z1077⟩,⟨(R u36 Z2049 36),Z6020,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3230 63),Z6924,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4770 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1227,Z5337,Z1227,Z1227⟩,⟨(R u36 Z2250 36),Z6272,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3547,Z7149,Z3547,Z3547⟩⟩,⟨⟨Z705,(R (R Z4873 u12 12) u76 76),Z705,Z705⟩,⟨Z1461,(R Z5488 u114 114),Z1461,Z1461⟩,⟨Z2507,(R (R Z6596 u52 52) u95 95),Z2507,Z2507⟩,⟨Z3801,(R Z7375 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4027 u12 12) u76 76) u114 114),(R Z7656 u95 95),(R u1 Z39 1)⟩,⟨Z943,(R (R Z5042 u114 114) u115 115),Z943,Z943⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5768 u114 114),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),(R Z6855 u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4461 u32 32),Z7831,(R u71 Z319 71)⟩,⟨Z1109,Z5232,Z1109,Z1109⟩,⟨(R Z2159 u46 46),(R Z6068 u95 95),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,Z6963,Z3351,Z3351⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4792 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1274 121),Z5373,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u45 Z2310 45),(R Z6344 u52 52),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3611,Z7207,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),(R Z4908 u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1569 63),(R Z5518 u32 32),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2710,(R Z6680 u104 104),Z2710,Z2710⟩,⟨Z3840,Z7465,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,(R Z7713 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z5081,Z982,Z982⟩,⟨Z1969,(R Z5809 u115 115),Z1969,Z1969⟩,⟨Z3018,(R Z6875 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z4668,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5271 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨Z3415,(R Z7014 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z626,(R (R Z4815 u12 12) u76 76),Z626,Z626⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5406 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u63 (R u45 Z2404 45) 63),Z6424,(R u63 (R u45 Z2404 45) 63),(R u63 (R u45 Z2404 45) 63)⟩,⟨Z3710,(R Z7264 u95 95),Z3710,Z3710⟩⟩,⟨⟨(R Z805 u76 76),Z4938,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1701 65),(R Z5579 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z6726 u104 104),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z3878,Z7514,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4212,(R (R Z7785 u52 52) u95 95),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1020 u92 92),(R Z5142 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1996 7),Z5942,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6894,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4749 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,Z5310,Z1205,Z1205⟩,⟨Z2224,Z6212,Z2224,Z2224⟩,⟨Z3473,Z7064,Z3473,Z3473⟩⟩,⟨⟨Z663,(R (R Z4849 u12 12) u76 76),Z663,Z663⟩,⟨(R Z1393 u95 95),Z5454,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2461,(R Z6488 u52 52),Z2461,Z2461⟩,⟨Z3758,Z7289,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z849 65),(R Z4961 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5619 u32 32) u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2874 u115 115) u117 117),(R Z6774 u104 104),(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩,⟨(R (R Z3981 u12 12) u76 76),Z7565,(R (R Z3981 u12 12) u76 76),(R (R Z3981 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4010 u12 12) u76 76),Z7615,(R u65 Z27 65)⟩,⟨(R Z912 u114 114),Z5009,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5732 u114 114),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u57 Z2945 57),Z6828,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,Z4328,(R Z7813 u52 52),Z295⟩,⟨Z1082,Z5212,Z1082,Z1082⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6029,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6929,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4775 u12 12) u76 76),Z476,Z476⟩,⟨Z1231,(R Z5343 u32 32),Z1231,Z1231⟩,⟨(R u36 Z2259 36),(R Z6288 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3568,Z7155,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4886 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5494 u114 114) u115 115),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6616,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3808,(R Z7393 u52 52),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4032 u12 12) u76 76) u115 115),(R Z7662 u104 104),(R u1 Z44 1)⟩,⟨(R Z966 u115 115),Z5057,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1925,(R (R Z5774 u114 114) u115 115),Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z6859,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4528,(R (R Z7846 u52 52) u104 104),(R u71 Z324 71)⟩,⟨Z1121,(R Z5238 u32 32),Z1121,Z1121⟩,⟨Z2164,Z6088,Z2164,Z2164⟩,⟨Z3357,Z6978,Z3357,Z3357⟩⟩,⟨⟨Z535,(R (R Z4797 u12 12) u76 76),Z535,Z535⟩,⟨(R u121 Z1280 121),Z5379,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),Z6357,(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,⟨Z3649,Z7220,Z3649,Z3649⟩⟩,⟨⟨Z773,Z4918,Z773,Z773⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z5536 u114 114),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R (R Z2717 u100 100) u115 115),(R Z6704 u52 52),(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3859,(R (R Z7481 u52 52) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4127,(R Z7769 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨Z997,Z5091,Z997,Z997⟩,⟨(R Z1974 u104 104),(R Z5844 u115 115),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3022 57),Z6880,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4733 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5278,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,(R Z6152 u104 104),Z2204,Z2204⟩,⟨Z3427,(R (R Z7029 u52 52) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z646,(R (R (R Z4820 u12 12) u76 76) u114 114),Z646,Z646⟩,⟨Z1341,(R Z5418 u32 32),Z1341,Z1341⟩,⟨(R u63 (R u45 Z2417 45) 63),Z6440,(R u63 (R u45 Z2417 45) 63),(R u63 (R u45 Z2417 45) 63)⟩,⟨Z3716,(R Z7270 u52 52),Z3716,Z3716⟩⟩,⟨⟨(R Z809 u76 76),Z4945,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1712,(R Z5601 u32 32),Z1712,Z1712⟩,⟨(R u53 Z2828 53),Z6734,(R u53 Z2828 53),(R u53 Z2828 53)⟩,⟨Z3882,Z7539,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4260,(R (R Z7790 u95 95) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u53 Z1027 53),(R Z5172 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u71 Z2019 71),Z5968,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3121 u92 92),Z6898,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4754 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,Z5318,Z1210,Z1210⟩,⟨Z2236,Z6224,Z2236,Z2236⟩,⟨Z3500,Z7075,Z3500,Z3500⟩⟩,⟨⟨Z679,(R (R (R Z4854 u12 12) u76 76) u115 115),Z679,Z679⟩,⟨(R u28 Z1409 28),(R Z5459 u115 115),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6512,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3762,(R Z7298 u95 95),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z856 65),Z4969,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1802,(R (R Z5632 u32 32) u114 114),Z1802,Z1802⟩,⟨Z2878,Z6798,Z2878,Z2878⟩,⟨(R (R Z3986 u12 12) u76 76),(R Z7576 u52 52),(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39895 ok39895)
