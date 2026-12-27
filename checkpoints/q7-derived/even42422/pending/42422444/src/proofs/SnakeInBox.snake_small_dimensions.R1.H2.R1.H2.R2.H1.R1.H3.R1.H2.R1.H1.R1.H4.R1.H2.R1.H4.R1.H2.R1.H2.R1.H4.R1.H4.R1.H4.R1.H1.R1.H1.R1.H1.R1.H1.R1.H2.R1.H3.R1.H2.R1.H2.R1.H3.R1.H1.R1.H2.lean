import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s35408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 57349) (lf 57349)) (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (node (lf 5570650179) (lf 1026943867457142880) (lf 5570650179) (lf 5570650179)) (node (lf 136904835916005) (lf 6051252713483388846100) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1188989885118226438) (lf 15436144742) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1035927981531652230) (lf 8265006130714777223212) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 1130491477735243802) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121147479) (lf 1071975468637028374) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 125353386082390) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 7379562420672666271798) (lf 1450033) (lf 1450033)) (node (lf 14497235140) (lf 1130514570432561222) (lf 14497235140) (lf 14497235140)) (node (lf 3244301) (lf 828759099599880230) (lf 3244301) (lf 3244301))) (node (node (lf 14564139157) (lf 864776896402423836) (lf 14564139157) (lf 14564139157)) (node (lf 105016045559979) (lf 8412634137495366893632) (lf 105016045559979) (lf 105016045559979)) (node (lf 140752589619360) (lf 8560262102494514708488) (lf 140752589619360) (lf 140752589619360)) (lf 3522875))) (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 13422510152) (lf 10805813393) (lf 10805813393)) (node (lf 11953940559313576148996) (lf 1130500272620437512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893035) (lf 1044936278552674324) (lf 893035) (lf 893035))) (node (node (lf 80999653353768227677749252) (lf 126452897726516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 1026915279752085548) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1663051) (lf 1130500274231050272) (lf 1663051) (lf 1663051)) (node (lf 1693419988130267224) (lf 1044936278955327514) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5570256915) (lf 123152416636939) (lf 5570256915) (lf 5570256915)) (node (lf 3557187603) (lf 918834385582129206) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 7305577260705321746440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 1071961176327831594) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 9150503880653881835548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 918844281186779208) (lf 12684992669) (lf 12684992669)) (node (lf 55531981545509) (lf 1071938084570038284) (lf 55531981545509) (lf 55531981545509)) (lf 3342661))) (node (node (node (lf 2483101701) (lf 123154362793995) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 16643981398) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 1130496974353940492) (lf 15369543813) (lf 15369543813)) (node (lf 131407076245678) (lf 7969714098252183502870) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139275) (lf 102260621656075) (lf 139275) (lf 139275)) (node (lf 130303739125925) (lf 102260621656116) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315497029) (lf 138001058676774) (lf 7315497029) (lf 7315497029)) (node (lf 2056381) (lf 891813892027105312) (lf 2056381) (lf 2056381))) (node (node (lf 10537312403) (lf 125354795368476) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 7379562422871689527354) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869851) (lf 6493992579054663139336) (lf 6241869851) (lf 6241869851)) (node (lf 3277089) (lf 1044939579503476798) (lf 3277089) (lf 3277089))) (node (node (lf 51129505521685) (lf 102266124582956) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015911309471) (lf 1008918473160179788) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 6493992581253686394892) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 1138740) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642914) (lf 837764092583641132) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 1130512368053829652) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 1071953478404145174) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 1035937874518523976) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 125351037157428) (lf 3288719403) (lf 3288719403)) (node (lf 6510190665) (lf 1130512369932877872) (lf 6510190665) (lf 6510190665)) (node (lf 3252619) (lf 7969759141945038684196) (lf 3252619) (lf 3252619))) (node (node (lf 12282224791) (lf 6863008536317934354460) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 1008908577555562554) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576312652178309150) (lf 882806691161735176) (lf 1576312652178309150) (lf 1576312652178309150)) (node (lf 3522861) (lf 7305793463174249873470) (lf 3522861) (lf 3522861))) (node (node (lf 846763051944411276) (lf 15033172020) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691323553) (lf 126450683035734) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 972878683977744396) (lf 131407143297191) (lf 131407143297191)) (lf 3514795)))) (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 12483117114) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 137997837049864) (lf 15235326147) (lf 15235326147)) (node (lf 1117020816129425608) (lf 1071944682176774164) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900799099506311300) (lf 16643981323) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831877675) (lf 900814489514475564) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502125705) (lf 1130500273828397082) (lf 119310502125705) (lf 119310502125705)) (node (lf 974903) (lf 7969714100451206758426) (lf 974903) (lf 974903))) (node (node (lf 10805715085) (lf 123151745499143) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 8265006136212335362102) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14497120404) (lf 1130522267282505802) (lf 14497120404) (lf 14497120404)) (node (lf 3211535) (lf 1071953479477887014) (lf 3211535) (lf 3211535))) (node (node (lf 14564139145) (lf 7527172387765978988572) (lf 14564139145) (lf 14564139145)) (node (lf 105015911211163) (lf 1026926274868330560) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806339) (lf 5903624713299868942348) (lf 6778806339) (lf 6778806339)) (lf 3350935))) (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 12953329809) (lf 13690912844) (lf 12953329809) (lf 12953329809)) (node (lf 125907571876035) (lf 1130512367248523272) (lf 125907571876035) (lf 125907571876035)) (node (lf 893029) (lf 1071964473386369044) (lf 893029) (lf 893029))) (node (node (lf 95118293082253) (lf 900819990092513334) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 1008900881645305900) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175328519691862294538) (lf 1130514567882424352) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 141303956054201) (lf 1071965573300666394) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 125353654567012) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 9150503894947532996662) (lf 12282388627) (lf 12282388627)) (node (lf 15101272265) (lf 7010438362724686807048) (lf 15101272265) (lf 15101272265)) (node (lf 3195163) (lf 891813893100847152) (lf 3195163) (lf 3195163))) (node (node (lf 6862900449933387776138) (lf 85769021210652) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592315) (lf 1008916274136924232) (lf 4362592315) (lf 4362592315)) (node (lf 107598678058756990325784612) (lf 1071939184081682444) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 918820090991050759) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 868442) (lf 12013887651) (lf 12013887651)) (node (lf 12027664485213765386246) (lf 1130511268005314572) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 892977) (lf 7010501420816051503126) (lf 892977) (lf 892977))) (node (node (lf 385035) (lf 102263910383674) (lf 385035) (lf 385035)) (node (lf 130304007577765) (lf 105559156588596) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 1130514568285077542) (lf 130305886871749) (lf 130305886871749)) (node (lf 140754267504828) (lf 7969849211738563002400) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1286293) (lf 6715389547731715719196) (lf 1286293) (lf 1286293)) (node (lf 105015777091751) (lf 8265006138411358617658) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321755) (lf 6494001586253917896712) (lf 6510321755) (lf 6510321755)) (node (lf 3227943) (lf 972885284000301124) (lf 3227943) (lf 3227943))) (node (node (lf 10478164982626875818004) (lf 11543461932) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 864796144299262110) (lf 1026932871938129996) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13208400238713586335814) (lf 828755799320117260) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3227993))) (node (node (node (lf 188423) (lf 12885426187) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 7379517379178834346028) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1130488178931875862) (lf 5973286983) (lf 5973286983)) (node (lf 2056403) (lf 1044936278686892054) (lf 2056403) (lf 2056403))) (node (node (lf 1433759) (lf 112156226453511) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 136347495645236) (lf 4228243499) (lf 4228243499)) (node (lf 6510157841) (lf 138001461477438) (lf 6510157841) (lf 6510157841)) (node (lf 3449251) (lf 7305703376888051138596) (lf 3449251) (lf 3449251))) (node (node (lf 12416376981) (lf 819740900128636956) (lf 12416376981) (lf 12416376981)) (node (lf 136902151184567) (lf 8412724206189379584058) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321697) (lf 1044936277747367944) (lf 6510321697) (lf 6510321697)) (node (lf 3309873) (lf 8560199081786545356862) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 16643981364) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 1035951066443415638) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076843046387410583718) (lf 1071964472849498124) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 10625612834976808796176) (lf 12885639232) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 1130480481410842632) (lf 14161633475) (lf 14161633475)) (node (lf 136355080077512) (lf 7305658332095684329492) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 352267) (lf 1008900880973791243) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 8265060173910305767468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595131529) (lf 1130512368456482842) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712130791) (lf 7969732114849716273178) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 125351037190151) (lf 11879587985) (lf 11879587985)) (node (lf 105564995961004) (lf 7527172402059630149686) (lf 105564995961004) (lf 105564995961004)) (node (lf 48934106488855) (lf 5460866824533992112136) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 909828290939273254) (lf 3326223) (lf 3326223))) (node (node (lf 972878684649324680) (lf 8486403079600620503068) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224227824150619963546) (lf 105560230543424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504023779) (lf 6493920523659648335884) (lf 15504023779) (lf 15504023779)) (lf 3473729))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 126457528238156) (lf 1335331) (lf 1335331)) (node (lf 13758963909) (lf 138004682309640) (lf 13758963909) (lf 13758963909)) (node (lf 7315693613) (lf 1071965572898013204) (lf 7315693613) (lf 7315693613))) (node (node (lf 112710479093893) (lf 100064886997046) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532859376786292772) (lf 1116987273641803820) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 112163810721930) (lf 1130496975964553252) (lf 112163810721930) (lf 112163810721930)) (node (lf 1153058410315055288) (lf 7453223284083444187168) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013756563) (lf 10469408796) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703204) (lf 100062672371766) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777865) (lf 828747002958528520) (lf 1777865) (lf 1777865)) (node (lf 3375389) (lf 7453340386469849055280) (lf 3375389) (lf 3375389))) (node (node (lf 837756402512576650) (lf 1116978477548650524) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341815) (lf 1008916274136957000) (lf 4228341815) (lf 4228341815)) (node (lf 130307766132933) (lf 7305604284502109274124) (lf 130307766132933) (lf 130307766132933)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 85771235835932) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275619) (lf 15033253984) (lf 55528894275619) (lf 55528894275619)) (node (lf 113812943986883) (lf 1130485979774369812) (lf 113812943986883) (lf 113812943986883)) (node (lf 958547) (lf 7305658333195195957270) (lf 958547) (lf 958547))) (node (node (lf 9961448981879765155846) (lf 105558888153099) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 130303739076749) (lf 109956934729780) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713499443340) (lf 138001058709546) (lf 112713499443340) (lf 112713499443340)) (node (lf 17249018049) (lf 8560181050895361425440) (lf 17249018049) (lf 17249018049))) (node (node (lf 47832446984211) (lf 774704904928591900) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642841255) (lf 7527172404258653405242) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321693) (lf 7305676339897124077576) (lf 6510321693) (lf 6510321693)) (node (lf 3195179) (lf 972886383511928902) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397517) (lf 136350985551916) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 8412724216084984234060) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777095) (lf 7969759128750899150860) (lf 131407277777095) (lf 131407277777095)) (lf 3473755))) (node (node (node (lf 1237127) (lf 13691347020) (lf 1237127) (lf 1237127)) (node (lf 10847144912193109417990) (lf 8412535047308448284716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259986953) (lf 1130496975025029142) (lf 57729259986953) (lf 57729259986953)) (node (lf 1728691) (lf 7969849206241004863510) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 1026932874287022156) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 7527109351664846848054) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 138003206307928) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 1071953479343669284) (lf 3178761) (lf 3178761))) (node (node (lf 14563942551) (lf 7084387479601361141788) (lf 14563942551) (lf 14563942551)) (node (lf 1531963) (lf 900825484362317888) (lf 1531963) (lf 1531963)) (node (lf 6510321753) (lf 1071961174046130184) (lf 6510321753) (lf 6510321753)) (node (lf 3473717) (lf 1071965576119238724) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 112162400469046) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 125351439925334) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047274597) (lf 1071967771384430604) (lf 7047274597) (lf 7047274597)) (lf 3359083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 12885770304) (lf 10805829789) (lf 10805829789)) (node (lf 55530505150531) (lf 1130491476527284232) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630362445917470762) (lf 8560081965106489327636) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 1400971) (lf 9060401204) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 1008900880974135340) (lf 102816082649251) (lf 102816082649251)) (node (lf 1044945627757707400) (lf 138004682457114) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2039929) (lf 7010555466210603302938) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 9329000538) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944592) (lf 8412616117599299239990) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 5534689829625983565832) (lf 1777753) (lf 1777753)) (node (lf 3326229) (lf 1071961176059396134) (lf 3326229) (lf 3326229))) (node (node (lf 50031738724379) (lf 8265060165114212745244) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 9150593972437638709312) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 7305577262904345001996) (lf 15504007331) (lf 15504007331)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422904355) (lf 15033172054) (lf 3422904355) (lf 3422904355)) (node (lf 125907571875973) (lf 1130488178260787212) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906480301) (lf 7305604289999667413014) (lf 15906480301) (lf 15906480301))) (node (node (lf 7526974222789667537028) (lf 1116992772206690358) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 100061598367796) (lf 97318390292645) (lf 97318390292645)) (node (lf 6241755211) (lf 1130514568150859812) (lf 6241755211) (lf 6241755211)) (node (lf 893021) (lf 1071950180540301344) (lf 893021) (lf 893021))) (node (node (lf 29139004465171) (lf 112160655638556) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 8412724203990356328502) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 828750301493461000) (lf 16711950553) (lf 16711950553)) (node (lf 3522845) (lf 8560262124484747264048) (lf 3522845) (lf 3522845))) (node (node (lf 51129505521691) (lf 1026906484061798428) (lf 51129505521691) (lf 51129505521691)) (node (lf 96111964126363120197550110) (lf 8412724213885960978504) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1062977070778040484) (lf 6051252709085342334988) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 1116978477548142603) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 15435907174) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 1130494775867523092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811059) (lf 7010555464011580047382) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 918844280247222279) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486540) (lf 1008918473160097844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 1130522265135022122) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 1071975469308117024) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044238822162438) (lf 918820090991247388) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968320663) (lf 8265060181606887161914) (lf 135801968320663) (lf 135801968320663)) (node (lf 794715) (lf 7969786148149640167432) (lf 794715) (lf 794715)) (node (lf 3375405) (lf 130855441203274) (lf 3375405) (lf 3375405))) (node (node (lf 103914654638221) (lf 13422362676) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421873) (lf 1026932872340865100) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 1071953477733056524) (lf 131407143526599) (lf 131407143526599)) (lf 3162463))) (node (node (node (lf 1188959098322862084) (lf 15033491552) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127005875364007) (lf 837764094731173932) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 1130512368188047382) (lf 48933166948361) (lf 48933166948361)) (node (lf 958517) (lf 7969885235038023893014) (lf 958517) (lf 958517))) (node (node (lf 139277) (lf 9060434006) (lf 139277) (lf 139277)) (node (lf 16040452267) (lf 8412553067204515938358) (lf 16040452267) (lf 16040452267)) (node (lf 14564352197) (lf 1130522266477199422) (lf 14564352197) (lf 14564352197)) (node (lf 3293449) (lf 130854233079844) (lf 3293449) (lf 3293449))) (node (node (lf 10805747849) (lf 837755299711893532) (lf 10805747849) (lf 10805747849)) (node (lf 1414164371814629418) (lf 9150485886046581620800) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17181712600) (lf 7453376393276635529224) (lf 17181712600) (lf 17181712600)) (node (lf 3359035) (lf 8560262138778398425162) (lf 3359035) (lf 3359035))) (node (node (lf 516127) (lf 125356540198966) (lf 516127) (lf 516127)) (node (lf 4765294659) (lf 1117015860944044122) (lf 4765294659) (lf 4765294659)) (node (lf 8121032805) (lf 7305586274501646270484) (lf 8121032805) (lf 8121032805)) (lf 3506539))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 112162668904506) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 9150621011627589025888) (lf 13356277955) (lf 13356277955)) (node (lf 128108608659657) (lf 7231844334202947633172) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9731907717) (lf 15435874315) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 8412580083304722071596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 1130493676758532122) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121147447) (lf 6051252716781923729434) (lf 8121147447) (lf 8121147447))) (node (node (lf 270353) (lf 7114244107) (lf 270353) (lf 270353)) (node (lf 4362477615) (lf 7527136373262611120182) (lf 4362477615) (lf 4362477615)) (node (lf 14497235092) (lf 1130522267014070342) (lf 14497235092) (lf 14497235092)) (node (lf 3260685) (lf 7010555472807673069606) (lf 3260685) (lf 3260685))) (node (node (lf 12416458889) (lf 8265006121918684200988) (lf 12416458889) (lf 12416458889)) (node (lf 105016045559963) (lf 918839884214009920) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 1071975467697504264) (lf 1859683) (lf 1859683)) (lf 3244351))) (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 125357748158536) (lf 12953329821) (lf 12953329821)) (node (lf 11953940561512800755716) (lf 138001058430984) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315742821) (lf 7305766418486741418004) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000833945388945089052676) (lf 136348502523956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 1035922479141044268) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979623499) (lf 138001058627616) (lf 58829979623499) (lf 58829979623499)) (node (lf 141303956299961) (lf 8560145018799807512602) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10134659219) (lf 1117015861950873696) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 8265060179407863906358) (lf 3959873587) (lf 3959873587)) (node (lf 1549291054346977352) (lf 7969660047360073564168) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293463) (lf 1071965574374408234) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897477251082) (lf 85767947468828) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 8265060189303468556360) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 6272568601973985820684) (lf 57731139018789) (lf 57731139018789)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 10470121500) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 15033172058) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1130500272888872972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407076245678) (lf 8560009908611962896406) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139271) (lf 102263910252602) (lf 139271) (lf 139271)) (node (lf 103915460059277) (lf 900825483422728244) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167947789) (lf 1130507971215212582) (lf 5167947789) (lf 5167947789)) (node (lf 2105581) (lf 972878685319921696) (lf 2105581) (lf 2105581))) (node (node (lf 1220755) (lf 126454307012636) (lf 1220755) (lf 1220755)) (node (lf 11437512784544503578646) (lf 7527136375461634375738) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586635) (lf 828752500516749320) (lf 6107586635) (lf 6107586635)) (node (lf 3195173) (lf 130854635896894) (lf 3195173) (lf 3195173))) (node (node (lf 51129505521677) (lf 105564659515436) (lf 51129505521677) (lf 51129505521677)) (node (lf 7084410014100092207262) (lf 1026932871938097228) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731273252903) (lf 7969732107153134878732) (lf 57731273252903) (lf 57731273252903)) (lf 3260753))) (node (node (node (lf 13221798021) (lf 12214919222) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 94564040212524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528773) (lf 1130514567077117972) (lf 4899528773) (lf 4899528773)) (node (lf 2023635) (lf 855785094336987158) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 109958276907019) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 123151745499188) (lf 3288719399) (lf 3288719399)) (node (lf 630857) (lf 1130514568956166192) (lf 630857) (lf 630857)) (node (lf 3285391) (lf 828759099465662500) (lf 3285391) (lf 3285391))) (node (node (lf 819742003734659206) (lf 7084369465202851627036) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 1026922976333479994) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 891813890416492552) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 7969876249829001691198) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413179532) (lf 15301640244) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197744817) (lf 7114276950) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394310) (lf 1044936278015803404) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375461)))) (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (node (lf 35736342749213) (lf 136351925076026) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 137999045009434) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093924) (lf 6493992585651732906004) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1138699) (lf 900814492802809900) (lf 1138699) (lf 1138699)) (node (lf 58827831894059) (lf 8412616112101741101100) (lf 58827831894059) (lf 58827831894059)) (node (lf 128106595147913) (lf 138001058578458) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798679) (lf 1071944682579427354) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 123154362794074) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 8412580088802280210486) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106587159) (lf 138004682850378) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244303) (lf 855785095410728998) (lf 3244303) (lf 3244303))) (node (node (lf 828750302433935496) (lf 900805693421453340) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 102816351084699) (lf 1116998268757917760) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 6051198665889813790732) (lf 7181492323) (lf 7181492323)) (lf 3375425))) (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 13690945612) (lf 15100813457) (lf 15100813457)) (node (lf 13758931139) (lf 1130514566271811592) (lf 13758931139) (lf 13758931139)) (node (lf 893005) (lf 7453376399873705295892) (lf 893005) (lf 893005))) (node (node (lf 112710479126669) (lf 900819985864507403) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 1026915280154820652) (lf 24741897609229) (lf 24741897609229)) (node (lf 927853687049044106) (lf 1130522264463933472) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835801273) (lf 6493992592248802672672) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403111059) (lf 1117019160485757030) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 100061598629942) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 7305586267904576503816) (lf 16711950553) (lf 16711950553)) (node (lf 3244315) (lf 972878686393663536) (lf 3244315) (lf 3244315))) (node (node (lf 711654513434574986) (lf 1008892084881145884) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592311) (lf 1026930672914841672) (lf 4362592311) (lf 4362592311)) (node (lf 107598678076771388835266596) (lf 6051225687487578062860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293511))) (node (node (node (lf 2483200005) (lf 85770967367708) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 16643981402) (lf 15235113123) (lf 15235113123)) (node (lf 12027736542807803314182) (lf 1130512367516958732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 860209) (lf 7305649325995941199894) (lf 860209) (lf 860209))) (node (node (lf 253959) (lf 1116994971229945914) (lf 253959) (lf 253959)) (node (lf 103915728511117) (lf 1008911876090232884) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 1130522264866586662) (lf 112713566560397) (lf 112713566560397)) (node (lf 974911) (lf 7969876233336327274528) (lf 974911) (lf 974911))) (node (node (lf 1220741) (lf 7527046286976412385308) (lf 1220741) (lf 1220741)) (node (lf 105015777091735) (lf 8412580091001303466042) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869901) (lf 828753600028393480) (lf 6241869901) (lf 6241869901)) (node (lf 3260711) (lf 1044942878038360132) (lf 3260711) (lf 3260711))) (node (node (lf 10478164982626875817996) (lf 123156845821996) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 864796144030826654) (lf 1035940071327088716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400238713586335782) (lf 7010528436916257636364) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3277145))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 819749695953223724) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028807) (lf 1130491477466808342) (lf 7047028807) (lf 7047028807)) (node (lf 2056371) (lf 130854232965142) (lf 2056371) (lf 2056371))) (node (node (lf 1695903) (lf 112156226453515) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1026943867054456884) (lf 4228243495) (lf 4228243495)) (node (lf 1513262256455483408) (lf 138001998348358) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 3482023) (lf 7453277329477995986980) (lf 3482023) (lf 3482023))) (node (node (lf 14563860629) (lf 8264961085922410414108) (lf 14563860629) (lf 14563860629)) (node (lf 16711622839) (lf 1008908578226700346) (lf 16711622839) (lf 16711622839)) (node (lf 794713) (lf 130854232850440) (lf 794713) (lf 794713)) (node (lf 3375413) (lf 1071975471321382974) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 102266795671606) (lf 4228128799) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 123152416637014) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266164902) (lf 7453376395475658784780) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539301)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 10625756950164884652048) (lf 123158187999296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 1130484879457419272) (lf 15235375299) (lf 15235375299)) (node (lf 59930564976683) (lf 1071950179734994964) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 614411) (lf 94565113888779) (lf 614411) (lf 614411)) (node (lf 96218878664867) (lf 8412634126500250615852) (lf 96218878664867) (lf 96218878664867)) (node (lf 128107668906121) (lf 1130514567479771162) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712130743) (lf 828753601236353050) (lf 16712130743) (lf 16712130743))) (node (node (lf 792721505079361672) (lf 125351037190155) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318457409680) (lf 900819986804178998) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839151175) (lf 828739306377019400) (lf 5839151175) (lf 5839151175)) (node (lf 3178773) (lf 972878685722574886) (lf 3178773) (lf 3178773))) (node (node (lf 972878685320429704) (lf 900805694495195164) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224218816401005428890) (lf 1116998268757950528) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369789635) (lf 828743704692031500) (lf 15369789635) (lf 15369789635)) (lf 3522881))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 13691076684) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 666609718516678668) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315497005) (lf 8560262109091584475156) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835717) (lf 1008906378532012043) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532859376786292748) (lf 864791188308672564) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 113263322349706) (lf 1130500274499485732) (lf 113263322349706) (lf 113263322349706)) (node (lf 1121531562716496056) (lf 828753601639006240) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14161240211) (lf 100066027552796) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703188) (lf 1008906378532306998) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2040025) (lf 7010456377123196321800) (lf 2040025) (lf 2040025)) (node (lf 3391773) (lf 8560145030894435418160) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 8412724189696705167388) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 1026930672914874440) (lf 4228341807) (lf 4228341807)) (node (lf 128108474179749) (lf 7453178237092054122508) (lf 128108474179749) (lf 128108474179749)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 1026906486007955484) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 126459138850916) (lf 29140078338053) (lf 29140078338053)) (node (lf 127007083520195) (lf 1130488178797658132) (lf 127007083520195) (lf 127007083520195)) (node (lf 974947) (lf 6494019608349008805910) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 105559156588555) (lf 1187979) (lf 1187979)) (node (lf 6936768500368374268044) (lf 109957203165236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756131049612) (lf 1130507971483648042) (lf 129756131049612) (lf 129756131049612)) (node (lf 17248821441) (lf 1071965573703319584) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447049751) (lf 819740897712701468) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841239) (lf 900822186095870010) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241755165) (lf 828759097586614280) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 1044943977549987910) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638235) (lf 12214255668) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028272) (lf 8486511192379956658252) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777063) (lf 1071950179198124044) (lf 131407277777063) (lf 131407277777063)) (lf 3490139))) (node (node (node (lf 1368199) (lf 1138774) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 819749697295401004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286981) (lf 1130500273559961622) (lf 5973286981) (lf 5973286981)) (node (lf 1126035161941164210) (lf 1071961174985654294) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1140957193) (lf 112157300195339) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 837769592020877366) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 16846274744) (lf 6107586579) (lf 6107586579)) (node (lf 3211529) (lf 891813892295540772) (lf 3211529) (lf 3211529))) (node (node (lf 12416376969) (lf 7527109337371195686940) (lf 12416376969) (lf 12416376969)) (node (lf 34638576115755) (lf 8265042170506912530496) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321697) (lf 7305793433487435923464) (lf 6510321697) (lf 6510321697)) (node (lf 3522869) (lf 8560262135479863541828) (lf 3522869) (lf 3522869))) (node (node (lf 253979) (lf 12214517814) (lf 253979) (lf 253979)) (node (lf 9445602264933327044768) (lf 1026943867054456922) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755045) (lf 8560262104693537964044) (lf 66527500755045) (lf 66527500755045)) (lf 3391851)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 12953329823) (lf 136352327729216) (lf 12953329823) (lf 12953329823)) (node (lf 55530505183301) (lf 1130493675550572552) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630362445917274154) (lf 1071953478269927444) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 1663115) (lf 6040223755) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 1026915279752052780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560262138234951729288) (lf 1130493677161185312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13872496543863466164312) (lf 7305703371390492999706) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422724115) (lf 136347495645191) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 900819988146356278) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 5903624711100845686792) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162391) (lf 7969885243834116915238) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 8412634117704157593628) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 1026926275271098432) (lf 12685107357) (lf 12685107357)) (node (lf 1035953273856082082) (lf 7453151215494289850380) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3227973))) (node (node (node (lf 1089541) (lf 1105931) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 15301640278) (lf 11208532131) (lf 11208532131)) (node (lf 15369609413) (lf 1130491476795719692) (lf 15369609413) (lf 15369609413)) (node (lf 16040902862) (lf 828750302432985110) (lf 16040902862) (lf 16040902862))) (node (node (lf 7527046280383705464964) (lf 900822189384204346) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 1008906378532012084) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996941) (lf 138004682539044) (lf 5167996941) (lf 5167996941)) (node (lf 208914994790492) (lf 828759099197227040) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 29139004465157) (lf 10469687324) (lf 29139004465157) (lf 29139004465157)) (node (lf 30239992635415) (lf 1008906379203444790) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 7305631303900850290696) (lf 16711885001) (lf 16711885001)) (node (lf 3178785) (lf 1071975470381858864) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 1035913683316555804) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405495) (lf 1008916274808094792) (lf 106115691405495) (lf 106115691405495)) (node (lf 1044961022799544484) (lf 7305631306099873546252) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3490125))) (node (node (node (lf 11074117765) (lf 11543830572) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 136354877866086) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 1130496974890811412) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 679987) (lf 7231916392896497319958) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 918844284475113544) (lf 1695889) (lf 1695889)) (node (lf 8707709974640019669132) (lf 1117004865827602484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 1130531061228175402) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 6494001601647080685604) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044239291965446) (lf 85767947190300) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 918836585679126586) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510305311) (lf 8560081958509419560968) (lf 6510305311) (lf 6510305311)) (node (lf 3391789) (lf 1044953873154637912) (lf 3391789) (lf 3391789))) (node (node (lf 720662262378037388) (lf 13690830900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389105) (lf 1035940071595622476) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 882806691430170636) (lf 131407143526567) (lf 131407143526567)) (lf 3277151))) (node (node (node (lf 9740205138888510980100) (lf 15033171979) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 837764095804915756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047159881) (lf 1130514567211335702) (lf 7047159881) (lf 7047159881)) (node (lf 2023543) (lf 8560181045397803286550) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 123154362794070) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 8486340043499488362550) (lf 12819226791) (lf 12819226791)) (node (lf 14564352149) (lf 138004682752062) (lf 14564352149) (lf 14564352149)) (node (lf 3326217) (lf 7305766427282834440228) (lf 3326217) (lf 3326217))) (node (node (lf 12416458901) (lf 7379562406379015110684) (lf 12416458901) (lf 12416458901)) (node (lf 1414164371814629402) (lf 918839882871832640) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101264032) (lf 7969885227341442498568) (lf 15101264032) (lf 15101264032)) (lf 3391803)) (node (node (lf 10805829787) (lf 126456051843126) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 125351439925338) (lf 5033730115) (lf 5033730115)) (node (lf 7047258185) (lf 6051225691885624573972) (lf 7047258185) (lf 7047258185)) (lf 3539307))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 12482986042) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1117015860944126048) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915977) (lf 7305631310497920057364) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490004101) (lf 868363) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 864785693569187884) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1130494776270176282) (lf 110514274869385) (lf 110514274869385)) (node (lf 974951) (lf 7010483408616565243930) (lf 974951) (lf 974951))) (node (node (lf 401425) (lf 136348502523990) (lf 401425) (lf 401425)) (node (lf 4362477613) (lf 864791189785149494) (lf 4362477613) (lf 4362477613)) (node (lf 118761350267028) (lf 1130531063107223622) (lf 118761350267028) (lf 118761350267028)) (node (lf 3326221) (lf 7305703377987562766374) (lf 3326221) (lf 3326221))) (node (node (lf 14563942537) (lf 8412580074508629049372) (lf 14563942537) (lf 14563942537)) (node (lf 105015911276715) (lf 105559156768832) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 5534689831825006821388) (lf 6913040483) (lf 6913040483)) (lf 3277119))) (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 15100813469) (lf 126457259802696) (lf 15100813469) (lf 15100813469)) (node (lf 112713432342723) (lf 1130507969201946632) (lf 112713432342723) (lf 112713432342723)) (node (lf 7315742797) (lf 7305793440084505690132) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000834017446539126980612) (lf 837769595577647158) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 94565114265644) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 1130507970812559392) (lf 58829979607107) (lf 58829979607107)) (node (lf 141303956185305) (lf 7305793443383040573466) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403094675) (lf 1117015860944044043) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 8412634131997808754742) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449987498056) (lf 6493929528659879837704) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326231) (lf 1071975469979205674) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 1008892084881113116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 918844282260521032) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076773038304280644) (lf 7231799293808627335180) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 837755301926486044) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 15301640282) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 138001058463756) (lf 1630279) (lf 1630279)) (node (lf 893033) (lf 1071944682310991894) (lf 893033) (lf 893033))) (node (node (lf 253969) (lf 1008908577555300359) (lf 253969) (lf 253969)) (node (lf 103915728511141) (lf 918839882200645684) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241755149) (lf 1130511269750145062) (lf 6241755149) (lf 6241755149)) (node (lf 2105533) (lf 1044936279357980704) (lf 2105533) (lf 2105533))) (node (node (lf 10537312403) (lf 10469851164) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091763) (lf 864793388808405050) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107521051) (lf 7305649318299359805448) (lf 6107521051) (lf 6107521051)) (node (lf 3162407) (lf 891820490707484740) (lf 3162407) (lf 3162407))) (node (node (lf 51129237020685) (lf 112161729380396) (lf 51129237020685) (lf 51129237020685)) (node (lf 864796144299327662) (lf 112157300277324) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 56631493189671) (lf 828753600296828940) (lf 56631493189671) (lf 56631493189671)) (lf 3342673))) (node (node (node (lf 1105927) (lf 12483354682) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 1008900880973856812) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964805) (lf 1130522263658627092) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 891813891356016662) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 109960491778120) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 125351037190196) (lf 4228259887) (lf 4228259887)) (node (lf 794701) (lf 1130522265537675312) (lf 794701) (lf 794701)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163))) (node (node (lf 10805764245) (lf 7379517370382741323804) (lf 10805764245) (lf 10805764245)) (node (lf 9076653868811560468630) (lf 102261695660090) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321753) (lf 909828288926007304) (lf 6510321753) (lf 6510321753)) (node (lf 3211569) (lf 7969885257028256448574) (lf 3211569) (lf 3211569))) (node (node (lf 1302559) (lf 15435874356) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 136347495645270) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266394278) (lf 7453340366678639755276) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391845)))) (node (node (node (node (lf 155659) (lf 3473779) (lf 155659) (lf 155659)) (node (lf 35736342732817) (lf 112163071557696) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161600707) (lf 138001460928574) (lf 14161600707) (lf 14161600707)) (node (lf 128108541542600) (lf 7305649324896429572116) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 106507) (lf 94563771711499) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 900814490588217388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668906181) (lf 1130507970409906202) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798647) (lf 7010501423015074758682) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 123151745499147) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 8486367065097252634678) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401671) (lf 138004682965080) (lf 5973401671) (lf 5973401671)) (node (lf 3260687) (lf 882806693175001126) (lf 3260687) (lf 3260687))) (node (node (lf 972865490509791368) (lf 8265042150715703230492) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9224227824150620029098) (lf 1008911876090445888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181459523) (lf 6124985642184786214924) (lf 7181459523) (lf 7181459523)) (lf 3408193))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 15101075617) (lf 123158993305676) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311491) (lf 1130522262853320712) (lf 125907840311491) (lf 125907840311491)) (node (lf 892973) (lf 7969885233938512265236) (lf 892973) (lf 892973))) (node (node (lf 112711552868493) (lf 918834388870463542) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 138004682506272) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1153058410315186392) (lf 7231862355198526914592) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013723795) (lf 136347495776267) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1008906378532274230) (lf 12550824083) (lf 12550824083)) (node (lf 1843417) (lf 7969669054559328321544) (lf 1843417) (lf 1843417)) (node (lf 3277083) (lf 1044936280431722544) (lf 3277083) (lf 3277083))) (node (node (lf 837756402579759242) (lf 1026906483659063324) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362592303) (lf 109958277021768) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304034852) (lf 6272586616372495335436) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342663))) (node (node (node (lf 4630683653) (lf 85767678558219) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 125359358771296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504451858438) (lf 1130514566540247052) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 202317388120112) (lf 6494001593950499291158) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 385031) (lf 900825483422728199) (lf 385031) (lf 385031)) (node (lf 130304007577741) (lf 1026926274868150324) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 138004682555430) (lf 130305886822541) (lf 130305886822541)) (node (lf 25636552766) (lf 1071964474191675424) (lf 25636552766) (lf 25636552766))) (node (node (lf 10537312389) (lf 774704903854850076) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 8486367067296275890234) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 7305658325498614562824) (lf 6241869853) (lf 6241869853)) (node (lf 3309863) (lf 130855038550084) (lf 3309863) (lf 3309863))) (node (node (lf 10478164980977407000588) (lf 125355869110316) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 860289795624386718) (lf 112157300310092) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108608643271) (lf 7305676342096147333132) (lf 128108608643271) (lf 128108608643271)) (lf 3342681))) (node (node (node (lf 581639) (lf 13690830855) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 819749696221659180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528713) (lf 1130493676490096662) (lf 4899528713) (lf 4899528713)) (node (lf 1859795) (lf 7231979443291280621590) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 112159514902604) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 1117018059967332404) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 138002266783818) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 7969786163542802956324) (lf 3547567) (lf 3547567))) (node (node (lf 10805764233) (lf 8412535038512355262492) (lf 10805764233) (lf 10805764233)) (node (lf 16711688377) (lf 1026922976736215098) (lf 16711688377) (lf 16711688377)) (node (lf 6510288929) (lf 7305766411889671651336) (lf 6510288929) (lf 6510288929)) (node (lf 3391797) (lf 1071984267414536254) (lf 3391797) (lf 3391797))) (node (node (lf 270367) (lf 105565330604086) (lf 270367) (lf 270367)) (node (lf 9445602264933595545776) (lf 1117015860944044118) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870067985174806694) (lf 7969885229540465754124) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 10625756967207516225552) (lf 125357211287616) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 1130485978969063432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830516477995) (lf 7305703368091958116372) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155211) (lf 100064618266676) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 918828889097732140) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874296258756) (lf 1130522264061280282) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577781943) (lf 7305658335394219212826) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 125353654517850) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 900819987072614454) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7986667591) (lf 7305541231908302716936) (lf 7986667591) (lf 7986667591)) (node (lf 3195157) (lf 1044936279760633894) (lf 3195157) (lf 3195157))) (node (node (lf 972878685320413320) (lf 918820091662532636) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9224227823600260169882) (lf 8412724209487914467392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789603) (lf 7010429357724455305228) (lf 15369789603) (lf 15369789603)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 136353133035596) (lf 2885984291) (lf 2885984291)) (node (lf 15369576645) (lf 1130484879725854732) (lf 15369576645) (lf 15369576645)) (node (lf 15906676941) (lf 5903651740395191353366) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552966797) (lf 100062672109579) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532857727317475340) (lf 900819985864507444) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 1130507971080994852) (lf 1679437) (lf 1679437)) (node (lf 1153058409375531192) (lf 7305658338692754096160) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 7748434236364146507923) (lf 102265050841116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 1026920777310224438) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930377) (lf 7305604282303086018568) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440925) (lf 7969885249331675054128) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 1008892085552283676) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228309039) (lf 109958277054536) (lf 4228309039) (lf 4228309039)) (node (lf 130307497435301) (lf 7969687071156861091852) (lf 130307497435301) (lf 130307497435301)) (lf 3260747))) (node (node (node (lf 11074084997) (lf 85769020735499) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 15301689444) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 1130491477332590612) (lf 127007486189767) (lf 127007486189767)) (node (lf 974899) (lf 1071950179869212694) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 1008911876090232843) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1008916274136809524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062962225558880396) (lf 1130512369530224682) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303889002688) (lf 7969903254934091546656) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10256632915856606773254) (lf 864776894657495068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 8265042167208377647162) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839366271999406604316) (lf 7010555456314998652936) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3260715) (lf 130855172767814) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 12482723892) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 1008918473831350348) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805324288199) (lf 828759097855049740) (lf 135805324288199) (lf 135805324288199)) (lf 3178845))) (node (node (node (lf 1630343) (lf 1138778) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 7084387488397454164012) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047028805) (lf 138001058545686) (lf 7047028805) (lf 7047028805)) (node (lf 991349) (lf 7453367393773962166294) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 112159515033676) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 837769592289312822) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 1130512370872401982) (lf 1728707) (lf 1728707)) (node (lf 3227913) (lf 972878685588357156) (lf 3227913) (lf 3227913))) (node (node (lf 14563860617) (lf 837755298638151708) (lf 14563860617) (lf 14563860617)) (node (lf 34638576050203) (lf 8412616123096857378880) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288929) (lf 7969876220142187741192) (lf 6510288929) (lf 6510288929)) (node (lf 3359031) (lf 8560262136579375169606) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 12214550582) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 1035951066443415642) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121032807) (lf 6493929535256949604372) (lf 8121032807) (lf 8121032807)) (lf 3441003)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 112163608428616) (lf 15100813471) (lf 15100813471)) (node (lf 11953832472922519257092) (lf 1130494775062216712) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13355929156955920744490) (lf 882806691967041556) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1155085) (lf 9328869428) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 94565114232876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1044953874296258696) (lf 1130494776672829472) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1693419988264583272) (lf 855785094605422618) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812127763) (lf 136347495645195) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 9150485880549023481910) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 828743704423596040) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 7969786166841337839658) (lf 3211543) (lf 3211543))) (node (node (lf 50031738707987) (lf 8486421093999130017820) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559213) (lf 1035933474525855808) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069)) (lf 3260741))) (node (node (node (lf 872488965) (lf 100064618266635) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 15435874390) (lf 11476967587) (lf 11476967587)) (node (lf 13758931077) (lf 1130493675819008012) (lf 13758931077) (lf 13758931077)) (node (lf 16040902830) (lf 7010483406417541988374) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046286980976582794) (lf 918836587893719098) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460059301) (lf 1026920777309929524) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 1130496976098770982) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105595) (lf 7305703374689027883040) (lf 2105595) (lf 2105595))) (node (node (lf 1243008891726479364) (lf 10469720092) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 34638307581975) (lf 9150593966940080570422) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869907) (lf 7969714090555602108424) (lf 6241869907) (lf 6241869907)) (node (lf 3211553) (lf 891817192172601406) (lf 3211553) (lf 3211553))) (node (node (lf 51129237069845) (lf 11543150636) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115691372703) (lf 1026930673317609544) (lf 106115691372703) (lf 106115691372703)) (node (lf 1062975421309026468) (lf 7969714092754625363980) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 11543085067) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 16643981418) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278150) (lf 1130500273425743892) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13651122103079349665842) (lf 7305703369191469744150) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302667) (lf 109960491647048) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488437388) (lf 6040502324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 138004682588202) (lf 16040714439) (lf 16040714439)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279781031942) (lf 1008892084880834588) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 102260621885498) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794711) (lf 1071953477464621064) (lf 794711) (lf 794711)) (node (lf 3440941) (lf 130856380727384) (lf 3440941) (lf 3440941))) (node (node (lf 846764701413228692) (lf 704564) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691389089) (lf 123151745499222) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941383) (lf 891813890684928012) (lf 135805726941383) (lf 135805726941383)) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 15033524320) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 864785692227010604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286921) (lf 1130522263792844822) (lf 5973286921) (lf 5973286921)) (node (lf 991351) (lf 1071965573032230934) (lf 991351) (lf 991351))) (node (node (lf 3288473609) (lf 123151745466379) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 837769593363054646) (lf 16040452263) (lf 16040452263)) (node (lf 14161584277) (lf 1130512371275055172) (lf 14161584277) (lf 14161584277)) (node (lf 3178765) (lf 7969885242734605287460) (lf 3178765) (lf 3178765))) (node (node (lf 12416360585) (lf 7527136358968959959068) (lf 12416360585) (lf 12416360585)) (node (lf 1414164371814563866) (lf 918839883140268096) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140752589619360) (lf 8560181037701221892104) (lf 140752589619360) (lf 140752589619360)) (lf 3440955)) (node (node (lf 10805829783) (lf 12214681654) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 1117018059967332442) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738633) (lf 7305604288900155785236) (lf 66527500738633) (lf 66527500738633)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (node (lf 855771900802187414) (lf 123157785346106) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14161584323) (lf 1117018059967381604) (lf 14161584323) (lf 14161584323)) (node (lf 136904835899593) (lf 7969714097152671875092) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13490069641) (lf 16644104312) (lf 13490069641) (lf 13490069641)) (node (lf 58827026571307) (lf 7527172396562072010796) (lf 58827026571307) (lf 58827026571307)) (node (lf 128107668906183) (lf 1130496975293464602) (lf 128107668906183) (lf 128107668906183)) (node (lf 974935) (lf 7305631313796454940698) (lf 974935) (lf 974935))) (node (node (lf 9731940489) (lf 136347495612427) (lf 9731940489) (lf 9731940489)) (node (lf 4362477585) (lf 864791190053584950) (lf 4362477585) (lf 4362477585)) (node (lf 14094467220) (lf 138004682817606) (lf 14094467220) (lf 14094467220)) (node (lf 3162383) (lf 8560081975002093977638) (lf 3162383) (lf 3162383))) (node (node (lf 14564139169) (lf 864776897476165660) (lf 14564139169) (lf 14564139169)) (node (lf 105015911276699) (lf 1008911876090413120) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 5682263784414951669772) (lf 7181475939) (lf 7181475939)) (lf 3309887))) (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 136352864600136) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495683) (lf 1130511267736879112) (lf 13490495683) (lf 13490495683)) (node (lf 7315742765) (lf 7969876226739257507860) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017453136398098442) (lf 900819985864507399) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 1116987273641672748) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175256454401242972170) (lf 1130512368859136032) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 141303956185273) (lf 7453376403172240179226) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 125351439925259) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 918834386655871030) (lf 12282388643) (lf 12282388643)) (node (lf 1549304248956297288) (lf 828744803935240200) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162395) (lf 882806693846089776) (lf 3162395) (lf 3162395))) (node (node (lf 102814874558611) (lf 1026906483659030556) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244511) (lf 109957203279944) (lf 35738356244511) (lf 35738356244511)) (node (lf 107598678076773038304280612) (lf 7453160222693544607756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 900805696709787676) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 15435874394) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 1130507969470382092) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315726385) (lf 6493992586751244533782) (lf 7315726385) (lf 7315726385))) (node (node (lf 253963) (lf 102261695397899) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 105558888153140) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 1130512369261789222) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941693) (lf 7305766425083811184672) (lf 1941693) (lf 1941693))) (node (node (lf 10537312389) (lf 136349911810076) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 864793389076840506) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765561280206010400794) (lf 7969732104954111623176) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211559) (lf 909834889216999492) (lf 3211559) (lf 3211559))) (node (node (lf 10477894764999764770828) (lf 11543429164) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 864796144299327646) (lf 1008918473160212556) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 65427854647335) (lf 7453232280287582666764) (lf 65427854647335) (lf 65427854647335)) (lf 3178841))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (node (lf 125355869642884) (lf 6863008545114027376684) (lf 125355869642884) (lf 125355869642884)) (node (lf 40136939708425) (lf 138004682407956) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056419) (lf 972878684648833046) (lf 2056419) (lf 2056419))) (node (node (lf 1695879) (lf 112159246434380) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 126450683035700) (lf 3154468903) (lf 3154468903)) (node (lf 794697) (lf 138004682637360) (lf 794697) (lf 794697)) (node (lf 3350935) (lf 7231916400593078714404) (lf 3350935) (lf 3350935))) (node (node (lf 10134659209) (lf 7527091322972686172188) (lf 10134659209) (lf 10134659209)) (node (lf 12953526455) (lf 1116994970223067194) (lf 12953526455) (lf 12953526455)) (node (lf 794717) (lf 972878683709308936) (lf 794717) (lf 794717)) (node (lf 3260721) (lf 1071965575716585534) (lf 3260721) (lf 3260721))) (node (node (lf 2214846491) (lf 868404) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 1026943867054456918) (lf 106115288670369) (lf 106115288670369)) (node (lf 8781695141208057757862) (lf 7969876222341210996748) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 53330676293661) (lf 12885606464) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 138001997799494) (lf 15235342531) (lf 15235342531)) (node (lf 136355080093896) (lf 828753600833699860) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 221195) (lf 94567328858156) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 918828888023990316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 1130511268944838682) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986667575) (lf 7305649328194964455450) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 123154631229530) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 9150449851752004452406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401623) (lf 138004683096168) (lf 5973401623) (lf 5973401623)) (node (lf 3293455) (lf 891813892429758502) (lf 3293455) (lf 3293455))) (node (node (lf 972878685320429716) (lf 8412616103305648078876) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9224227824150620029082) (lf 1026926274868363328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181459491) (lf 6272559594774731063308) (lf 7181459491) (lf 7181459491)) (lf 3440961))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624773776) (lf 125358016593996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543875) (lf 1130531058946473992) (lf 15369543875) (lf 15369543875)) (node (lf 7315693645) (lf 8560181044298291658772) (lf 7315693645) (lf 7315693645))) (node (node (lf 95118293049477) (lf 100064618528822) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416805) (lf 1035922479409578028) (lf 59926672416805) (lf 59926672416805)) (node (lf 113263389532298) (lf 1130494776941264932) (lf 113263389532298) (lf 113263389532298)) (node (lf 1153058410315186360) (lf 7305649331493499338784) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161207443) (lf 94568469331996) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 1026920777310191670) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885001) (lf 1071939183813246984) (lf 16711885001) (lf 16711885001)) (node (lf 3326235) (lf 130854233178160) (lf 3326235) (lf 3326235))) (node (node (lf 837755303000948874) (lf 85769021243420) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362592287) (lf 1117002666804428872) (lf 4362592287) (lf 4362592287)) (node (lf 125909316706469) (lf 828747003226963980) (lf 125909316706469) (lf 125909316706469)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 85767946993675) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 138004682342412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 958563) (lf 828753600967917590) (lf 958563) (lf 958563))) (node (node (lf 385055) (lf 900825483422728203) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 918844280247222324) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131049668) (lf 1130500274902138922) (lf 129756131049668) (lf 129756131049668)) (node (lf 17249018081) (lf 7969885240535582031904) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 8264916049926136627228) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 9150449853951027707962) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 7969741112153366380552) (lf 6510321741) (lf 6510321741)) (node (lf 3162411) (lf 909835988728627270) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397525) (lf 11543593004) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 1117004865827717196) (lf 1581121) (lf 1581121)) (node (lf 128108608643239) (lf 7453250294686092181516) (lf 128108608643239) (lf 128108608643239)) (lf 3359067))) (node (node (node (lf 1122439) (lf 13690830859) (lf 1122439) (lf 1122439)) (node (lf 10847144912192639614982) (lf 8264961094718503436332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 1130494776001740822) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859763) (lf 7305766419586253045782) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 1008918476045942860) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 7379535399074901999670) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 118759604789336) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 8560081973902582349860) (lf 3383707) (lf 3383707))) (node (node (lf 12416458903) (lf 819740901202378780) (lf 12416458903) (lf 12416458903)) (node (lf 136352328261814) (lf 7527172407557188288576) (lf 136352328261814) (lf 136352328261814)) (node (lf 794657) (lf 7969849198544423469064) (lf 794657) (lf 794657)) (node (lf 3424565) (lf 7969885260326791331908) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 109963377180726) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 1035953265466703958) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 1071965572361142284) (lf 1908841) (lf 1908841)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 10625756967207516209168) (lf 126456722931776) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1613893) (lf 1130488177992351752) (lf 1613893) (lf 1613893)) (node (lf 1630362445917470794) (lf 7969786154746709934100) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 1269899) (lf 105562444922932) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 94564040491052) (lf 102815948431523) (lf 102815948431523)) (node (lf 972888033719779464) (lf 1130531060154433562) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136356019617974) (lf 1071950180137648154) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1543675923) (lf 7114276875) (lf 1543675923) (lf 1543675923)) (node (lf 105564995960976) (lf 8265042165009354391606) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839052823) (lf 7969624018563054534664) (lf 5839052823) (lf 5839052823)) (node (lf 3227925) (lf 130854233096230) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 918820091930968092) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 1008911876761583680) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 7231790286609372577804) (lf 15504007363) (lf 15504007363)) (lf 3178821))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 737366) (lf 2886000675) (lf 2886000675)) (node (lf 13490495621) (lf 1130485979237498892) (lf 13490495621) (lf 13490495621)) (node (lf 15906676909) (lf 7010456384819777716246) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 100064887128118) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 100061329932340) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5167996997) (lf 1130512369127571492) (lf 5167996997) (lf 5167996997)) (node (lf 2056379) (lf 7305676353091263610912) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (node (lf 1387172460461588500) (lf 100062672404534) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272265) (lf 6051252706886319079432) (lf 15101272265) (lf 15101272265)) (node (lf 3490077) (lf 1071965574777061424) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 9150593952646429409308) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228309023) (lf 1117002666804461640) (lf 4228309023) (lf 4228309023)) (node (lf 1062977070778040516) (lf 1071941383104970764) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342667))) (node (node (node (lf 13221568645) (lf 85771235967004) (lf 13221568645) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 136354743648356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 927851487757353094) (lf 1130493676355878932) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 811091) (lf 828759098526138390) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 105560230330379) (lf 1302673) (lf 1302673)) (node (lf 8707655931444491223180) (lf 112156226453556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756131000460) (lf 1130514568553513002) (lf 129756131000460) (lf 129756131000460)) (node (lf 3162371) (lf 8560262115688654241824) (lf 3162371) (lf 3162371))) (node (node (lf 10256777031044682629126) (lf 900805692213329948) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 918836584605384762) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510305367) (lf 7305703361494888349704) (lf 6510305367) (lf 6510305367)) (node (lf 3309867) (lf 1044946176573243466) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 12885426228) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 9150593979034708475980) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608413863) (lf 7969786150348663422988) (lf 128108608413863) (lf 128108608413863)) (lf 3277149))) (node (node (node (lf 1122313) (lf 15033171975) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 7527109346167288709164) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899512329) (lf 1130507970141470742) (lf 4899512329) (lf 4899512329)) (node (lf 958565) (lf 1071964473520586774) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 1117004867103031372) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 8264979114614571089974) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 1130514569895690302) (lf 1728659) (lf 1728659)) (node (lf 3260681) (lf 1044936279626416164) (lf 3260681) (lf 3260681))) (node (node (lf 14564139159) (lf 8264979100320919928860) (lf 14564139159) (lf 14564139159)) (node (lf 32439015923739) (lf 900825485704495168) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345441441) (lf 8560172030501967134728) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522871) (lf 1071975471858253894) (lf 3522871) (lf 3522871))) (node (node (lf 253975) (lf 123157516910646) (lf 253975) (lf 253975)) (node (lf 1597507) (lf 123152416637018) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 7010438369321756573716) (lf 66527500755017) (lf 66527500755017)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 13422477384) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 1130496974085505032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 891813891221798932) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 125353386082356) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654346) (lf 1008900880974168108) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1044953874296242312) (lf 1130496975696117792) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1693419988264583256) (lf 891813891624452122) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3422773267) (lf 136348770959450) (lf 3422773267) (lf 3422773267)) (node (lf 3959857203) (lf 918834385313693750) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 7231790284410349322248) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 1044936280029069354) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 918820093004709916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 918844280918343752) (lf 12953559197) (lf 12953559197)) (node (lf 59930162520101) (lf 8559955859918876213260) (lf 59930162520101) (lf 59930162520101)) (lf 3293509))) (node (node (node (lf 1409359877) (lf 9060401163) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 868438) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1130494775330652172) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040706222) (lf 7305631311597431685142) (lf 16040706222) (lf 16040706222))) (node (node (lf 7527046286980775231620) (lf 102260353220619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 864793387331960884) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241755205) (lf 1130500274633703462) (lf 6241755205) (lf 6241755205)) (node (lf 2056429) (lf 1071953479075233824) (lf 2056429) (lf 2056429))) (node (node (lf 1243022085866012676) (lf 123155772080156) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 65424633159703) (lf 1026920777712959542) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869899) (lf 8560009900915381501960) (lf 6241869899) (lf 6241869899)) (node (lf 3244321) (lf 972881985465417790) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 100067101294636) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 112156226535500) (lf 105015911309487) (lf 105015911309487)) (node (lf 1062977070777794724) (lf 1071944681639903244) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 1105972) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 819749693805723692) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 1130507970007253012) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 8560081966206000955414) (lf 2056439) (lf 2056439))) (node (node (lf 1433739) (lf 1026930675263766600) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 123151745466420) (lf 1433647) (lf 1433647)) (node (lf 130855776895174) (lf 1130507971886301232) (lf 130855776895174) (lf 130855776895174)) (node (lf 3227907) (lf 7305676355290286866468) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 1026906483658752028) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1008908577555529786) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 745559) (lf 855785093397463048) (lf 745559) (lf 745559)) (node (lf 3457325) (lf 130857454469224) (lf 3457325) (lf 3457325))) (node (node (lf 846764701413228684) (lf 737332) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197744825) (lf 125351037190230) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805726941351) (lf 909828289194442764) (lf 135805726941351) (lf 135805726941351)) (lf 3342687))) (node (node (node (lf 1188989884648439812) (lf 15301927012) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1035927981061849222) (lf 864785692495446060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028745) (lf 138004682424342) (lf 7047028745) (lf 7047028745)) (node (lf 8121147495) (lf 1071967772055519254) (lf 8121147495) (lf 8121147495))) (node (node (lf 139273) (lf 123154631229526) (lf 139273) (lf 139273)) (node (lf 16040583343) (lf 9150422830154240180278) (lf 16040583343) (lf 16040583343)) (node (lf 14564237461) (lf 138004682801220) (lf 14564237461) (lf 14564237461)) (node (lf 3195149) (lf 828755801064947750) (lf 3195149) (lf 3195149))) (node (node (lf 14563844233) (lf 864776896133988380) (lf 14563844233) (lf 14563844233)) (node (lf 1414162721943142426) (lf 8265060184905422045248) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17181712544) (lf 7969903241739952013320) (lf 17181712544) (lf 17181712544)) (lf 3473723)) (node (node (lf 12819112095) (lf 105565599039546) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 136347495776346) (lf 6644359235) (lf 6644359235)) (node (lf 8121032777) (lf 7969687075554907602964) (lf 8121032777) (lf 8121032777)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p35408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c601f8c66a0ab4124656818319e541363018264a0931b7480582c719ce409c080905505f6333403590491862413419c8cf30696062463f8d0d2006055438d86d90e76415e2b68212a09b415417d8ccd00d61b7480582c719ce040481382bf19ba0b8404886b720ae0f12824c6dd20160afc66e905505f633341638ce705c2024435b8ff5078a0f3c8264ff58dba402c1638ce7057e337411b82e1067241247fa4fcd86123f341355063903a1d1282ac2090dba402c16386c10d7a1adc1e683c906ce0fd236ec6dd01ba41d236ecc4f201641bc82f8cad01ea0bc4046907119ba418c83a80e3040a080c63f8c99036e0474034902720aa03441738ccd04f60ce40aa871b0e3a1b6436e873b0e52084c2ac81a0a0eb402c83782f10d6e41d2831d00b20de0bc435b906320eb40dc1e45063989e402c837905f195a00cc8278c99036e41c466e86c10d7e0b6c11d8ccd05ce01ac01b80f5204e02340758205096631fc685811d0a8a418a839c81f0e5141c6627900b20de417c65680f5204e0bc404682a50d6e0ae41518cbb006600dc023904f193206dc05086fd0db21c9c83883c901d608142598c7f1a1604742a281a0a0e3402c81b906f8d821afc35b82d905ba026417b906aa0db0b74835c23d054541a625a8fd30996341c67f83f908c64192833c81d0f45419603681f301a21c1c38586d90dc21ef43d384eb0aae1122831c1a101a21ca4830c81f0e11417e0ff86b705e20f841e4500ba01633ca82ec6d920b71cec1095055823a01a482a50598d6e0f2482bc3cf2095414e80f873aa0a31adc823c0970359405e80b81b7012a313a808c66b0cbe01c403983612021402e35b9047208a402c67383db0792035c18750458d6e07fc1ee83c8a01740d466e900d054e32ec1548c4f00b6025417090470d6e32b481390511862414c0d980b701ae402c0d6833906960d2464c8c7f199a047411b9044a0a7019c080902705c202448298205040631fc64c811d01a2415638387090e161b6436e86e10e761ca438f82130342155c0ab505385c2024435b83cd07920d241e7904d1999414602d80950d82041c12f80b7006605f40ee904f84063fea823d00d206a337404886b701b2037c16f82fb05e2333467382a7055232ec627805b016e06cc82383c5079e0f74656904d8202409c035904b8422406439d5047a06a337480682f119ce0a9c65d82a9189e0bec666823705be03a419c834b208e31fa824c06b04d61d1436c86f101fa409c822800500f1411e02d825f00663fec64c81ef023a4116035815504d6410e39087fd0e9541060aa80790e3640fe40e86f0a07b1cf481dc81f0e2940e61ee8cf2a06f0f6c67950358d6e099e04c8266a06740cc801c115023a400a819c0690d6e0f141e4833905be0bec0ae8ccd0e4608dc13590318dca1d32817c183186140b641987f3904a1fca815c74d01a21b9438750218d6e4082133c2f7053d0986130802104cd40a635b834b07ba0f12813c1e50d6e079c0f48c9918fe409604b90208197033c0659023846e09aa7facff518fd408609581b0a03f2074383501d820a406e184876320331b6438380d0a02f06cc0da81b718ce313c80ac059016d404e6838fd31a15404635b80e301ca0f32807c803197540364e4855f138d402e35b900981ae03641e64803847609ea375c6eb10053e2633e86cd1f121a6a803c0750806116a802c023006e097a801cffb19311bbe366882f0dde400641086ba9fff19a47fec4350a013fee35b8ff9812e06c27c6c67d1f193fde1a48cf29feb0d2c67943c786d61ac21e2c3c701d20f123bbc0eb07911bb63768776848f091412386729fe714bc7f8c6050d590cbe09b824f065d3f967f287789fdf204c3b6c8250ed93fb621885008dd32054374878f07a53fae34986d106d21ac27f4c24100711dd641887748edf1dbc1ea86e90f1d3efe199880b8d763efc3b7469f8cea1a7a3e7c80b0cb91cc63e788310e613f9e41887ce9fcb20c44084fe19fc219ca39ac7351fc7205c3b74fe1806600d42cd4fdf85ee0a6a7eec2f505393f6e31a843b099d3f6629586cf0d5913ce279841d00321e5c40e86d69faf08fc11e8fca9fab0e3c7e58099047a0bdc14e44ab881612aa7e9c09b09b2102c2594fd19afa11ac6bd4fcf8d9e1ad27e6c745103a1d8a1c9c6b707320e4a7e5c6b707253f261ce86c89afb11ec2348d7c9f8f01d422b4fc58f5217563fe87208b9b11642e685d50ce53f0e07080e700713f0635d87e71f7f205c4134241847e09043394fbd80ea136422b4fbb8d221aca3ecc81d0fb13ee629a86b49f6f0c5c7dac0e9045d3ece308860d0d221ac435e86729f6301bc08780889f5f01bc24880889f5b04447d5c3e7062d3ea617986408957026c26c84aa9f4f15146154fa58da61b227d1c6bb07a6208c412878c9f430e843644f9f873e1b227cec83110413e6e17c829e9f331894251861a9f2f19d434e85a71f2b204c3f2c8250fc93e4e15886bb0ebe20144144f918c721b227c7c54b0946151a7c6c69d1f171b347c4c8111f0f20c44174f858d9e0dac29c86b09f0704cc0d54f818cea1a0c34f4f7f89ea13dc01c4f7d86460e941bc4b999732147428f8b7297332dc42908b8696272e64589852116592e6628e851f162d2de65c58b990a362de27bdc3050c5a0ac234dc6750d35) (ReplayFast.packedGroup 6 0xdd466e479b901e1e6a8c0c23d05b145fe3c487aca2fb0f6c18b517b812a1adc15d829ea2f30bcc31f50a9a15203428bbc05b057e45d611e825ea2e71c2406850d38d6e434c0aa8097022a06ba819c6b7206545c604c9136a2df1adc04c82b905413fd611d8ff4a2db017c872516b80ce03cc8b54c57807a00fc62b8c35216231728b5c0a100f645a68678700a2cf04740aa516586ea0a328aec11122b9458635b9160a2c701cc88f51618406457e17883c8a2bb4084335865f20be45041b2515b8c7e339a8acc0e92295455e048828ca23b19d488e41ad812e1b0435b82ef061e035c08581ad1ff604940f15155812e1b0435b801f00be016c0d781b103f6078a8a9c2ed054544de35b9136a1cf4084335865f0316439c1af51518c7e32b28a7c8250ef5453603380fb03d208440aa908d0e7d452e06b8316a293044418b51478f8a45163c48704a287100c22b514185de0c5a89fc173182d42c604a810b058e42c289ed05f191144ee1168580a27320543c7513784860bd41515121a042448289ac2ef04f544ce34e91318d76204c4128822a25f10ec2de512d88da44ae068901fa03e01ea894c01f00a2078c0d751278d821af40bc817d07dd44962968502a24703a4890c0eb0c7e31fa88fc2ef1005447633e869ca23707fc82f904f20f200cc00f906f04bd446617f86dca22f18042dc4815902e2052387c70f01a14456646902118ed444e63a9111a042322a887ca490abe28fa886c679063e0cca885c6b714f60ea4542510987b6322a883d09f220b170431d5103863e0cc287fc0970d6e43fa880c203079943fe150829f006603a47fd50fd824a06c287dd0d318d143e60fd9078a1ef17cc7cb502184024082879c0970d6e43ca87ac0970d6e00f401f8c4718be43ce09281d5035d420e08490829f4f3e9c60b50f18a2e0474864509385c20b8c65e500b80d2335484981f7201543be87183cca1db1adc102834b079943ae08390a6a1d30bfc31f50e7824a413a872c23b04bd405606b80dd2029314e8728c53186a06d461c4c53837e06dc62950e598aa32040dd8c3aa1bf062486f50e381d618fa85fd0bf18d2079c63550e1831219a486fc17d0a05434e0aa811d022e314a3a7c81d0e9d42f686990bd1881437666b8fd319a93fde04c82f70d6e0a7c15182a504623fda86dd089204543664078748a1af055463850d581fa03dc60850d3855a0aa465850d18e7e433e40786f4a19b30ac7e98c28a17701ac85d50c78202431c64e509583660842370c6e12129432e6648fd3198d432603480d121160572863c0fd03063072862c10501a11de64188778a187040407e8c18a18319e41988fef0d3942fe0f481ef190142f61538c3ca17700fc03c50b98d6e19ac32f81ff208a0d841e650b7903e1bfa85ac33920453e7632e86bb1f3a201a859cf870fc542c602d80b6a15f207c3a85089a1121d22856c22707e942ae035909ea1531c1c40e86fca14f025402880b68dcf059c0ee46e58f5a034437387108db31d143a686d90dca1bc43d59087a10e01f2852c0d108961c2c851c80f0f4d4286035806d198d427e11b826ca13b0ff428b844ea13700cc151509980d61adc13590230462333c17b82a2a12f41e46505021812e408284ac71f02a9424e08a811d209e321a848c079000a05523b2c81f0ec9423e84580d08dc71b8c068508d901e1c7a845c71f2113203c38546e38dc61c323b4c6e50ed1421e004844aa10b023c0488c86a10702540eb9014a103207438d507f8206328283ec069008203ec83dc07920ef034480fd01f0de1402e28b815c9feb0bec039834904f51cb63fe872c8dbb1b0435f86b720161b7404a8ff520060bec83b82d504860a8a83bd003207233ca82ac3cf042140e635b83db20670d241e250278922124c28050039fea32ec666823300d6402c15286c10d7e1adc80180c5019e07948138cad20be339c16a82f7079a0f247e6c339079e3f32801cccd2006339c81c9032a0931c2c0685033a0161b7415d8cdd05ce024403586b701a21c2c370874920460ce48195039a006339c82f9037820632b2819d037078940a63a586e38dc61c840aa50039fea32ec66682330dba025480582a50d821afc35b830105aa0bdc1518033209e32640478ff7020232b48228cf29fef0b8c03586b701a2406c38583cf0dc20f143a4833904d53fd636e900b054a1adc15f82c719ba339c04882e11fea079410281ff18fe32b4034810101a21c2c37087491fee333480d9023079e0ce41e24ff58dba402c1638ce7057e33741708091054a1adc80181b320a232647fa82fb079a0f241ab83cf18fe01a40f7901c9feb400c0d9905119321b7480582bf19ba33cc7fa8cad07ba40a463f818703de40cc2878d0c9feb1b7480582c719ce40e461882bf19ba333403582e101220a9435b90271fea0f141e7901ca07f40fc3a25039a00606cc8288c9919e6060c0be8cad036a319a7fbc07305f608ec7fb827aa0071b748248cad20f2326481c833920aa30c4033900b058e339c15f8cdd05c241dc36c871b0e8a408c666835718fe400c0f78154a0ef40e436e900b058e339c82a8c3101fa019c8248cad057e337417082a50d6e19ac32f86f10ec601e483b8309007e0f3c63383c902f60bec1b0507983a2414281cd049195a1adc81c83c4a0ef019c0b2907580f2)) (q (ReplayFast.packedGroup 6 0x3a4071806100b231048c38c48a387101425951c184e245c48da81e501ae03a4071823b04f60ce438d83b8a37f035c0748312a37b0a1c1389171210a07940339199236a034438687fd0f0a1c2c40787a70f06035c07480e3089617048ddc281061e0ce41e783b8a30f019c068870d0ffa1e14385880f0f4e1c2440f875108ce0fe422585c104fa0a041188339051a461c1dc51b98a2e31ea8dbc287193146d61748cdca3670ce413d51b18966335a8add0cf0f811e0e3c180eb01d2456a8d3c2e906ea005400b81a5094a0a423c1c0eb01d218fc13891710dba46243c18287210a079407580dd00ce33ec64c8cad230607f463f811d01a21c24385881f101e1ca43d381a50a8a342c7e984b31a0e0fdc20285170892119c67f51678a2e43223c1c0eb01d218fc36e878307a233ea3c1c27101d603a431f86dd0d7a1b0410483f1236245c48c482870d7e1adc67d8c9919ba469c16a823b04e245c414391831932079407480e300ce09ec6798339069a0ee463f91670f0546c607580e90c7e33ec18286b713fe03ac074863f235f0a1c13891712305469e1e8837514e946268cb82e519a509c607580e90c7e09c28a8c3750ade2d22815c37516c109c613882052056448e66682eb19f540ae07f827103fa081414381e501d2037403386b7199a32646568cfb011e0344383881d0de240ac66e82a3047a448465d502b850e326404781e500ce0344384881f0ea21ca407580d701ba0dd411b828d054a405c0cf81a3002a15146858fd3095e12cc68384b5080a33fc2339064a01f40ac1364271a24619ac32f814f201e46248a883a306ca46b41d1814f050e081c08e833d05d603ac07480dd00ce1adc8d38375235e09c413585c10462190c1518cdca35f07943a687dd0e4605742ae855f160e087c59951ad850e466e07580e92335469e35b91a715e945468a89190a31303a48d680eb22a24622404c825101219728c8c0eb01d246228a8d191029e03ac07490b922a146b6807814f0cd6197c1d1833d06ca1adc8d5c3a913d546a611b8375054a0a328b3c80f0e3e459a8d3c6b70abe2bca8d2c3ab15e546561d59194960f1adc58383b1168d468e2af8b44a323464407580e9234318fc36e519f854a40528cec56f042944860339120a33718fc64c519981d603a431f4081a0ee02028c8c2870412053c103518f81f645560338080a243010403c50558b82190a820ccdd22de32ea37ac46d008601ea143c6f5224207ec8b8828710071af40488093193e437428b857f0ade23f2143c28722e2463a143c0ff1006448410181e500ce0a1c00290f502aa0ba4847428781fe200c890820303ca03ac07480e301ba019c35b8287035e00cc01a81150966055439087fd0e1a1ea406882e904fa33dc67d85c10bc2427467a428783f601dc143904104060a1c8cb81b3100644840fd81e500ce0344383870b20aa207440791910e761c7c154815b22aa32828cbc2e905c2337a143c1b30406079407580e900ce0a1c07f905501a20ba48c451938ade145c5af5055900644840fd81e500ce1c1c385881d101e1cec38f815502b6045c82a91558aba084a82acc3b21e63152143c1b322e2443c0fd81e500ce02740799191054a0a1c15580d10e0e207439d90550476455412f519181e6200c890820303ca03ac0718067014245ac38086ff08c2203c40f871f0e12056c068851705d233d467d85e108b9462e2f086429007200c37ac6f5201f03ac074863f199932de01e803f187e43cc62c480383f6080c0338cb70f46207437888030082403c8c58ca4a01f200c0208cb70f462074378917103f6019c8078c9f231703ec03c500f996e1e9c407870b03f6079407580e900ce024417480d101f64542401ccb70f4e203c385833903f6080c0f280671006403c65a8c9b01220ba407d80d0a01f45c44018cb0996f32dc8b8833903f6080c0f280eb01d2038c06e80670d6e09ec0198037035e12cc0d98ca919ee335c07d809105d20344383881d0e760eac108480381d2038c4014cb78672448407480e300ce462c8c885c1213a403c2f08803196d403e19c80e901c6403a8c8c0eb01d2038c1418643047632ea8c5c09322e244840fd820303ca03ac07491910c86024c8b880670b8242742f08cf5194e462c66a519199f632b466e918b85d241f2848c5c104f91c6e1e783168deb44840fd80770dea1c6c820c0fb21863282814c06720521f743a6826b0026001c82046f58dea1c6a814c0670df21c8c84846f58dea0bac8c581fb03ca03a403380fb01e630ec879917b18aa327c08b902920451c6e37a82eb23160794033871b0ffa1c343a5826b001e034238dd18b0e36464c8c85089a11209c28c8c1fb01d603a48a8471ba3164084101866b0cbe09a41b289f48deb462c10181fb03ca037403386b721ea329407d80790de21bd440e880f0e361cfc0aa815b022a15748c851958d6e0ea457a51938e821c840f280dd00ce1adc0aa815b022a155c8c8c1af0366084a8c7c0eb01d218fc66e518d8ffa1e128c5c20301d603a4890833d231318fc67d505381a2414c10a512181d244828c3c3cf22030a94187505583ca035c07486c10d7e0b6c64d9055061d41ae35b82f12201418600c80d120c21b6a3abc7dd0ead32ce35b8cb3199e02648355183a30632628b7c23d22dd4616176863ea307) (q (ReplayFast.packedGroup 6 0x26c25951dd80e60bbc07751db99ba32ec62751d988ee13aa8c5c2fd2315475e177863ea38b019c8e251d581b603b418951d385fa18fa8e8c707103a1bc48909040a0530cf4814519185ca0bac65f517b80ce1adc6638cd501320be4151823104d932ee176917a817b02f467d80bd23a232ec0f9808f01fe0ba403380d10e0e1c2c40e880f0f7a1e9c7e991911a0d06760ce84b2a323019c236809b0abe156422484eb07ee12d42584cbb817a32ec67dc6dd19f532ee65d80ed05be03fc05e91d11fa6026c259840503e6023c03380d10e0e207437886f580ce341c37a8cfe997702f407f9191017a0e8c89191d103e6023c03380d10e0e207437e8cbaa0d300f40524cbb8136023c35b8cdd053e0a8c1528037047a12c465d84b520d201040528c4ea3a3151405e8d0aa39f05bc1ae51c782de33b28d8c0db062d44de0339022a03f019c1fe901ea123019c80fc46d0895405e068870b101e1e9c2258cb98b8218f20cdc0fd01e6310a05ec0bd05fe0b7c07680df0a8a066c6248cf7095e12cc25a83f7203d066e05e82fd05be03b406f854503e6023c0cd8cb91fa612bc25984b507ee44140f9808f00ce03fc80f8cc7046e403a65cc067199203fc11b8c3da20a403a0cdc0bd05f203942a281f3197102f631f819b017a405c2a281f3011e09c435e86b709ba136c6808cf7187a0f348de80ff0672047428b855921922d7c170857f20be338a80bc54503e618fc04781970d821adc07084db19ee335c07f913719923fdc671917b20be313465481df036e24d205ed0ed202e0ba48e3854503e6066c0478067237a047407f80d10e0e1c24385881d103e203c3de87290ea21e9c0cf863f01fe038407380db09ba34042369091017a0a3280bc54503e6023c80b91b10136136c01584b2a38f01c40cd91b105d243b431f808f0a8a03fc0f9806701a21c2c40787a70e12207c3a887290e0e20743de86f100e2038406d84dd1a0211b4848828d017a067c8dbc00500f542460338231002e08dc2259091199102f60d986bf054a46dc05b80bd00ba133a8dbcc4d013e156427551b18a8a07cc0479017239a32e665c90dca02f1adc66b8099226e0a8c6588231238d067601580ee8337066c047819d0136136c25784b3096a0fdc8d882df05fe405c62451b1a1da0672822c2a7201906760cd8545236e06740cc82710d6e46f467b82ff079a0f2419c83cf229a32a48228cec8337151435b8375033600a4012802b01ca039c15191b0a36f01c40cd91cf18920bfc8db51cf8a8a01c40cd8c3d0136136c25784b3096a0fdc8db82df203d46de2a28c3d21db136c31f4c3d99ee0bfc8768cec833715140cd808f0d6e0dd48db8c3d013244dc17c82a30462471c8e6c6b72397026417c82a3006e136c25951c780ce340466484dd01fe0bac32191c58b82403a8dbc375033632e62a2808f04e21afc65c8cb180ce1adc66b8099226e0be407f8cb0a35f0be431f4cb98136136c25784b3096a00dc1fb840509ae32e480fc08f202f03fc236906499731adc16f82e501de0a8c0858cce99630a8c2368cc9047a0bac65c878381a2010480f427181fe09c2143c51718fd09c6138828701d603a43c18cb11922462c8db4cb18f060a1c1389171210a079407580e900ce32c480b81fd03fe46bc0688709103e1ca48e2918b19ba470e63f91c319f5471663c8cd519ea470e08e83750349405e1389017233203a407587830dba46ba80bd19904e232c41439171210a079403380d10dba1c2440f87510e5242140f29017034633741ba8cfaa02f079406b8cdd195a33ec80b8375054a0694009828ca3831c4406851bd8a8a31ea8d7d1af05d233d48c58cfaa35f45c46698cd5231646d28d6c80f0dbd467e8da8cfaa32345c466e4cb18f064664636c5452025312667a8fd30a8a33da61ec54521b91e0e8cc86dd232246643c1828704e245c484281e501d2038c03383a3236a0344384881f0e521d448d68c3d03fa461c62491af033e33740098119023a0a3462882a51962420c63682ab186d461e8429183034a047463f4c4983660a1c1389171210a07940339199236a03448d68709103e1d443c1819919ba31248c3919f189e470415291bca38303ac06b80dd0d7e02dc05e802300ba12cc267519fa162313a8c3c1bb18cd312607180e901ae0794138828722e242143c19199236a019c06891ad187a07f466e91870e12207c3a883a301d6037435f8cb1233e47148e391bd054a405462491c309a546f6143827122e2421414682351975467e01e91ca996319ac32f911f1f5a0d7a61ec27122e2466466e8c3d050e09c48b8908503ca019c8cc91b501a21c2440f87510e521e0c06b80e906ea067c009828d054a0c4a64dcc9f036a316a61ecc3d050e09c48b8908503ca019c8cc91b501a21c2440f87510e52326c1ba81a5002a004c14682a508da46f264dc1b3050e09c48b8908503ca019c8cc91b501a21c1c40e86f10f06327c23681b7188242c4658804100f530f60d9828704e245c484281e500ce46648da80d10e1a1ff43c28709103e1d443c183010332470464d91cb000e010462b8cb1187a467c14651cb850e09c48b8908503ca019c8cc91b5225947260338156993706dc64f8c9b046a0aac14651c781d6035c06e84af0172151462651c584e245c48cc91b50f060a1c84281e501ae) (ReplayFast.packedGroup 6 0x344383881d0de2137c22284b109961bd20b5c1f3091a05ac14287830f47424c1738cbe8f0705ac13880ed0d6e1e0c1e6833909b6023c03380d10e16203c3a486d7226e332236bc08f00ce0344385880f0f4e41c20b5c6b701da1e0c26d80e108da12340478067196a0a8c118823d207205ac1718cc9195e010403e86f1103a1e8c838416b81da1234047806719c632cc1fe804100fa1bc440e87a30dae112400c85170a1a04646398ce502d6317281cc0ed01c21adc236827107920f3c65a829f054a019c068870b101e1d2480d827101da1adc1e6833901c2426465f4cb5999e32f417190388f07136c07680e108da123404780670d6e47a48c382a3047a47b46618cdf196a0b8c3c151ed891a023c0339191234147a626d80ed091a023c03391a9a32e46868d080d0a30f03b4246808f199e334c65e82e5207332e43d6502b81a23434384448d83e612323c2c56f121d1236815848d05de0e8c3c29186a05712348b8808f00ce40e48cf80d119f61e1424682ef22e201cc05e819704e21adc815811101de460c46150398f0a475c2464c3f897623b23c2c48d0f0a40e461f86dd19d713746754c3f8f0a30fc36e50bf889200541fe815d18f530fe3c2848d04e20bbc35b83cd06ae417c35e857f074642fc8b880bd011e019c61f91a901a247441458bf723cb15745f151d18d6e2d848e1c55d16b946a626d8785091a09c417786b7079a0d5c1d1905f217e019c385880f0e3e46a463d811d2377145c0ab51a98e16203c3d3848d05de41c261fc6bd0afe327c638856f0a2e2f723c2c1f3235233ec24691712352467c047806701a230fc24682710f0a07c40f791c318ed1e168d48cfb091a45c48d4919f011e019c068870d0ffa1e14385880f0f4e1c2440f87510e52036c1778073017a47441ba81a5002a004c848828d0b820a948dd51c399d201cc1a691350066058a8d4c48d22e202f404780670d6e136c26e81f3235233d46078cd51a020dd41748b6501a2184c30a86cb0e12207c08fc7290ea21ec40d181a5234e047c25351a9811e019c8d480d1238647941748ce8a3cb12348b891c319a146de35e82090ade15fc8db51a989b646a28e1c4db01b612341779171011e019c8e191a901a23eac8e7cca505d2327a8e1c48d22e202f404780670d7a08242bf91a901a215bc8dbc6b716c22fdc14583b319a546a624682ef234332e4622c70b101e1e9c384881f0e52407c84891e919ed1236622848d05e246828c3c63f19f5311662286dd0919422684480d0988b12340f984dd0d6e0bc413883c907b633ac24686b705e209c41e483db1982123426d86b705e209c41e483db011e461c1738cb919da0ff480f86b705e209c41e483db017a023c3d2881f0f62129c25d8cd1197631128c3c27105e21adc1e6833900ce0344385880f0f4e1d248c39091002e09ca8c3c2f1197145162a98f9c8243068c0d284a70c261854365811f8aa6048408f8f9c9a1b207c3d84cfd81320bb407744af813612ba246c48d19fa45e467d4cfd891a45e4891808f03e2019c0688cfd08fa47440f8808f017a1c2440f87292056470c0b88d0c99fb1c2440f87290e0e207437881f1017a023c03391d106ea326e8db81a48f5b019c0688707103a1bc403e8007201d123624687ad19ea137467d4c4b89723e723d6c48d017a023c03381f10f5a448c0688c3f8e12207c3a8872903e2023c80991d1234e1c2440f87b10e5207c406d80e1017a023c80991d1094e0dd425a84b70976068c67f8c4f0366017405c47ad83e203b4070808f0d6e136c26e8d01198e0bac06887070e12207440f86fd0e521d443d887ad094e00248d38cd519760a7c62582a501491eb617580db01c2023c25a84b7097633f46258cbb00ba33548d480ba891b1eb48bc8cfb0f5a45e4891846d017a023c0cb827100ce19ac32f81f101a21c24385881f101e1ca43d38c9b228a0444246809b096600ac01a80ef05da461c8e7816296a732f465d8c3e891b1c2c40787a7017a47948488709103e1ec4236808f0d6e342c66691d10a1a129c2e183751a1a12dc6878b53091a33fa8f2c3fd1a1545168bc902b8d7a15fc05e86b7195a47442b7902a993711241fb83fd23be342a3d6c7ad198607cc67d80ed017a023c03384db19ee0ff464d90719972407a64dc7a50f4e207c40787b10e16129c06884bb05ce315e6238cbb19a51eb62368301011e019c0f887ad224603443838709103a207c3788729228a0a1c62b816520e201ea62bc0e7017a065c13880670d8219ac32f8c9b02c60d740b4807b03ba010462b51458e16203c3d38707103a1bc4658c46d00ce47923d6c1f1011e019c8f787ad23da034417585170a1a31bc0b88cca8f5b136c0f880ed01c211b404780670d6e47c406882e905d632c465e83fd19760a7c2248c3f054a1eb425d914520d147c603387090e16207c40787290f4e47a422451ef89b607c405e808f00ce1af435f857f23da034417482eb196232f464e8cbb0ade134c61f84bb178d47b626d80ed0e121c2c40f880f0e521e9c8f48cb9212147ae073866b0cbe326c0b1817706b9326e0f880ed01c2023c35b8033022a048c15181a503420dd464d51e983e202f4047801507fa06941ba8cb0a3cf03448458156a3cb01ec0048448a17f065c35b81e7217e32948f1c3570799478608591dca3bf)))) (q (q (ReplayFast.packedGroup 6 0x3f4c86e8cc718f2024419e86e2a113019c844908a99b7336c666508b81da03840338c45197a31c4049833d01a2422c86b509b88da03fc07680e100ce1b946228c63012200fc8955087894a326c84980e70d6e038413881b1006603b413e85c1054646d423680ff00ce07e466e809101a21c1c385881d101e1bc43d39086a1271adc07680e104e206c401982a3022a4084849909983ea31fa849d1b501fe019c66e9089812241c6068870b101e1c7c81ccccd00ce31fc66dc33d02a9313e6569079189d32d62ae8be0995f14542898f9c993700ec64c44a5807609c436086b705e603fc2528c8d012e41440d88027024a326c01d9115191a43d403384db09ba33dc67a83fd1969129617984a50c7d303e35f8097012a026c61c84d3187e324a252c4a5007607e426e80e701c203fc179827100ce1adc6078c9101220ba481081b101a231e408a870b101e1c7c0aa9071067a331a252c03b03f2136c07084a501fe0bcc13886b7195e3114649809105d240840d88c7b022a145c5ae83b1219132be657917103f2039c07080ff05e609c403386b719b640840d88033022a09f42e0901f0dca1ea417487fd18e21c848dd4cdb995e45c401d81f901fe0bcc64382e9160d32be01d81f909b6038407f82f304e21adc6578cc9188a324c1758091207132be0fc80e105e609c435b8cdb036200cc1518caf05d241561758cbc995f03fc6574cdb807607e407f82f3190a0bac58344a581fe0bcc01d82710d821adc2528c8d012e41440d88027024a326c01d9115191a43d4887806709b6137467b8cdb19e933fe04b90510362009c0928c9b99fe03ba252c2f301fe18fc0fc84dd09b6039c0708c9b05d20244179806701a21c2c407871f094a4154838c03b04e2019c35b8c91204206c463c8033022a055419c9134a0ab00ec13880670d6e2c1c6499021036231ec08a91ba894b326c04882e903f2019c0688709103e1b6c26e84db01c20bcc82a80910076443c13880670d6e32446638d01036208dc2528115024a006401f8c60a0ab00ec0fc84db01c209c435b8b071926332481cd021036231ec08a8ceb867a459a64dc2f3007609c436086b701fe326c8b88c87012e41440d8812519d6477467fc10b0222078a675c03b190e408463886b7012e09c40d8812518b600fc887806709b613746228c0f19b7129465ac46d0a2e01ec2248cb3a0ce1bc264dd17901fe0bcc07084db09ba326c6078c4503f20bac657c2f3160d303e01d82710d6e32446078cd4993700ec13886b7190a303c65e4c45807609c435b8c9319ae303e84d81b0960f32e4372c06701261b9480f403b81fe00ea3b1d0730f491bd629b85788daf0f445a3448da32a2c1a0b5cfd30bd9047e04c80d10e0e20743b186b72112403c19c8231232a0a841528308817b0dd419e8af48077047c36e811f0dae07cc08f8cfb0dea026408f9123011e019c0688707103a1bc40b5848d1a0e01d46229013199a00ec03e846108ee450c67f403b811e019c0688709103e1ec439480bd007600240028007007a129c0d08c0f189e12d40d982a5017d1bd608f91230de9311608f8c450daf45c48cf8cfb03e2023c03380d10e12207c3d887510e521c1c40e86f122e21b5a622c1f3023e12348918cfb023e03b407086b70dea0a8c14f8231054a3334607c08f00ce0344385880f0e9202f480d826b0672465237ac08f00ce0344384881f0f621d443948707103a1bc436bc11f02d602f40cb901319ba460c8d386f509c6129a246c48d19ce047e0b582710d6e047c17f83cd0dae474c1a48cea8daf123436b90e904e21adc17f83cd0672023c03384dd198e0b8c0f98ff701a2436c66a46d799c21374874411f82d6123405e808f00ce1adc62286d722e2474c8c484db09ba07cc6078d0119ea335406883750e122d9440f86130c2a1b2c08f46d783e605ac6228c9b011e32bc66191af05c61b5c6694caf811e019c0b58c4505ca0344384881f0f621ca4383881d0de2326c05e863b195e0dd437a81a5002a004c27191c5094e432a657c16b193618ec2e0863f05f2023c03380d10e16203c3a4917b195e174423f8cda9937023c03380ed09ba07cc6638cf505d60344385880f0e9232e46638067213e45ea622c48d011e337c67081f109ba46bc8c58ccf197e464436bc237238a18ea0b5c16b0dba07cc0b586d722e2326a36bc16b011e019c89186d71966034236bc46d0e0e2074378915482d705ac874816b23a607cc236848d011e019c36b919701011b5e24686d7188a46441718cc2988b05ac236808f00ce034465791cd05f241546224caf811e32f488287ac8daf123466f8ccf239a0be48f6416b8dae32cc0b591710dae1b7464dd19f195d1bd605e808f00ce326a36bc1f309b605ac8b880ed08da123405e827100ce1adc37a83cd06720d5c65a86d705c2402c5f1828b16b91b5e236808f00ce0344385880f0f4e1c7c85f86d72371402e28b8c72996b111466b8c7107fa402c28b872522fe112237ac4db01da123404780672352136c0b5917101da1234047806719a6333c17291a082d705ac37a8cb383e233ea37ac16b0f061bd41428caf88da023c03380d10e12207c3948707103a1bc405e819700fa001467d918303491e0e80191228deb1afc360848d01da038435b816b19ba0a7c151823d05ba00dc222808f00ce) (ReplayFast.packedGroup 6 0x9c417d86b7079a0d5c03e81f718e5032e0cd828720be032a0cdc287094a00ee01d82870dba0a1c17f90ec807700ec14386dd050e408417f90b90197408403e81f703da31aa01dc45700fa03140678287007609c403386b7190a32240658099206a0bdc15182a507920f341188fcc819700ec649807d050e09c435b8c9b190e0bfc1e6833901961d3431f863d0fba13742e087ab203e324203ec287033603fc03e84df0db901f60cd809b04e21adc03e81b1006a12cc07684db0f061d1203ec19b08ae0a1c01d8c8519120b8c03e86dc833703fc143819b04e21adc17d83cd06ae0d241e491710d821af43708b0720a2311462dc22307e9311635b8b0704e20a1c1e6807720be439a583c2870076443c64d8c8705c20a2c644905f0c7e320463486bd0d6e13742bf919319211b86143819b04e21adc17d80670dc2025c0d88115160e0344048809318892c1e14382710d6e0bec1e6833900ce1c2c407871f02aa0a1c13886b705f60f341a4803b22251b86143819b094b09c435b82fb079a0d2401d8c8a83370a1c335865f094a1b84810819b0f47458483583db06c11b8607e80fb050e00ec89e8c80894b0a1c138866b0cbe1adc25282df07920f341e78339160e025c8109051036242e41b081b3006604541ed82a30f461b82583c6b7050e09c416f83c90076321417191091911129614384a522321d1635b809704e206c408a803320a206cc810828700ce0f241e690b905460f3c19c86e101220344383870b103a203c39d871f0422055463544a588ae00ec6448c850076324c049828704e2019c35b80d11fee1c2c64d8c87101e0bfc3a490b50799115e143803b04e219ac32f86b705e20f241e683db22220d82143c03b04e21adc1438c8d012e06c401a845719ee12cc26d8cfa88af00ec1439115191a1adc04b8271036204540138033094a066c0498457198645c46278cfb05fa07dc03380d100ce1c2c407871f2366055222bc09300760a1c88a8c8d0d6e025c13881b1024a317c82881b3094a066c87a90bb0de6207c37f845703d2329483c8c470976028a22bc4a5050e337c01d8c8d0d6e025c13881b1024a317c0cd90bb0de2207438382e30126019c0684287894a0a1c22b9171189e137c0fc84a12026026c13886b7193606c40cd812500ce33746308c6689bf136c8e94457894a0a1c8c8807d013609c435b8457036200d484984b288af464464d807d9fa600ec138806709b647348ef8035080a3fec6478c8919223214643804308ce03f403e86f1103a1d14883428789be326c810909909be2c1c8b88c9b0d6e025c13881b1024a045401a8033094a066c81091b5050e019c62d8d0118f6318c66b803f0122034403980670e0e1c2c40e880f0de21c7c03d815508c20ce422b4c5b89be2c1c8b88c9b0d6e025c13881b1024a12940cd91b500ce024c62d80d088af09ec076845698b71c1c40e86f100ce41d2583c1f9094a137c8918c9b0336408462d84df2246129464d80930d6e025c13881b1022a066c810806720e10a1e26f84a5160e45c464d9021033642648da828698c3024401f912c987b0f44108428799361adc04b8271036204548108067187a024c068870b101e1c7c63f828702ad30f60338cd718f6024428b91e6960f137c8918c9b1a1e024c68544df89be474c0fc84a509be2c1c0cd863f05f246440338c3d197a32dc048907a987b129426f8c3d160e025c810827103361adc0d880270c7e0be401a919118c233fc663845e99ff40a463c4cc7846e02448e24c61a05231c2583d1910076324c642803b235e321c11b8093160e3222628c5430a7e3e7261ec4df23a6137c61e902103f212940cd91910c7e0be46288c5b999240a463d419b84e203ec07e9097033531461fe809323221adc04b827103620454810806701a21c1c384870b103a207c40786f10db61c7c3a48c5b18a246ec6374c518d6e025c13881b1024a04548108067046e006401f8c51067a408a62dc6b7012e09c40d8812518b642ec65e4c3d89be00ec64991d3094a00ec644803b190a18fc17c8c87046e024c1728b0781fa019c0fc8c3c89bf129413880670d6e038407380ed09ba03fc0fc84df204206c40198115024a0a8c6278b071a0231e4630809301a21c1c385881d101e1bc438f90bb02aa46cc6634b07894a1adc07680e104e2137c0d880330546313c09281f901ce2c1c13e85c12135313e8cb9189199d2c1e35b80ed01c209c425284df036200cc1518125022a40840fc80ff00ce4644845809101a21c1c40e86f1160e332485d8c62960f12948c881f901fe03b458344df807607e407f84dd01da32246498c9105ca2c1a252c4a519f6129413884df189e0bbc67f8c9a989f129489184df04e2326c67f82ed03f21adc04b827103620454810806719ba40e404887210ffa1c3462780d09a1f1adc04b82710362045481081f918fe0a1c666833d2192313e07d80f3189d33fe36086b719fd1b86638914d193d137e07680e701c2129413880670d6e03fc84381f9211245c48da8c9b204206c40198115024a09f426f84a11fa6437463c809101a244d438583390dc1137e8b891b503f203fc03384df0bae337404880d10e0e207437880ff00ce319c687803f08fe01ea844d08703f2129489180ff01da038413880670d6e326c81081b10066045415190890942)) (q (ReplayFast.packedGroup 6 0x3e9c0828cb9023d302e0d186b705f2026414f82a500fa46440f8808f181633246718ca900d60f44080901a981701f40d182f921c61afc360809905f21adc14f82a3047a0b741188029054a1af436083f1232207c40478b071816041c07784dd0afe428460788b11939303e04781f1232225c4385880f0e9232e41364c0b8076307460c90c300d60f4480d4b078d7a1adc65085450afe15bc5c683a916c1068e03e803b034630ac5838b53830633b2583ccd706ea338c36086bd07e232a41e88afd8d6e468c5a34a7980760a3461049618e1a03423c2c17306c91d3636086bf05b2077c3a683750f0a151435b8b4714f20f441548c3a8f0b1adc6508c43036e15144ba474d999e310464f81b707a215144c046d780761adc60f8c2118323e9c1ba86d6834701f43a681a30f0a060c6604785834632f41ba807d197e1b0435e86b707e232741e88545168d068e03e874d03460a362a281830d8219ac32f86bd06ba0fb424641a380fa1d348c886c10d7a0fc43c2810700d607c404788c306ea08dc4b88709103e1ca43a8828d054a429c4b081b30346067c08e91bc92e30344082907e92c3041c36086e78dce429a461c6bd0afe333c64f88b187a215142b78b8c8f0b1af4360807d07e21afc26981df0d821afc16c86bd0d6e15fc3c283750a8a25d45ab8b61168e29e404f820f18751e1635e857f199e310464f84bb07a215bc5bf474da32207c4047803b183a307c610806b020a0dd411b80d10e12207c3948751051a0a9415482a71822306c04a805b017a420c0848c13016e04640d9819e817b0dd43a6407d80fa466c05e878519f522b60c18ce8817b1e14685866b0cbe22b41b2878500fa02f410348ad80fa07f43c280d701d21b0435e812102e622961f783168f0b466403e47838a6e16023a6c6bd0afe00ec35b8fa7183215bc5b046cb8d6e2bf457a84a315e112ce1ba84b280fb1b2c64c86cb19f61b2c03e8cbb050a19ac32f874d088a04843c183651a161afc26988a5199a0cf48ed8c6d09762c823c1c07d01321adc176878505451d360f8808f0d9601f43a68d0b01320bb435b829f054a0a8c8508231050a023c63f91db2082341c08e88ac8e9b197c85086b700fa026417682a3006600a414f82a5197645bc33587830e991b2e35b807d01320bb41518cbb007619ac32f86bf09a6461426e86cb192232346498c17190a30e43c284bb06ca31a419e8517163d1b2e03e918509ba1afc65d84d30d6e026417682a3050a00ec3658c2519ee315c67a87850976151463b8517177d1b2e04786cb00fa026417686b7053e0a941518cbb22de42843a687851162332463d8d01189a0bac19e811d116f145c07c90c89163197c335836522f2036c35f8cbb09a61adc04c82ed054600a401082850d82199c4528545091a18f404485e91162449c248833d03c231646628b530376130c4cb48b19656145c287855d1a0614dc59948ad87fa011c25d80f9014a00648d68700914b1afc26986b7237a30dc25d8b5707622c823a6c03b0e9a30aa3c2c033005219ac32f878382e60d740b1474d8076307460d8c1105d6011c25d80f90e8b42a4052407d80fa1b2e0f981f91919129619e8ccc817b151424683e719e501f605e8cfb017a342c25280bd193201f436546e192c20eac4b846cb86ea19ac32f8365052215143a244a599ba02f6335865f00fa0d9401d86bf05e602f48878c8d1926305c6428c8718d201bc087833d0d9613740778095094a303a365cc8518d20cf488786150c26302c35b8c910a2e2bcc59582718d960dcc62840bd80fa09c43708075088a1374179866b0cbe0d9435f80bd021e03bc04a84d30e9a33dc6248c3f188d1d3635b8375114a230c46488bd237a128c19e8cc88dc319ac32f8365019642143708cf719ea31dc28b8545146d1b8635b83750dc21d148de85451992340419e851715e51d16246822d23a11b8635e857f23a246f42a2811d199234043708cea817b19ac32f836500761adc60e8c15184a3e9c05e427185e619ac32f836500761afc60f8cd319ae32f4638806f021e0cf413884dd01de025445b88b1094b134c25188ac84e331c466a85170a8a2caa03ec27100fa129464c44e9994a1af42bf856f17ed1296090816d09490a4635e85450afe0a42252cd0b0d7a15fc2a28cfb05231adc1ba8b610ade32b2090c03b186101f68bc807d007604840b68c16824301f48e384dd214201f413880cb210a048440f87090f4a03440b6854509ba428401d86bd0d6e3094614837507fa0a445b081710af10a462ae84a4824305b43d887510e52151401d8c1d184a302411b8375234e0484148407d819613a4640810300fa45e2274d17904e2032c03e845709d21b860818ca889d30dd435e857f096715148e844a589d2112222bc10319490a1e01d8103183109c666e803b183e05b4179803b183e043c6438cd700e2032c35e8c9f020601f4077857f0a8a1e12065c0cb05d20b9c66140cba0aa334a03ec4dd21424214068807d0196036c0cdc2f3062d032e35e857f00761b041f7913f0076032c0b98c24819700ec1ba81731f4e474203ec70d0ffa1f6c384881f0e52334c66b8c8719aa327c2a2856f0ac214348f58cd880770a1c01d82710d6e0bec1e68349079245c436086bd0336032c1fa907920de01f4806911b217901f601d82870196) (q (ReplayFast.packedGroup 6 0x430c60a8c19067a07d41e880d10e0e1c2c40e880f0e761c7c0658c13024a42540d740cb822e055205ec0bd00e601f481080970cd6197c35b80cb03f606c4019913506be0f9c8ae40cb817a01f40658ce900763094039810f05de047c89a803319f63fec07591d2819702f4177917100e601f481086c10cd6197c35e86bf01960fbc1af81ad223e0cee16d810b062d032e03e80bd00e60cec89a80331ff6408406580d70312079407586b7012e06bc35e857f094a32a463d8d090ada143c59683b116bd12960d982ef22e240848eb919f18fe01a418b83cf195a024c081904a867702f417780cb021e047a065c0bd00fa00ec61580cb1861047e1b38316819700ec60c81eb01260bbc8b88073012e1adc45884e9023e1704321827d01d600cc0d840bd80fa025c35b80bd03f606c401980cb0d6e454a065c07d017a4084335865f06ca00ec065874d03f641440889079221e408419d822308ae1b2c35f84d3094a342a365c6b7012e06c408a8027221e408435f82f301de134c26e81f90a16335c63d8c4d1a02024445b450b9042123222bc7a718e90cfe01d8c2286770f9c0c1848d00761afc60e8c2b182a0cf425184d30d9502f603e80bd19ee00ec61280970d821adc19d8cbb05da0a8c01981af03c605f4674433b80763094462806f021e02242308093194a065c88a81e919864084148910f0196334c309861508ae0344383870b103a203c3de871f19d207a401d8c25181a05f40c48c5f19f2045c2ba815502ae13ac19d833f0a16312a3a4c82f091902f603e80bd021e025c36086b70e9232ec17682a3006606bc0f19127062d1d2603e80bd0e92448c36086bd11860fbc45280bd021e22b2462c0531189229608790210d821afc18c82db21e62292456c0970d6e0c5c45680e921f9231604b86c10d6e44a2252c48d18fe128c25286ca918702f40be9021114b342c63f81f518ce40dc08b88a4915b1b0418b831901d20b1c0f19050914b0a440498c7f01a21c2c407871f19b520be2518c750f4e1b2a3a4c2f300fa02f408786c10d7a1d24452482189461b2a3d3c33d19811b2e3658b028e93438405e429180d201ac63740bda042025c01d8c1d1856306460a82eb03d60cf4618809300d600ec35b82f3050e0344385880f0e9202f41398231046e0a8c60f40bd85e632e203ec07d017a324c64c88b119220ff4148882f22e242146468c8103d622c4648806d190e0ba4644810101a21c2c407871f0f4e1c1c40e873b07a21af436083f105fa00ec60b80730cd6197c456823b104209ec13e835f0b8208540ba844b089e146c64a48ad991245c464386c10d7e320c16a82a7138520864588c9100da0bf401d8c1700e608ec13d817d02e60ce487d4291817a324c03e9171193222c464883fd05fa323464382e90076305c84284e9192e11ac1488c810306322a148c06d03d6040c80b40bd852233a4148882101791d364568c248e5312242f14291817a0a443a687288f6307f4077474d8cd206140bc85028e5300ec1ba86b71f4e2812274c2ef0ba618f2148c07d017a00ec8b88c1f0306334205ec29119ee01f48b89085017a33ec65281e719be04048b88c4f116233d403680d10e1a1ff43ed8709103e1ec41fe8cd3181a1af435b857f0a8a15bc27484a716c21584309861509720ddc65742918d7a1b0405e83f100fa45c41488ce31952335c1e8837515f91b5e11d8262852301f405e86bd0d820fc48b886d70522230a36bc07d11620bf405e86bd0d820fc436b81f122e2313c84291d301b61d3446188c5160e01444b887090e16207c40787290ea21e9c8d3863d22e222c446280730b82174c53c8461011129e6225864b1a091b5e8b886d68967040c07c8c3a823f00ec60f8287185230bc174806d07fa11ac85240bd80fa45c484281f3017a33dc2a28cfb0076309465291711162115c67a91b70ade01b4068870d0ffa1f6c2b085170a1a31dc0ba8cf8817b01f48b880bd19ae0dd465486bd0d6e15fc2b78b610abe2d7a05ec07d017a45c41488cdc817b01f41779171017a043c18b917114f222c446284b3023d29e68e78545236d12ce35e857f22e2040c2598c9e918b1af42bf86b700da335465383750ade2312458c4dd2315047e0f99171210a0344384881f0ea21c1c40e87bd0d821af41f7811f021e0bbc8b8908500e61afc31f831301c20a9416d80510112449c1b3846103ba44d405c8231096a459464f856f09d5047e0398367223d02f601d80bd183d01f603e811f105f322c01d8183182d06e604c8f9a80fb01f408f8c8d190a46446448c810202324c04981eb00d60344383881d0e760f4464081012339047e08f81b919d2208601d8183184906e608f807d19ee06e4661477b85f2190a146c06f00aa02220dccca503ce023c66f810100d60b8c068870d0ffa1f6c383881d0faa151435e8c0d0d6e15fc274856f16c2158434386cd105e20cc418882510421dec0dc8379063e2b8a0dcc6130d7606e425c8554823f047c458828c8d970ea436548b199e600ec817428d823e342c03e811f19ce01f408f86bd0d820fc42bf88b11959068e04c86c10d7e1adc836829e823f00ec60581a3023e2d4c61541a383460be4871411f8d7e1b0403e81a301320be435b829f054608f416e8c0b021200a48c881f1011e03bc26e90a114f20a3417c803b183a) (ReplayFast.packedGroup 6 0x1fda3f7c8050fdd1ee640287b88fd320143f447d590621f523f6c8310fe11f7e41887ec8f131e243ef47cd8f121f323e2c7890f891e863c487a08dbf1ff436f47db8ffa1f6a3e5c7fd0f951d063fe87408db7207c36d4799903e1e623a1c81f0e851aee41686ba901b20ac35d480790461aea3eec8290d751f5e41386ba8cbb203432e47d5900e19722aac7d50aa91b7e3eb855480331b7c00c46db8db600623dbc67922051e9e3488ff28f4702647ee478781323f7a3b2c0631f5d02fe04a80be8177025405d427b80e609ea256c09b095912c604d84b0850701cc141427f80e609fa13ec07304f90a06039828085470264151429b81320a6a14ec09905390a7e04c829e85430264150438f8d6e0e3a22cc07508b1058e03881628173025405c40b7812a02da044c06f01110e5635b839487231adc1c8438d8d6e0e323afc0971f0506ae04b81aa8353025c0d441af812e06ba22dc07508b5117603a845c81a31284068403b807643323a8c40b1f791d3602a8fb08e9300ec6164729807630aa393c03b18511c8601d8c268e3f00ec61047158076307a388c03b18391c3601d8c1a8e1700ec60c470980763052383c03b18211bfe01d8c168dcf00ec61246cb807630ba285c6f3103e1c5409e44b38c6a1b22252c8050ebd123607e90ba88bf18e416a44578eca1d42212c6d3073a3e4220ac0d90c810fce31c84ce87d701d422f41b18fba1e1a0d6c3f30d8a0faa068c07d0cd6197c06890210f450346068807d05e21adc1e680eb0c7e400a08fc55d152d034603e905f0d8219ac32f811f06c206b40688cbb03be059c629893d0a8a322a068c1ad023e06c4068910e8363043c03e865f0cd60d84808905f0d821b9c03e820505e2043c04a80ef00a2417c360866b0cce19a41638167011209340ee815f007202e4228842508290346360807d20be077c0d6865f0cd6047c1b086bd0d7e03446408c3909a615fc2b784bb03622662068c07d20be06b432f866b023e0d8406886c103be151442881b182ce314a068c07d20be07cc0d6810f0cbe19ac08f8361040a4044178809301de06c464e8c9f187601ac1738545200613742598ca701a212ec1fe8711094e0a2e3c487b6836307cc2a2807d0cbe19ac08f8361040a0bc480881ad021e03bc360905f03be024c35b8cd12006137425990a102ce314c4ba828b20b106b619f811f80fa1adc17883db22960f2205ec81d0e4d01f608f8ced00fa047c674407d80fa408408f81ad03f619ac32f835f017a1adc04b81b1004e00cc13d82fd19e502f603e866b0cbe408408f835f221e1af405e86c107da06b40fd90790d7e115c269850a835b01f405e811f067e19ac32f902106be443c35e86c107da12346748749035a45c462741ad80fa02f408f833f091a2314037866b0cbe40841af910f0d7a1b041f680970d7e1adc3a49171094a3fec0d780e901ae09ec11d82d50176078c0bf81ad0d96328a252c8c500de4084333865f0066049413d827f031e036417e808909261ca2246c07d118a01bc08f90210d7e129406b80890dfe43cc246818e8dff1afc26944a580fa2314037811f2042025c36086bf0d6e41440d8812503c6063c0838089091b123c2674271811a03dc15680470141047e05e807d0076047c0c18c2b184a024c0fd9051039e06cc83c90210076308460a90d51822304c172806903ea011413880a10dfe207c38490c484e300ec15282a921fe307a08fc0bd00fa065c01d811f22e2313c1389115184a33dc6528cdf00d207a40be80930202317c08b8189094a33e2138c6bd0d8202f41f8807d204200ec1388c2b19c632a463d83d1031234242be850f0ada2e1a138c0bd023e45c462786bd0d820fc403e827102fa06240d6806903ea123407486cb18aa32ac08b850f0e151b2e35e857d03ea1c1c08083d100d2024c04b86b70d961d340d747078d6e3394287856d170e0ea45af46cb80d201cc019811504f60ce43658154891b01f405e9171189e06b40fa8069012e1adc0d88115091a1c1c385c1570d971c843fe870d0d951c1e2878caa891b01f482881b3017a45c462781ad03ea01a4049848d02020f44825448d80fa1adc04b81b1022a00cc04980bd22e2313c8108ce700e60bf4458827b19c20ce48058103219106b604980bd22e2313c03e9021035a01b463c88b118fd09c60499021007630848618c15183201a40fa83d104e2304c08b80d10e0e1c2c40e880f0e761c7c10a815502ae0ce42ab848c8e9b06cc82542718076307c6108c090d821afc35b90f318220b64154910b14fe29d4309861504e1047e01d811f21c23092252c50f23cd0a460808093218a15d482e8706823f00ec334811f21be30aa08fc07d204202f48c882910126047c0c481ad03ea129406b80f10e9a0342252c07d017a4084335865f06ca1af436083f1091a443c08f817d0312231403784a30112118481082912322024c0d681f50d961c1c385881d101e1ef438f87a70366129408b8c5d18ca15ac275810118a91e9e0fa90210522025c35b81af21a6045419e81570a1e332a3a6d0210522025c35b9051036206cc08a84a48d97024c4b844a583ea1c1c385881d101e1cec38f8155067a32fc64e90c7187906b68108c6b18e607ac08083d101a21c1c40e873b042a15b463e411f812646448108291012e00ec35b8c1d1842))))) (q (q (q (ReplayFast.packedGroup 6 0x4256409876d2219424e199908f8ee6206c34f508b8c6e1b22844c09501320b6416986372095421e2948500a10b1fa43b8507f863a0cca83ec095012e078283cc095012e05240f0505f873e025404b905ea0eb3f8c3db50719c0206dc6c5506d8cea0ec47c6480b90161eda835c8130eda1eda834c5870b4d419606f80dd01360f3403e505f844e077a82ec7f10efd416e3ee87e90b4941663f88618a0ab0b64828c0df01a60c5a825c01d005e099281ccc970c3123d6310862b11e924a6314862112510d0e34183428ddb1dcc81c434386861a7c376881aa0870c7c7df5041807a01ec8b487f6a073206c34e4dbd837636f281bc2f5048609f2817c2ef2021408e02e80baa037189c14490010ef20de280bc249049619ca809c09105c21c3a808c23b04f9403e08883e7061d402e08e8d00a0070bac0fc90489dab15ac2b78ed49fef080c1c481a89fe71a143664fdf83fe03ba7eec4771e913f5626e845c9fa30bb418943c39d823ca479e81ff05e20f841e14fcd9bc601147104cd98c5233627dec5f90b5a3ede7ca869c9f63161c2d54faf897612dc6cb4fa7860a3e8a7cdcc8b0c313e0e32686eb1031319e63384489afb1f3437d4d7188da319c2264d0f807a12ec0514d0b8a8a129a0cfc1ef023a067a684c04d0279341e04c82f701dd341617d827a9a0704c47fc4d0180d2479a67fc2a9046e455a67cc5b304c933de031803899eb165c679c6950ce5115e170830908ae455a676c5bd0c6a18dc05f428f85c208d4153828e99d703b406d827d00420222674c2010256058a665c4d91995339e0f4908f02b51e1e1c4878699cb186418cc3a3050a0e32188c31901b20c42671cfe30f1d33861dd83250719337e05a81e299bb27a466dc5f913c533662c285a699af1b443644cd5824a06a2669c4310a1133463149000999f19b42db4ccd85ee0f2a665c40b08b133262d287e10fe9331e33c87dc998b0c743b98330998708242be4c8d8c46323265fc3a906f932f631587d6997710d42844cb98fba1fc430e4cb78cfa1a7a659c2f7079132be3cc87be995b204c34f4ca7994e0cca655c14d0a0d32a62ca8593007132162a88c84994f195434f4ca58cc216f2651c0930122186e310861a994344e41ea4c9f8292140a64ec3050565326e1cc86c8992f1fc43ee4c95a2621a6a648c31f06fd323e11e829c991b024c0488c82991720543fa4c89a2621a7a642c08f011a083c0e54c838b0e1872640c06b0f56428c8189049001e09b263fc095021203ba63ec01f04bd31ee20184811f8d19762e587ef0cb931e6108873d014131de02e80b898eb017c1324c7383e607e40fb8e3698df42dc3d24c6b98d635720aec0690a2e42747e2815c98db011403480f50772032c37ed0810df90ee60df80a083631c3c0d883b8897b03dc25e8049014931ae1728d7098d3112c633ccb300f5319602880b898c7080409581a898c318e426a4c5f81b6036431f4c5d81421cf41094c59821e315e02b8fae98ab07d419e81548bbb03e402484c30149124e02a8493011117662ec85dd0ce5103e207840d0ce5314e81f826c98a3410c0aa4c4b86720f2a624c233224240fc1354c4780e208140774c4587ca1b22621c03d08ee130c03d8c3fa2d2028a61ed08120b530c61e483cb073630c261dc2f3062530e6249818e8f6301c43d84c37879630c61928fca985f0bc418b4c2d8aea13aa615c3f90891048e09181628e7b42dc39e4c29817a0682613c31f06f1309626180a2984706ec09e4c2186621db43c683d285a3036406b83c8859f0b4416786c8983f1aac2e0860e983b100c7e34c1b806e110a60cc799096a107a60bc13d182b055c84087129827145c0ae4c11a032416a607c2ff0c8122de45b8212981b100c1f54c0b8052097a604c5c107d52de61b8819e96a7433c03d4b07836604f257ec48d007e142a53cc3f908950b5e26e80ee85a70b5c36382d294eb18a43e4497185fe0f22462c7bd09d5230e10888b7905e1cfa456c0a106c61c02452d0cf22a921462d9826090631c04417c717027920b635d882b8f260f52204c409080e19ca414c1f32031209e17f83ca86c7433c03c435b86b619941b147558eaa46341dc4825811e41923a2c08d0e8913ce035900e89e313c427945cd80ea173236cc06d0db1208e0f4907c904302448b2481f81fe476240ec08d22d5205e2f78fd0901f1adc7ea480782223eda402cb9916f1032e0f480ca8ffb07a48e447f7811a41a23f3c47d1af901e6033807880ff019c03f407b80ce01ea2d4c6770b5116ae33b85aa833f023c0cf426b80d609aa052c08d01490a3e048828e8343023c0d041a5811e0692225c06d0895028604680a0889301b4224444f80da113a226c06d089909be035826e84e701ac139426d80d609b20aec06902b9055e034815682b301a40ac415b80d2056a0aac06902a9129e04984a68147023405140a7811a029a19ac67906690cce33c8332866f19e419b43318cf20cc2254c09309511a7633a869c8d4319d435045ad8cee16b22d2c6770b49169e33b85a68f9f205c3e747e1902e1f9a3e4c825100d1d6e412875a8e6720943994019901e00623d7c80f0f911c5e40787168f2b20743d747938f2a1e4a3c0c7950f011dce3ca87728ec31e543b047398f2a1ce23e9c7e10fa51eee3f087ba8e6f1f8439b47f1900a) (ReplayFast.packedGroup 6 0x305469d88410ac601bc03a80711a5607a408b8157211a1cfc07180270206084c0d981b5035634d2420c06f00ea01c469583e51ac623ec60a8d3b03d2045c0ab908d0e7e040c2738213036606fc68a810300de01d40388d2b03d2045c0ab85d500e6353406a8065003602dc6bc8d510576139c6ab884105c625826bcc10300de01d40388d2b03d2045c0398d4d01220b9c6804c23837e03d40514c1580ea01bc60a81871af53056037807500e2146409b80e3004e305468a8c231a6a06ac0e8818c984701bc03a80711a5604dc60a8d150a32045c07381ef02ae1c748398c23109623e42848199220606946bc4c2380de01d40388d2b022e07bc0ab871d207641cc60a8d1501ce06cc09e81a1009a35cc88185451af13056037807500e234ac08b8e1f1a6a07bc60a8c229c3f0114037807500e234ac08b80731a9a0394071802703563fe40d9813d0e261c5c840870118aa055c6b680c503d20e240508d3b1aa20a94154900f1aad23ee037807500e234ac47d850f1af5308e0228c22870704f438b872a83a7038c01381d3070606a247dc52d11f5384633185029a3f011407a8e869a3716dc485c66d0a0d23ee03780751ac601c4695850f1af6061c69d856f0abe242a1f2cd1b11f601d403783e52342358a1f2c8fb07ca347a68dc4771a350f960c083e49bf30ab40524d1b80ea23ec2368f4507ca06047124d198b2216da3c4c5610f121c9247dc3e509fe37e447d807100de14b40c3846d1a32473c68d4e0da31a311689a83e987d231126fcc8fb07ca387c03a806f1a4211fc7178e110d5601c46fc81f701fe11840328e2b2092433c30885b32242383270ac23304d5384603980751c220b8c1758e151c460f6c89a4e2b81ce01d404680931b32440c7154e1f89fe0f92691c3ab1fe534761cd81aa98eb1dcc19b48fb87ca01d403784ff1a3a11b470f483f8d021a7a1f2c07300e201bc01483e52366348c79a88fb238a47646ac8d2d1a9e041417184630a2e35d441f8c7521e6351c818823304d60ce419e8d6f23ae46a42bc51d782f6475a8ecc46911f701d403780711af634ac2b5850f238e23ea79ad1b308da11f403a8f751e3601c40148f351cf211dc1718f6f18ea466c8e3817b1d9e15bc4208822a38f05ec2bd51b78d3a3fbc19951a981ca038c36983ca87cb0f94691c0751a4611b423e8e2c9a4701d40378d231a410f968d491b307ca44d28d4d1a9236701d48d9846d236d47162368469238946a68d483e9226946a68d486c902f615f489a91c708da11a48ebc07100de34f469691cf8ade472628b88faa38f118403a91c71eea0db48c651c780ea01c40378d3b1af615d4695850f11f5471603a806f102e36028dec23709e5421684285aca3770b9c85551b988fa3cd28dbc47d1ea146d603a807108fa39e28d9c07500de358c2348d66a08b411438a51ad81ca035418951a981ce01cc037802b23be469e0688728a34714b48cf508fa11e44328d0c4631ac1467e2738878a33b1954199516190261db483f4f1b80ea01cc8b08f1aa33711f477e4f7588fa11fc7ba4d2388d2348a8cbc7a921461754824800d02ad46562c386230b4d464e2c885b8a323184430785910b79463607280d50c2218dc189518b8b0a1692893c2eb205131d62d98c748bd71db419b45e78bd619842f342c78b66449a131c5b3058e098a743c1bf22f136c66d88e87037636ea6d8c1bf036a36c28c4c83b2031339e19e82eb19cd461e31c80b509ad448e1199122a01707bc80551859026460e3b68330a12b4254350517b84aa18c42d651799062028a8b7c83f1a0145ae8b28d62a2d301d40378d6308d635a2634c017000e31a28b3c04300f6107c3cc86f29a3f01d468f846d08ee389268fc07500de34842318d1ea2cb11b423b8f44a16b1a4c1b490b498430c74610516180ea01cc037846908fa35328aed0850661454e1fc841ca29b1bcc3cc841ca297181c132514381ce039403a80730d2218fc2f54c9b8d6e326a89fc3cf226944f61e991378f2620e266fc3a119bd44d607280d5062d44b603a8073225316442f45127803600a41324cb18dee1ea4658512385c613ca36cc6d904d9447e33686710499446e098812703b94466151829d064a44561cc838ea2270fe42328448a223269c28e89b296a713ac5a987c0a217008c0158031006e3dfc28247b3896e129c20e879b0f65442626e8458a20f175c808510585f6478a20ac0db0829440e26590fd880a12b287dc24704f543d61cd86c8834b15140d250f380d207dc38750e7882619ca871c2e704e543860978162a1bf041c04450dd8fba1fc430b47d18fe21f4286dc7ed0ed533861cb8ce0a1af01c4037822d03194356039827d005e03ba869c8130fca1692398c7310395431e31790c69f931b4c7e450cd8a1213d422150cb8a5e3fb2864c5870b49431e20d85fd0b4943162fc90c50fd2169c32986590d3a3fbc19a50c58ee2206419a86550d39430e0ff8d06a17f1b7417f863ca133164484c50bd8d86135a664c6290b0e332430b50bb8b16185a21cc3a10c7202d416c4429885210e401c50b987560f52405c679101520063f08800a16b1b4435750a9826e0cd2853c6d1214b14cc358509f812a025c11181daa13710d424d4c5398a601ea78fcf1f1bc60aa479650998c0616da6d2c4bb096e369284bc02f04f5)) (q (ReplayFast.packedGroup 6 0x90c17a82a29c73188c2c38cb89c5f19f46444e2ba2621a82712c51d19112d4e07f8b5298bb03d462e401b8be6006a1eec10107b932c607f8cb08f670fec3d94e238c52431270fc06b2005383607d82129ae303fc6b8415d83ee0572372c0ff0dc937e60238df8834b07cc0d24c2581f230921dcc0450771310e07c8c4290430ba44104dbd80da427240ec03d103936ee33a8f8c984701146114db58c463ec26bfc36d214d35e6102910499b3188485d4c998be23362065c06901951fde07987f699271b3c7dc4c87811e024c6498091190e473464c4d5f8d6e06bc01a904701d6477c101807c9ab3014486f4d518d6e41926a7c4050a0d350e32b85469a5b036406d829d006e12b2693c1370a0d345e09b83369a27089c2bf4cff847609ea657c32506b931e63618c698a02198c3584c658ffe193262ac2ef0501312e11d827e988b19c41b04c1f80aa4392605c12303291b6663486d8960f08dc8714afd8c4218ac3148bd883a7074c6de8e88944b04442bd483d8bf620f2491c6950b22178a456c5f51449205e456881691f7043c18b48c39f960ae440747e7915a1f9c6c048ad88da3dd2420ca23107b17fc52b463d807a18f2400c6290b5a2004326482f82663fe23d1c10718c91e1e2cc80388ed30fec25b84a68ea7174488446f984861e8a31ec0f3115918ee497894104aa24c22bbc63b01da18f2246c2ef04f90f9e02e80b687cb107465784ea803719fc2c290d30d39004e8d1801b002611b4038806f08d234b21eec1bf0ed10d8e0e880b88037006c296836287871ba435043638026139c8e4402b8056039c8ef42cda2ae1d5c809426381ea31e200dc01308da006a0e9c1bf036a36d200dc01308d2006a032c78f102a447200dc3e5026e01c4037818d0036004c1f2806f08c635d416681d304c607dc08b806f00ca0554371871d011a024c001903b1a2e35fc26588c284c701bc072810504c5074e037801b07ca045c0e980731a9e038c19c833d1ade209c0378d82859b01cc0378d4f01ca0b8c131cfad1ab1074e039806f1a9e01941f383dd1ab235bc1718105067a07d437183671079006e00983e500e201bc00d802903a6349c08b846322d235840fb851706c6354c16680450096344c1318d42859b01bc0e983e500e2349c08b91b3002607dc28b83631aa60b3438e903b181601bc0388d27022e01cc6a580e301aa04f40d9852d045e0f841ad8d5f067a22ba1b1c06f00e2349c0398d4b05c604148b742cd83a601bc00983e500e2349c163c1170179074e2368012833f01c40c840bd83ee145c0ab401380ea21041639165108201d4163801308fe3d4a009c075058e210400d802901fe004c378912119f23bca009c2c710820f9403880751cca045c2308013059a03fc8cf81f706c60e8c2bb820900de1c9c06a801b210202f40aa8339091a3ca41e183e106e21be436481d307360e6474f80b7033e06ec6ee448d80ea01cc787806505c646221b1c07100ea39940398f0f00ca0d6c79e82eb067a20f437142cd87ca01c4163806f026e0642163c013108201d4166882f237220bc230836307ca210401f8075236a045c3a987871e360b8c24686f10de6418c81d82c7233608cc13685c1118610ec30648c381aa006c58380b88f0f01d47ba475380ea3dd407e803f08c201d478d848d0de21bcc84090b70e860b1c8cd875308fa37b23a9c2330056006c3a982ad096a09642ce84428ea701d401480a3014a06ec6fc82a505521d4c74787871dbd20be0c380128ed30ab4050475380ea01c47258efb022e31521b1c013108201d40c383628e9f0c141eb46f981ca0354015801b062a18e431b844286c711f423b8f6e859b0f9c89a411b83b21b22009c84107ca01d40098ec102363af41b191ad059a31121b1c07500e238fc08b803f1b7603cc1b186f90e02028415288fb1d5e142c89046f986c601d40388e3f022e00fc417436380ea36ec07980711c7e01cc75a803f036636c41b18ec7099b07d48934363804e038c0d4837101ca035403a83db1fee3adc880807300ea3ad411b82e701e6455c1b1875282370f9403a8071002638fc08b80731d6a21040718027091a0b8c378874f21023154763811b036613346dd8db11fee06a475b837119fd13361f28841002601d4760811b036601c471f8117026e01cc75a848d0de2420462a8ec70df21da483182e301fa118406a801b016e0a9418483cf099a11fc76844cd80e601d475a806f00e2133475782bf1d6e063460f90aa899b03940718c4b1891046e03a80711c7e045c0398afd1d69004e1f28841007e01d40398071099a230c6a880cf03d207ac7328e511cba11f423f84e7091a39e473d86f10de61aac831903b027a004c08d826b068614b44914d5190820f9407d803f00ea01cc03884e704261cfc86787171aa212346a68e509aa301d40388e5d1a9b045c09e48c3981611841f28841099a11fc23e8d4d022e44fc4614d4d80ea01bc39380711cf2353473d48c381f600fc0f488c29a9b1aac70644cd87ca06cc42084771a9a1332622c07500de1c9c6224d4d81c6009c0d544cd836a06cc07d807500de1c9c06a807300e2019400d8db11d2a3a7c71c8ea5017207a426584cd1d4e31140498e9b091a0b8c83b4c158a5a1602605c3e5026e01c4037818a91f7006c605484180ea01bc1f28d6311f6) (q (ReplayFast.packedGroup 6 0x104e3368412853310ec31a802b23ae33840d38ed101da0a648ef841119550c5618a8b3d953e157c54c4315873619e42508627062a1f7480087f11f0e3f9c59e8b8d1eeb186c34f8617050a0e8c32b8391032e151a59ec4a10cf2189c18a87dd0fe240047c3839b167a3dd492a869e967b19e435d87730d6e1b5459e86c9063a18d46a7c333096204dc2088d4e9eeb12849158c0387461a7a59ec6790fba1fc435b84a10daa1b2431a84b1082210147ba8c03235a2cf218ac62707361adc250831524ae0c1492d9255249e0f4a92dc3051fa6496c915c693064a0e6c915525b89420e8c1df83d321da1e343c58fdd0fe63e1c66c8be924b31a1c3665257971a157c5c3525587562ccc929c55f16594946299922ea49f1e343c587f322d33e1c34fc6170ca61b3218ac02b09421b543648635244e12bc25892150cfa03b406d84db006e008c2088405060a02ec18a913f0a0e1a7c6ec8519026e0aac8b4524d8a763eea8d9c6832365492e3e492498f1a0f5a915c38d0df248aa923c66d0ce2104440784b10c6a16f2922c4e71749490e12a92418bf248fe33e8fbca47b15442a7899ea4773ee42ac84e5179948e620284b0a3cb18ac3168a94a3073ee42ac91e49f733ee45fb517b8c5a18a45554c2184aa308283bc4e71519104e21d85070c6a00ac33785950826486c8ef812501d632ac0d54fbda23a3e5c40986592305388e5548c0104aa17e43168e23026e3ef420b90769f7b09542fc862d1f7a45ec32a915ca0ef142428c8beb20ee1a0432c8f96a46f016405b5235863a10ec31a912f0b6e093c2f79184902f205c35052338a9e15245e646e987461ba254ecaa50aae2a72918c5510a9226ba917c1490a112eb628e85211759449e2ac9126a45b153c2a48bc8a4570dac657522984aa272a913d2270a9615245eb522797f2153c5e752258292141a911c4cb0a11488634a85990ce5487e12a89d097db157c2ac8bec936f487c5fc854d136d487e2a485511361487637c838ca33b19b4331919c9957026c6558039080a135c0ea8506a4373f2c1c782f70539257690d895d0a9a2b8a90dc5490aa2256a90ccb390a922cd290bc6751911485690a8b7f0a962e3290ac5490a9e2df2909cbd10a962fca908c255139145862a4893c930726042a489828d3f1ae428085070a3204dc34f91611025467613b85ec992b19d464a4f758cea1f5c7f185010a0e146409b919d2365349e1078f748b573f8c3f083351a4e16aa907c4171f6d48367ca869aa41704dc83f52098a3e2f9a541c6231505349e20b8d26934348244d0854f136d48262a9855117ad300e85d8c02a40b14c428151238202448a4cdd2050a9e15444cd52078aa624fa902cbd10aa626ca901c625178542e610790b8a403480456c855312b948062a7855112b1331633c8cc4a05b42ec8168ff2a3ff1adc19286930ce53b46768829ca3fb0d9c65751fb8cf21f22374c6e90d393ede3118fb72191479e18091e6a3f318c43e449c384aa270a8fbcfc1219147d611181e29da3165476851f18ee647c2656c31d101232b28f9c55f17cd47c632a8330a3df03b401b829ca3db06ec2634a838c4e2a0a61bc1ab186e0e4286dd0db06610da61928ce107761a4c1b486f906b917de22385f70a3e47b434f47df8fbe20428f6c8190fde172287bc5850cfe43da8f5c31d0d1a1f528b0c76d0fe6458419951e9864a466e34a83609f03466c7c050f58d6e43d28f3c20907ad478e18c86cca3b709548ecc31d0661439e20890e698eb31d435d4a938c462a4a662ccc50d75475e1cb832507760e3a8e7d1cf0c6218bc54a51cf955618cc5ec4a938c4e189454951cd80b602e28e4c20f1059471618082d4a0cb0eac83251b98c4a188c5e851b5849e0cc28d9c679191146b635b832519e946168c2911c905720ac41c4c37835630da8d4c31d09de3e728d1c5870c46467e7e085a6a3370c748c250dd8b0e188c86e518d8d2217b28c4c0db23bd45be8868333063a2be28b4c8170d3d458632c861ca27f026c7bf85010a0610140a280389fdf3fbc350513981d60f2a898c03523bd449e2ae8bde995710f46554aed8cea19dc57651218a42147c5f55105a32216fa712c6811c49440e17682a2a20300cc01a82a301da477a85ac0e901d642d2872c203079132460cb8c90a1c704dc199434187460d0286fc6cf0d91434e3148bf09907188c64150c58d120eac3665043843203ba7f2c6792085350e1d4911d1fca309a65cd10d1fde44723e8ccb90c9e194430e87d10a8d32e68008cb91fce350a125c24b047a16e285ac2a3006e477a855c4332131429e1af909d840204ac0d55077a30a1a82832c76f20fd404e2fc864ca01f204c34e50038ab22ba27fbc7c90fae204c7f1919d0d393f7630085911f593ee62af8bea9a33180468c4d398d5634e27d8c601216a09ec2f34fad8d22178a40bc5eb10251f9e40b87e69f1b157c5f44f7587ae44e434e4f359fba359a78dc62317293bee01182649817302c0c94edf8bf23e5a768c23d0b793b1e2f685e50c0a3f1a75ecf871fe53ade21985bc9d6b018c26b4eafa2c23e02753c77320fd3a963f888370d9932866508f809d3710fc74ac25d0b793a3e0fd80ee9d131f24743c8132239325e30d8621192d39ee17683169ca3204c34d47358e6a0cda645cc8b0c3538e633b8e389c97) (ReplayFast.packedGroup 6 0xb84166476b8d0632b236fc69b0d3f3e54834436986d220040158a4c86d320041b48fb88b5725843ed856088030c9490e8cae86d3161c311867710021a7c1b484010dbe157c54c8b2d15be2f0412a8689063a152c3eb85ab1f391b7e2c3867715c62a7c5ee8b3304aa1a1c18e83310ee21dac3f487d51b6a13b420b92a10a5e1402200c8011472200434f8369096a157c2c386230cee06cc5718a9f17ba2ccc12a8687063a1f3c36f92990f6a1fd430b83310ed6129c20087d48f9f19dc94c87d68d3f20041cd869f0f9e0c9491583a3170e32d440087cf24ae20047684b878c4619dc8008f87254a157c6018bc08f9f20043e78b3c94cb33945fa47cf900219dc31185870d3e1f3c92e8255060a308465a86230cee331486e84a316451f3e90a8b868d3f20043e7922b07464a5c509925b14ca272c12a8623060a46a4366853f0caa436c34f4a6594ca4964182913ca52f495c92d855f1532188c33b8fa6a4b3496456f525b95c62a7c9528255060a46a23e7c5870cee495c92d8a65153e2a6453784ef218a1f3c41a525b860a308492d82552352431492951a98b0e188c41987e50eb61fcc6da82b7252e185a610cae316664a8c6104b87971a2e1c5658b090d0e46a2952d25917b94a8e1d58b32a5432f1c20d8bb0a53f28b42a58a42a53b02c40f1419d8136067294cc31d0cee1f3c2d5c4ed0b55200694c88008f9f0c7434787cea537065c0ee52999afe198c948513f8ab22e3a400c559100244fa29ec54f0a794a4e3e4928d8f1a1d3a400d295251a4a4c2ac83050aba276412a92512512105c5d385fb10014a5e04e84170942134294ac02b224d4a4e2ac811ea5230524947c5330a054a362ac8fb09d4b3a94945c5870c3145ee310917aa2bb09548ae9068a0b31f742c3905899c7338c19952898862424a8e7c4db21ce477a16bc07505ad2a4e54991cea50f103c1f551a38cee468a931c68124c54a1637587909c5f19d47175283860a2842940c4a1082e133a93fd03b0f4949f602e81e0885310a42db527b86d61aca93cc6f924ef0d241c6527582f61ac2666cfcb199a0e3a939c3050c9949c64e5926f860a284a936c31d1f7d45a611e9168a4d716442dd526983ba078408480ba99e716446794c898d761dcc19886551911499e93386250c4e2a42933cbd50c662aa27cdcf9b0d3910fe31a80b1087e135a932c0950136134a931c58b0bed009604b8025246949862b78ed6a4bf47d41c640ab8daa0c52015c02b015610d421d9247a4ba2b3e27284e7159d2b4628e8ad0a2ef051428350038d063252055d2510155335e28086c3199d27662ae855915b902ae0a480ab2126142428c802b24ba491c80190bb0cea1f2440986a10bfe27621efc6751c5502ae18a86d5062a18d41cd81490446142428381e303ba19b433880ab225e16dc2498cd719d2062c8bb83df0719335e1b38cd6a4bb2b8c92dc55f15bd491e2a7854915ad48d61c78391013247d28fec09701320e42764c56f1d9147d6195832d007147be11081e3020e06328f2c595049946d61758c489f7f19e47df51ad8a9e15245905183860a0f4a8b4c2ed053943b63408683165933962c58ce51fe5195e310862d154900ae8768657005644fe2ae84e5177d43b62ac8656a1c7180435950bb8c424792855c62d14e5424e0a485310a1140b60a491f4805700ac7ed4f758a32142232dc4ed0cb63dd27d8c55d1709195e32b8a429f33198c27c86ac9da32a7c1828bdd0d0e48ac1d1913d0d99325e1dd91fc8caf3ee40158fdb0c4219e41cd8cb50fba40043f88f871fce48d42518f990d3e185c14283a30cae0e440cb8f8e9807128c2a58c970fba400414287f11f0e300c1c64d4f89da140266bd1d719c20eec0e88ed105da06b265ac54b145932ae7c1911c97a709dc595c5e90bca104e26e8fc6866b18d485543158c6a43d214cd0c5075644f2015c02b05320cd42588037004614cc89f429985320c541cd91830ab22a9c20984e5151d104e31084a10c6a10ec20985b70bde447440987f321762a8c273909915110a6618a8fd3230619e4250862705320cd425784db1fba156429e854f0fba1fc485d8cb48a7b15745df433587361adc31a843b08261b242db86a50a02142426b81d5248d0a668c183150532189c33c84a116561f7435d87f10dd61dcc2ac8c970a7a185c25885830cb210442028507026e0cd412782a70b7617bc3264b2b8056153c2a4853d0962489c590803700461044202867d063a44fc2838519026e424a29ec39b0a7a32ac2ae8be48a7b157459542998c4e19e4250829924560e8c1df90ed0a7a1f7480087f122d114f62a48fd31fba189c250902d19690a6614c83250c4e0e6c35b84a10daa1b2431a84af096203b401b8411053a46b41c683a3205a156465a4315967a460c18a82990c4e14f433c90011fce3e1c35d87730fba1fc41cd84a117a60c7466b8d4e9eeb438c2834cd7863a18d421d8413236a16f25e9cf75166514f68c18315053200ac7e9839b0cf21adc25091ef19ae18d425784b101da136c01b80231f6244fc2979255063a1a2429e8bc709c62ec229ec54b0a7a2f4a92acb330a962c8a8f7d1ef1485493e120825ea3df152c8f792358abe2f028f7d183062a0a641cd9253082648d45f6453d99b2162c3fa853d0f9d0a666708299095e47bc2584caba46a)))) (q (q (ReplayFast.packedGroup 6 0xab407b801700121d1c85b8743014237e412c85530c52162420c905aa6c718d42df52bf9e7a170c7854b4d8cc64afa586cb4d07622c329b0c23b06ae3412703c0f300f5381617c82a29bfb37f46cc4dff9b3a37fc0db8e069bfb38140db8dfca49f493c52b85f114b5487e52b921f13d1493e2fc85f514a51cf602a924e842f03d40df8c230e7a085a84bd09701dd4d7e020807a8ecf1d043b3535d8062110a9adc11d02ad4d661cf81dea6af405c14d53558486174c13e5353822a06aa829c2e520a538de0f58e36a6a3357c37f534f988e064a9a6c03d00f52a2e316862915150dee191837aa69702440478dac88af08d41538456a6933c3c19e8f3ca68f1e84382534580aa099412f93438c6e16da9a0c6cf0b01415e08190569d9315ac76451178b22445a17ac24305ea09ea8a0c10f2281320626c840b07d513ce640844b0022005c2794fa985e646c47d44c2d88d230b299fc2fd05011dae33c876aa48718b492141b183f206c299ecf7f0a01300e0fc8c028437086c1de81aca6771fbc41b533983f20ed480e4c999fe642cc64c533784a61eda99ac367044606b28abc54d0f911d5633a85531d1108e61b982390eaa455a98ac5870fd21fc498a85a6a06b40d41f88301195538ae33a85531c554cce0318dd0a6631b3c29a86aca65f1514749532d8c4218ac5194295852a00aa995c1fb035144ae033912aa5f300fc08c81b501f6068497c807aa65307dc28792d8a64f0ff42244c1383ee304a992c3f908ca107237ecc230dfa032a991c0fd00f54c86340908ea13310d431b9098a63f153c3e4520582924812905d20b0a094c7618f837a91f321e42ae855911f14c6e03980710cde19841b05319863e1f5298bc76d063e196c3ea5315a516093c14282d4a577164403a807325754c4e31b890b0b794c4621a9098a2330be480b9118a61f17845a743dd808a0f72630c0b518c1437631190dca517188c9454d138da6344a74dc6391d35432631190c8a25f18d48974df981ee37e21dcc0f507714bbe31b92ee95db19e4576504f8d6e413a7c2c6931f09339e0358ce68dc701a4371513b8da644ea8cbc069232d4c360f492d898cf11dc021807a8ffb32c423685d50ffa00540028c66a617023c80551f98cee47e2984c6770f914c1e2a587d6a60b14b489d4ce399c64b3a981c2dd05b60c2c15144d5812a026c26a53018a2e3d42618c15f06c100961cd80970132037406f8c3100494bfe08380baa5fb164c21785b6a5f719bc330835ea5f341cc3794263808a07ac13152f78bbe19ca97ac39f044e078a979c6950bd14bc6312854f19694bbe2ca825b0b71092e12582a2a5db07ec7fc52eb86523fe2974c039034e48d2973c1ff19990ac614482b09987330c1ea500d81120632383c71f201a1c1a970c31f25c14b9621d84d6a5c70a9c1e952dd885e13d42834f1d9e3a2d842a58b589e3b15242a78b569dc3025c04c8fca9baf1b140f14dd181364b726e1cdc31e3a375c1558eec9b87370c15382ad1ba1370e6e182a91dc14b861d4837aa08b1c7c03e90450e194b7e1448378a06b0e8c6dd500da06a40341548714984b01246124c7d806631f296ec40500714b6e2588593080a16f296cc11702ad4b5e17b82a2a08b099c822504f806e00cc7fc904f01d64b568ef807ca5a714b42844bed8cda16f25f2cbed17ca15745fc476f8ede0cc2968c2fb04f94b3e1d483d4a59b069c09a817103b94b2e0b08206961f1a549638672825304a458751ab87522bba4ffc03f00f527b64ff91ab13d94b260978672a58f0c9c96352af80e6039495752c7865200e24ffc3ab076227fa435c01310d52d3e17e827c961f2d3c1d88b0ea58b3dfc01c81450a054b0e0f181e104323fe2960c0b509a54afe338835ca34b0ea48d252bd9e7e3cac1e88ec295ff15742ac8a3682530eac1d48afe824f049c0948672a577180434885e8a087088482152b983fe0f2295bc36b06b94ad618f831d15ed4ace835911ca5630ea47f952af80e2038c1e4835a975f157c5d752ad860a330c1eb52ab8a3217e40a4920f0a114aa61129296a54f33a40c65085a10a0cc2863c587218d4a9621885090af21b0c26b81d70af548be20b922e9f7b09547de521d850a4872951c2ad0c794a863318500a53308942bd52978d861602915d22b24b300ac92c857aa52b13d492dc42b0a014966112802aa4af1b3c2bc522b8a5a00aa90ec4a10c3946a606c80d7079544f630885e2a26f08942c050dd8b0e185a0cec4db0339436e17883caa0d31a542f24ff187560f4a7cecf830d413e5689b86cc9dbf34343df4e258d221b3c29a8ff09c471b3c29a858086d32f9c28f8e2480570da40158e231da347cc5f94e25a5122ee2711c3692529126e20b849a9a9f32d42ac8bde970f0c745c391b2996b19d47124c058a32327a5c3c5191a9e140a400c54b17a90da665a8801170e0da4602802b1c45353e09b8fbe970f20044e58d4f0cfa32d412a8623170d36d633684f516551e1e2cb87869a9f20041b48bed17f1331620b8d4e996b20044f04cad8856141a400c5591001308609b8a9898070b9480e48019392277c12a8631248220025c3c5871dbd2ac6182857307ad20062ac88009533105c28446df8c461b7a400c36914951f6e318862315611f3e8a384ea8f6b041422b469f8d3e1a823b8c237059b) (q (ReplayFast.packedGroup 6 0xd400f802d06e247d41c483811b0e15140d2872b0e5e428c14587691b2e230c6c58233003201046888c59278a45ca8cec1f9275e0d2c6ca48b183ee07b46c293c31b11177e01b93a51b411026193919d244100261748d8e800b07d403493ef000a002437890cf20ce42040aa80151b4222c46cc9091278e17049d94009a7de30d46338d97081201ec230846d08fe36646cf85d708b500160fa8009000a01040aa8d8b0e4a40bc8bf85c12122177a9fdcd9503ea36140f5816f1b114e9e8bf8d97274e3664889c50d2225414e1e89052a74f192c6cf8da126a71744640500ba7de4e9c2754ce789ba4f7c179900a8523024c9f784dd279236249ef850f19ce365417f82911b22402e43993ce8523143c035809303da4fbc9ef82e30522402c68081b326a6361a9fcc0fb00f5465e8cb8448a7ef12243a853ef81fe040c9f74c2b88c630aa9fac7250f9a148a9f9d01705454fc608080fd27df36249e48d10a7db175c13e53eb88fe4f729f4c72522fe11329f3c5d31b414f961898d90a7c73f140ad53e18a2e11329efd1991b414f7607f912aa7b717849d253d9840a058a67cc23b19f14f5e08887b09ae33dfc339482385fa3682238c3571b2909b62e98d9f01b6035c06c80d304da34449e793ca84db17846cc85d31b3e03c4020847100f61bc413693ca8bbf4f5c6cc426d8222362407880d7008217040488c3504da36646b8882305d236546d085db0bbe4b2428b8d84a5930d5c0b1812d2591208e0338823203236140f381eb1b0e36541ab8ce884db01042eb8d9f08fe01fc2e086f120c609b46c693d78bc23682136c23505ce09b281fd03f00f5091628b8244a7ab07dc0f68d851b1205b48a08d10a7a7364c7fa8d8aa7a3043c6c8848b276d4f3e037810f01dd4f1e04882e920914f0e0b78d929f5f09ac81f915499ef102467b4c2da78a040c03680931f5e36449aa8c2d03da412238dc71b04293ebe62c8faf020615bc27587c121464f0a9dcc6411b4130b661681e9275a3612616d35500da024c08190190f7a0ff4851844b0b824ee40818d9d185a3ebc2488dad082a36829aac2df05c20b8c6c78d8d26aa36829e0c2e300da041426d8d9b01264f046c481ed2092428c9e193c588d24eea9e1d3270a2e14346c281751b394f06049806d278e4f14851904903ee4f028b9c44b0b86367a8a0d3c71b220414020807b0de2419c6d084db1b364c9c28b850d1b0a3eae0b88d9c8353090c11d82d300da0a947d58d89020645041ce81e3035220861ed8d92848b058c6c241a98486363c0488245046200cc6ca838d27860ba40d491731042361a8a0c2430476450416953cd9f8e036c04453c5a64e4f0428893c4a797192c6c84fab9b263684179810d1f554f260c18d92a78f11b42348d11278b06146ce53c383d607d46c493c182da36129dfc34d1b254ef62428daca37b02448de53bb9b3a4ee60c48d9298a7000c0078c52a76f192c6cf5029a05236129dad3af1b254ece81b8d8ea763364c237c17302ee34442378d9ca75f05bc6c481e719d2361a9d6c1731b254eae301863723214ea6241875281530e8405481e299ab140c64f8cd49697118c2368d74969315d47554b0d961a2c2c1d88b4a961b0eac1d48af895f72c341d583a915f52c2658483b116914e761cc939ca74f130c25b8d9aa15f07a4288815a904342bc410504181e641029d2c4dd07d54e8e81b902f05b54e866809197273f0054224539d8726080c1c6539b957629bc12a8b38a7330ea41d58af6a3570eac8d549c393ae270c50a4dff821e36b602b80888e6f18fc49141c9901a1cdc0e4409f8512026c04a8099012e027c6e78dad0946066446441d383a637fa8e4c095012e4d62667c435199e421a838c529197523be83888ef0a9223b2838c54b0a9e243a7d3c09501321b0c36282da9d0718b47d34e018aa24722671c31f19c537ee8388dfa9b7336e474181bb1c0121d67c390c490e721d42af88729b7b025400e8099005e0b4c6de8264a72f18dc7e4524b841e492a9cac63524c937f604c8097064a0e4a6d8cdb11bf936f604a80990c6e36f29c9c0e101be18fc7ee4dbd87320b623b1cdbd0ec606929c8c31705a54e3e2978cd2a71b18d42db490b8876242c897520d8c4a154c3e445fd8bfa1a045b0d20d219125de4bb8b610aa225d24bbc54d0a9225da9c5c4d709a6105c2508cc89307260c2a8854d17194e26111814919bd48ce35b8b64900348cc4008bf69d2b18dc2208e94a70f0b6c9c2c10b01714e0e2ca825b225d48c691889b50a9a2fda9c0c43b230d485e3109216a6ff15443e450138c52404a9bed1dd0bc9056608b815884df08cc137537b8d061bb48ec5229a45229329bcc65906614dde83387c6a6eb18a491f47978f2e10829b9c2e304d94dc68338796a6df03fc63351f78c4647da9b6c10709394c960269324a6d71a541b2437f863e0a241bf50b38d9a42cc8ca4f419e2a39a419e8f409f37162c2fa8f9aa38b0e947be83d3050a471298ac3012629049e09380389fdf04dc88685191fdd4d9e33985ed048e4d9a9b4c2970725306e0108c1aa6cf0bec1a8827aa6cb18d421d85b6a5ff18dc2dc4fbd88761402695c06700d201b46954029806e00bc01480210736497a45bc67d0c623ef22c4c11703d222da20cc05125fd096696a840500f903de03085008143) (ReplayFast.packedGroup 6 0x4f7c04d91dd1b1a0b5c6d082f301de01c46c283db235e363a1edc1a91a224fbc0338d9307b636549fd833d278e4364583445d904236521c0c2f522c60b6a1bbc2d71b3206a46888c351b4230ec0cd84db1b36407c8bf86fb06e601046c582c907d2364a1b9c46d00fd09b61368d9486b3066c6d042d78b8215dc6d0415d835234440ae85c106b2057443993df0b8636846cc829185e60b5a137c26f008240fa0aecd9305220574072917c82bb06a468880731b1a01c49f78d9505d605721acc0051b190bb6123827c8523368443981a91a224f7c17980ef09b6366c26e8d99203e45fc37d847f27de06a48aa8d1084db0f846c441a9835217041b9829106ee36420d4c26d1b3e0d641768d9904da367c0d48d8d0b864f2c1bbc2ed1b3236841368d9f10e64f246c493df05e6091418b8d9b079e4fbc23583fd089607b42b787a90e8208520d4c2ed1b3236841368d9f27be0bf45a783730352192c9f2437384da367c1acc10f27950bb66d08ce71b220a469db826da75a36146d0826d1b32122c2e88753199600dc6cd930f1b1a0a449dd426d84da36449aa93ad1b0a4f246c493ef277600660f484690a22006400893a0803311a400c428f8916175c675845c84db21cc6d093c91b124f7c67382451b3230b46cd424589b60bcc9e7401983d214448cb400988c629e2003cd991b1a001c6c5828f1b41001e171806d27de036c00493df1b42136c6cd809307fa09b400c84f30e1e406482485c320621bc48518d9f0892091428683391b3a001c2498d10803307b40fb8d891b0a4f2400c8d11264e45fc37d9154851f0b8c18084db1b3609b404993ef278234440209141225607b46c442318602368426d8d9b04da0ff4049823100da4fbc00493df186609a411d82431b16363c17082a727aa1c3c82482cd0c961d5c851828f0892112c30a82450a2a144c28b865d1b0a0dcc23842838bbe4fb2002cc551b260ce41a68349069e0d1c6c280051b2906969f888a482bb36140fa902882630bf42e990d4819b303c6ca402d88064ea200cc50d1f5500266d080191b0a07dc0168d990a2e002408a93ef1a0200d40498d9b09b6477a016c0191b0a07dc00c8d85026203346c68d93067a36540ae85c1067200249ef81a5005a36441ed83ca805b00b4688815d0b82002401a93f11b4213747e3846118a61eb20d2c2f105ee36446c793f1237900b6098833900323614019802d05063652016c2ed02ba009c01693df08aa4f440d242ed806a007c9e6428b81b63f1a141c33d1b1a208c13d41a581de0bfc6d0415d806a0fac00c8d850012045426c8d9b03ee024c9f78d0127de00646c2806903ee002426c8d9b0126406437880350a1e116c6ce84810912365c6338d10826304c400c8d8503ee4fbc08a800909b2366c04986e2826300d47e384610262175437b82831a2205746c681a51b224fc48aa40cd819a36820d2c03305de06920aec2831a2204c42ea86f70e4640c4230800904d605746c8428382621c943e28461279212142448d891b2e36742ba900b274e36446738da0800f001c03d426ba646001e003826a826300646c2828303de361c0988133006a30d41f585d91b410a0e00c8d85022a05520aec0191b0a01a4004803505060bbc17882ed1b1a36546c781f5012205749f79048850700646c28009022a00d4013802d27be30d407793cf01e204446888d8903d2055437185d5011e000c37b8d8700f604c4099846108fe17346cf41a59b42178413e415da1b230245834019806a36840d28359003236841798d9105fa3634035812b1b0e4fc40ae808f0012364c0b98d1108de02020d2c0191b420bf46c682f91b1e0bcc6c893f105fe36540958d870b820e020aec12b03e6361a097cd9b0b82320200ccda10c7e00646c6806b0256361c0478009022a30cc9f7812f1b1e0f346cc8da109b6366c0f9854504da0ff44b0904923821cb4851828b034a068414193270952129c1bb85c50b8e05722edcd99079b13746d0415d8a26184c8a2412f82ba36540978d9306964eba097c0191b1a01ac0958d87011e00244b0872d025e3682141d3b1089504be08a803309b6366c09781a482bb04ac6c3812d022a00cc1d18da105061cb41e684db1b3606941ba815c879b4fbc0958d87074600646c6812d00664ee42e0815d070307c400491bc86b34e946cc4283a7de04ac6c381f100323634035808f001225820aecd8f0546445414e4019a77e0062097c3710545033601a93da803300cc13d40099b42006416f81150066033426e84db1b32366c0ae8283067209b40048d850a2e304c7e29326801300cc00c82df02ba0a0c61a812b025e0d641ab8d9522320022136c46d278a34420aec0cd09ba366426d8d9b07fa006408a8035003e009c0168c350b82174c6cf846b08961e94839815d06e247d40d283810266361a0aec0cd0b82136c6cd84dd1b32006416f811500664f7c1518d8f05d236541e68d79067205746c240cd80320b7c013802d00664f7c07780cd0546363c1748d9504fa09b49e940cd805a0b7c0138019006a007c0198c3523ea033413e83818bb64bda066c03506e2006416f8115025e04cc6c291df1b0e366c32185c10bc21d8c6cc401985be368431f8d8d05ce363c16f80330546368426d8d9b09ba36641fe802705ce363c1718d9105d6365406680c9022a))) (q (ReplayFast.packedGroup 6 0x136c87e506f8e5a17b282ec52d1f7941167de866d225d40fe2988cd2833306641bd4a758cee29d281ec67723ed11c63638470a0531a0c8db4ff78cea3fda812c4030a01402e086828c9fd300749ae4fdf8c06464a7d7c3a91f393eae1b7818e9f471b142bc4f9d80ca0f527c1c62113cd258e0b7857c88534bbc21442fb86860bec5a546e192c61b823b3c1eb0613040418487670429258e1d483b112c5329e1ea878d0f1e1db440a8ca6826b04d43c3437b874a0dea571c66f15c53c6e78d8b969edf0bac1748efe9d8f06d49674ebd8cca19ac33893f2825b04b49ec4ea5a65615ea744ca430aba28da73ac143029600e2703c62d24e504ae194812a9b43079c97c4019820600626cfc1e902b5367631086188563189c1584d9b81fa45526ccc529254930b62988c2c8a770dac29d424581360912383d06f0e0d365e04a91e0843700f4703403186ce086a012c0310049176e0eb85da8bbf073c2ef4d95811a4d2a6c9c2012049364632f86670aee17a426e8fd321d201f26c7c39b25d136361ce93029b17188c7524c898cf232222fbc6810bed36263488ec69b0f14b489d4d858c4e45726bdc6b72089009600e80249af30c9c9104ba7974e15745d847898f124b626b9c75109a534760848c769a2319d433c8ae886c704241b14ceb80be3fa2673c1ef26b5311616b858087c7017420284cb08850f661ec83e30d910be617c8c8e9697198c622432f865e11a45a5432f865e11cc23e8d72865f0cbc7b74ccb8a56495a65ec14d028a1e1a65dc6350866133a65bc2fb050132862988cba98cf319c01543c78a660f1a633c63921e9314e3488fdd2252464c17e8cfe987715443eb4c35893e303424e4c33a2fe0022616c14b086e141260bc2770499304e1128c0f8a564d02091d0e10246140a604c4270a0130160a4819497c314b464f4b6b9f061a725b4c13725352d7e2c8912e96b319d474447478c72326a3a1c62d0fad1b6e1d2837b036a3282138c6052499095e3108f9c814308cc03582ad008e02343a380a1216e1d0c36d82711bf2095c19085530c5604e47df4b558c4618c45424b079fe64cec2e54b0585f60e32571c35f06c20bec1764a798b6218324b0cebd0fc5230e20c818a91631a0c43cc675226520ee024841d268e028a3f4c6790fba1aec3f48773107520fe31882550fca1db441dd3790b4d208e13685e49043147441f41db83c6076c1cd882e8f5b07a410947ab863e42123b1c5d3267d1d5e2f9867f21811cbe6d28e748e5b103c7e347238ada1c3e286844926ee148a36cd057207a342233dc1df00b2077232ec05f00b60782321c0d301ba08ba30ac61920ba0de2309c77b181e0e322fec1250355177e09281fb0355176e08485d980b202e22e6d1a51609171e2fc8dba8b8b19e47d1412ba3ae33841dd812b206e0d9229dc53b0d261aca28ac3a103b9144e02f8055032113ce2a98cbc895318e416982dd0732472c269447189ae134c20291de88df1be49b5445d9a3a0e321edc6c30d8e0fb21c1cbe10aba2fd21bbc32525d50d0e331867106bd0cbe5a584771af5001e0398006834319642c1843b225e0cbc28341538c6e16f20a8c6631ff9012e025802b1472157c331804b180a32dc4088f8710261fcc5fb86630cca0e6c77088790cf6198436683a3071a0a1414b928b17e63a54974842f2449012e1bb867b0cc605445af804b180a32dc409876d0f6e2b7a025c1b315be327c1d883230a320d0c84781f70096045c60b415182a2198c9028c9f244a2d5428c841716d617f45b4843b09c62d620a8c3770366198c19183b1193e146465b83431026054c0a8855f0eda453c5719321263a1edc0d0804b07050f361d081a71f960afc0ed43778d2a27da1acc63900550b5e36184ce850718e4960426d8cde19841ae423183f240620d4c2ff1fbd0696265923882630e7c1f8412f82064062066c10b05763f42002c00518be3682040c0d904f5001e11d8cf6800b22c40038d99000a04c46c682e3035234449f880811b2e010c23b912b18a6024c0974081819a363c04c80071b3201d400281311b1a0b8c0d48d1127e2019c9ef8403010241240498d9b09b203bc17c8da082bb11843a84081800e36640408fc7000e176a066c0071b3200140988d8d05c606a468893f100ce02448de90490b82433c9b78d97080602048848da0810306a4688800508c20692003c445000a04c46c682e3035234449f893df000e11b46d080cd1b1e026417c80ef00e236140fb883b010103360988d8d0352344400282e327e211b436c85c11b421114003815d01990206033808082bb04c46c68237012206a4688846d000a0b8c9f88067010206a4688846d000a04c46c682e327e23ebc0fa84a88263208c002830102624f2c6cf4131a7ce04c46cc800527be09f411890d48263175c1414005835234446c8815d1b3e04c41368d8d0bae0012136cd91026201d49ef826d079a33f2136cd9327de0b5c0d48d1100ce363c04882e7237640c4387919d21e63612098c3771b320b5c9ef846f1b3604c46c7809919fa47746c6847100e236140d48d1104da1b94175845c84db07a40fa826c8263366416b81a91a2211bc6cd901f0f5640c41ac81311b1a0b9c58383db0dca12a619c93b51b0904c61bb815d1b3e4f7c0988da088df11bc1ac4471a7be44d467e446f86ee) (q (ReplayFast.packedGroup 6 0x40442e08d59124633e4067811d020207bc6d4815b1ced07be234833903dd040600c8d591bde015400c808901b2404411d80811246033c08e81011cf9047628c8055003208ec040808919f2034c0fa41018032402c76980550032356411d808101120364808892319f20ce40808e3102fa3d52067c0cf023a05f40bf8f50823b033c00c8d59023a37b40c48ddc823b033c00c900b1da6033c08e80550032356411d808101120364808892319f20ce4718810182021bf2067c055003208ec040808901b240444918cf9023a015400c808901b2404411d80810b82402c6ac80cf04c600243d485d5057a05f40bf8de0857b0ce400280cb1b7d098e06780191ab2379c0c48dda819f08ec00c80550102402c04480f101b240442e080cf023a0ce4046815b04c605fc0c482bd1c06045c0fb86e2857b07a437181171c39098e19c8ecb03d21b8c08b8e2702fa3d220adc009024e1e942ce90b70dae0a942ee411d80aa006404480d9202208ec0408923023a124c2e08d5904ca16742d98da91cee049e261804908c60fe40049371083d047671b811d1cf20624732411d80321d348058d5926c2059c0b98175257a38b46f68f651d9e06fc13140cf80321d34067837700aa022406c901100de08ec04089230b9e307c16082bd22e21a546ac913501a60c946b840cf983e033c02a801901120364808823b0102248c2e08339201604740ad81271db205fc1328e090b66045c766835102a9049e00c8d5900aa022411d8081054a036480885c1024e05f40bf8f5c824f0ce413285b3024e31b40658de906a330cc3924127800a38a46378008823b00643a6811d1cc205cc797411d80aa006404480d9202208ec040892306aa45c415282e5082204749b081731e8504761ca80550032022406c901101a608ec04089230b9e1a542e080f1201635646d48e7308d23fd41a89367031e049c08e83f7080e39fc382844b097a39da208c175031239aa1cace8126c23daa1aac2a500aa006411d808106721d348058d5906aa10441ca849382e605d47ae441188220b847928dd31d7205fc6368e1288233cec6ec8ebf02fe31b470d439580321d341ca435580aa006404480d9202208ec04085c10e9a056c1aa83959caa0b84730435580aa006404480d92022173c11d80810d2a034c3a6806f26c20d546278d7082b7033c19c851102b61c948bf84690899006602a823b069e006416f904d20210dde79b82e11e4507be0fb851727c64f820a7c08d012636ca08ec09b0ce6104409341019ee2130c6f7401980320d3c02a823b209a312a00cce3d069e0a3c249817d0f2e05e4080805504761cbc81b827d25a22d3c07480191eba0ce408e812506ee0e547fc411d820a053c0f78e3f00d21b8c824811d211a3aa48578e8a9c7f02440478e968033006479d4e3d869e015411d904d205d055e9f48156869f124c0be8101029e38f411d8e3f18964b441a7479782fe124e080814f1c7a08ec3cb8c4b04fa4b4406c8e41092606241a74e419c7a142271dc399071937de25d84eb228e02926fac305125d2e2e29485088f3b3dfc283401980323afa3cbc23b00aa413471f42fb8a2e143c7b241019c7a08ec08082fb1b4a08ec02a806f189609f40af826501be32a49a242fb820238f411d82fb18964b443cb817d069d1e5e08082fb189608ec9688e3d069e06249a2848d8cda14121a7d2fb26890bee71f8101847644ec6258101069e1e5c5a78e6a823739d428241018476015489d8c4b25a21e5c132825f0c6e452c080856304fa03a481b848d010e124c71e82fb079e1b547208183045e0d7c1d0866b02360b6217dc23b169e09f4625879d06ce0bec280479d9d021e742ae8b8a8f3b14742ac8b848f2f08ec89d827d01be312c04384931c7a01540fac06f02ce07d2080c23b227609f406f8c4b010e124c71e805500de38ec08081f582be442c01c4101a276015411d8e3b04ca167413e82df169e4b4481b848d051e38f42308e4504be0a943cb8e6d03ea37dc080879d0e8208540f58e728f2f3e6c72e8e591bea394c72d810303d6013404883f920321e5a736c3d11ce5391689d823b169e39ac0c18e449caf01342104df79bee39bc736804d07f2108271dc23b227609f416f8b4f25a240dc246828f02f2059c0be8e651c76450473183d11cad45060368e73020607ac10a873b2032024472a513b80aa1cba720c56b1c8144d672582d89c8315bc7205133844a145271fce3d0476369602a82650b224d1209ac66d02691cbe11d904c8e0b369439784c31b4d112e380870521461f1422584eb1cf215d471f512b8c72135a88cc1e902a93cf62888f3ca21307fc11749238476248c13250f383d2415a7cdc06900da397200cc0191e6d3a164e88305143538f602a823b086a099271bc2a5183d186602a8264854f1a7440987f316d60a9c30c4e358cfe3e6a3b3c05b04c911762a7920683eb0f443b341ef88ba07bc0f481f51d09117622e81e703e238f222ece371c690e5622e8394a1c3136c2564c6f98de1772414c08f1051185e2878ce68983130425b8616a0d741ac34d4e4383da07dc72150d58ad64982040c0810111049e0378053024d43061e291f51999423e01f80fb00f1373604882e12091301e048808d1b9920ae4158ff2955b14342878e6e8fb71f6c5568627180d421631789c4a0e7) (ReplayFast.packedGroup 6 0x15446c38bb8909720447c388190dd619f45de8b590d9a19341d18567060204c45dc4647874604c214cc64705311cbe43185f910c6212c3418a69119e23345618965076e0ed4921901d0e5d29a688e8875102125967c5911c90c72ecc2af8baa909727bc58c884b0c52218c4b28ab5223a2d6492188190aa629a458883990c72214c58d48639632212c3148b15156a44745ac923f248620642a5824f14d21bac588886301c92e9e5d385590abe2ea25a0c3a1016a077a4f7c9ef176e27bc5d74a018a5a32a24f7c0cf140241b44f746d78dae02d45a841318da6089c0984b01a3562d045804ca9844a078c0ee8d591b2606325a0d1ab07622d02653c2d904821d9a150d0170541324e84e836498ff154443c47318e62151a637c8670a052e862a68553174126262a5898898db25942a68b14986730cc2a98551174530ce4c6854f13112ef631486211779307e06c8fb496a3140c27b92c28fef1fdc25d84b71bb51fde7a384c31bbd1b5e281850909ee13d422186d700ba1fda5a7cff926b12c768ec907f049e04dc58e476b882e196c3b546d78dae110a58eccdf23ce0392587c3a1016a4b0a42dc3a110b50cee19d82d4951319b4338906e944f20bc0ee47b38a7e1eca4ecc52d226d1e7634088788027004c3ce41ef802607ba09ac0130269046e009811a9257004c6754923802639d2482c013218110a600984289203004c65e478780261e1a47cc01319ed23c600993328353004c0d448e780262c3a470c0131951237e009933c9197004c92f48b98026425a457c0131b1d22a600990429147004c6e848a180264b1244fc013258d226600991f4912b004c91a48878026430a440c01319f921fe0098d0690d7004c63f40ef802603ba01cc0130071219e0098f7e90cb083c3a748638602404a42fc8b71511216e31c80b505b5214e3758629262a1932425c5f9163921063ff8e06907b183c2dc482b8e9e4a1470347f7a5da078a320c013012a00e47bf925a8b8f0e2482344bd8d2a0faa1d2c033052e4bb2038c1111cf501be13b9068802701bc009836d00de0e9447c406f91f201bc2f7888700e2004c1b3886b10be12f443185c7063a067e09b91b680df221c320801311f201bc86b836710d604dc42f88630d060c740cf887f0bf246da3abc31f0ead1e0e31793068e4b1b4c1cf90ac8b8f004c29b90d689371b4c1168782874b14e403740718a5a01be009807100de08b40c940759fb214ac70840738c6e3e82013cf6d1e32170c7b3401b874a4b8c7be4013802601d4037802706d621ac03985c70c82221c43f88810c52182c24d801a8c8314c443545c790d601d40378531086a125a039c86b004e1a540398603225901ce43f8013004e0dac44385c7004e219c039807107464dac19283a910c917ce3408b6a804f009c435419f80ea01bc071c5312135009e013801306de388c47c40d5863a40a2013c013033e22042f9801302f6038c06a822f224a19c44318209030e334c8388b8b082e198c01381ab06de4cc42f786410f1a1f94392918b10a6227c478855323f51c96314862b11e11906433874f07aa0e8c1d2885b222a21922f9c07100de14c40a4818d044a23e2266c53103b6327a0cfc36f0c0a450a072c3a1016a18e416e40c5818a01ea009c01310d6038c06a807100de14c40cf8193029208ba009c8670e4a19d4435807300e201bc29b81930412089400980e506b62d2c1d185011fda212c1ea843511ce1e4c48085530c5e1aea072c013113201bc038886b0a6e064c0cf8209026e219c83288ae8027004c037807110d614dc0c9820910ce1c940398641112a0d6c5a592af074614048f48f9d086a22842f9889e80271c94340806f00e221ac29b81930412067c09b8075002613340729300899b01d40388e650a1a399a072c86704120394039807500de14446b18f0f01fe1332072c07500e2329c79e8e628027219c435801301ca038c039807107460f2c1e483d5169647a43c78501102a10d4927869c8e4b21ac009807100de14c40cf8193026e082448280131146219c3208ce311721c94465479783da084a392c07300e20d6c8f483a3105624aa320c86701ca038c19c83ab079601c43208e630a223cfa009c07300e2004c5a5931b23fe4aba009c01310d5190603a807300e21fda073c6910d61004e43188670026181407280e30796039c32083ab1e85004e3cb80e501c60f2c43380130e491fde9a48e6e8e4b1fdc03a80731152237c1d592bb0e4a4afc47047f7a286004c45488e10be21c923cbcc9311f11cbe31485f90d062daa392c07300e23d02382c5171d010bee17d8e708dfb05240c646e38b0a17c42d246d780c249f22e7cc63192e33a21c5c67307164d5a25ec6810d0622ba249c67f0d0627ea0cfc06f033d112e17b8ebc8823139c2728b50880f3b8c3558eec878f18d421d8d1a872b181c21a852f19ae1ab21bbc693078d0d5608681851b5a14221a8c6630a5e3ff2160c595047616e215ec4bb0fed0a3e0298088851748a44f0415b82b637ea131c9ab0abe26920fac3f321d507be04b8e8e82b736e40df81b51b5504764ec925c8203378c0df8ec4819f033c2fc8840819f20f4513408188061214145401980aa08ec00c808901b2036c8088081051e30746d2408180aa0064044808101b6474a040c23b00aa0064040808901b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28a44d7854b133d28a62a685531799257e91e8ceb0aa62f523f0c6750fae21e43f086530d021a0c2d28b2e9203089c97a812526b1233664f90931202198c24285e8914f052428a406f80de2332406c8a714991ece1d886cc8b77276c2a589de80df01bc67e8ac48b6b1b0c36282d480df16ec0378ac50d3217bc2da8cdc8b7716ec2f7806f158a1ecc2fc85b51bb51ece294843119a6127c24a8fd302f231122ddc06f158a17e400f86750bde16d44fc87b314aa25049368b871b7e4004406813709da28bc7f387bb1716291420b84a323da3e3a2dac529199e41c421a86c3093e05e42c0406f80de279c31085b5197a48044f08cb513b916d666d806f8bea2b1400f85ef0b6a257c65e8cd700de37a22dac95f0bde2b1421a85910b76093c19a9099217637bc5628435003e17bc51485b513ed28a65628ca1026e19d464483370a3a3f8c51488cf146d257e00f8ac50bf2257c6fd86451b7e27e26fdc01f158a17e44af8afd1a9e293265ec635197937be19a8de692bf257c4cd4de9886a16d44fd4de79bce37a449c4ded8a9226626f4c54b1279379e2a98db98a9a28aa2dac6750d7646cc18e87730a3216d4198495f9b72257c2a88aea9b7337742988cd3026e3abc6dc91109bbb2ce42a8896c9b7f46cc28c8dbf24d9376e4a08dd98aa628ba6e8cb250aa625b26dfc13719a536e62a8854d17e536ce4338c098a62140c2988c09124536ae8938ed09b5346e46004da58cda45dc4704383870615647c64d8f9f022b2a67cccf90aa2154c5914d7188ba28b42a8893896ab2d54538862314e52d563138631167d2a0e5aa8a83173533e64b3854f12d533ae91e89b499af341c4a14bdb87424b320a8c43b02a12f4e66b82d4975f042416c41b18d3206c2562c5ff144328842af8a1e951b2b14543862515192b16313863317492ad62a9854d164124ae1d58f951fe122b6310862d1519212e565854f158916be2d78cea8e7b10b49c6427da06e09f202fc05b00be078a39bc42f1b1d16d61278da882a317bc31a83c726c6051449540858da63e7a037c6210c562f6a00fc8cd0bde021400f88ad20e210d429490871b520544338849f0032059c0be8360803f2334042852d0b2221cc2f7801f0d8616d46508435210e052c338886700de05ec2bf45b58c6e16442f78bd3156a16d48b68508803f21cc2f7931125fa007c39b8d710b7f219c2df406f8d2a09dc037884b05fe0d72042cbaf010a22b4466873d02fa328239ecbaf1b4a021445688cd003210d42988cf902a23ffc39e8ca102ce2d2a6d4c5bb0cda1402214c63708512ebe4668085115a10d42f78bae9b4b23342f78085115a10d42dd866d0a62140268dc0ed07d533e62f7863704ba33e42db4ba181b231da13ec27d05de0b52456c5ff115902164668ba1086a17bc0428baf8a62127a042c5ef0b2216ec34a8873010a006489485e508aa114c874889f0f090d3e1a785ba974323342c8869510e617bc5d7863725de4bfc2db92fd08762cac6c7801909622e825e9c5910d2a21cc2f785b924d61afc220842f17a62ea25d7cda50bde233468d8da901da323c07585b50c6a1b1c30f85910d2a31f48028b2b04ee45b412f805b0a1214645d792c31c5e17fc6194da9a00a1cda5d7cce1175d369646685ef24d610bc4668d1b0bde49ac35f85910d2a21cc59582771b1f16442208ba88e6f164434a8b2b1f8e09e439b4d718b221a54160806f09ba44a268dc8cd0bde464c2c885b700c61a5412f90051a3516fe4919124803f007c220892b0b7d346e1608b2a9a0f15342a98bca925717bc97e88730b6e19b43338661125533f621a909299f321cc2f78c9719ef057c4704ceb89f219ca4b8c20312e1335e8e682d8992f19bc64b45bf90e617bc2df85b90882238264bc66106c2325c1af4cbd90e617bc97e843b078e16dc2ca8922992f0b04968411381b603ac11740bf817e044a618c62f0c462f6a602c42711412eee1cf902c85db0d0c1764a318a9e28c25dcc18b031e141c2988dac975b2eb45dd4bb78df2325a5d9d21113bd11be19283bb0056475c670909d08dd2ebe0158c368e0f469c3834bab831a0d2c0ca4ba990ce239a24cc437093e014c284434f869e12623c2c78506b90efe1ae8361077e311a5d0c07d06920cfa209c40308252c6658a85030a0210ac4914b1589ea219c491843d0a11165e2cc8596920319b448085028b2f19b42cb89230a052ad634a8b2b25e6263e27a902493130b543b382d881ef03dc281492b9256141a4b2c225180923362fc88cc90470c941dd90a723ad13360a484cc85e31a5417882f3104523661948c30919f18ac98348cd9476157c52248a78a9e4a24517484b8d2a179497984550c7d1ece3108a548363033c0d88a8b1096447440987e50fe62d643d98a8d10c722dc4f3472f974226244c546478602191a0d8c863223a20447c388190dd6204c3f987e5054a212c4f7872f072e0f3c33a86b706e218a40d887c9114e18e442989930aa23e945dd48a7914e22ae5d285531325229e33e8fb7232a4a2c36690dd202608d41db8105096e23641664863a23a204c3f987e5109627bc39786750c521f2443187b3177615245da47b38cfa3edc8ca90dd009e1eca431c629072e089c369903483630dc445388ab202636ec17281050361212e067872f223a212c4c78bbd16b2) (ReplayFast.packedGroup 6 0x46dc09b937b049e1a6433a903f128a192429691250a1213b420b843d101209a44f781bd1702167c5f88b6d0a3e1b6a0dec54d037a0dec5b242698ce20e6477082688c931a0c0379231185218a43248c00833326d4341898700de1a74409876d0362279c83f813726f6093c18e889710221dd48a788150cea14b48928509082e2c742208ba3145222c447a862b04d22f340cc8b5a9747267c46789ae963b1a0c037869d102a19d458e8a2915fa2e0603787e0963b267c4dc8783135d26d64da89870362225c341806f0c56267c5ea86498c92349a4dac06f0362279c9bd824f0d061a74409876d20fe04dc58e8637091a26d49228bd4936b01bc0d88897136a154c458448d8a6210d424685bc963b225c0d88afd0d0601bc34e8815163a267c5ea8bd90aa2380a58ecc290aa633aa4c3c89703621a0c4c38b830c5601bc2a98878912f06c4341806f17021a74409881b0eda1e4c44b8b1d13cd225e44b8a811746225e5c081b1188a18dc341806f0d3a206c3c98813229e20541d089e726f6093c8e28c0b0c561a6433a93072466225a622c1b110022bf4614c06f1161302e5ea855d17892e060d88b81172e2a040d88b81172e2e8e34c86de970306c42728b8117052e7e485843b27062e2612e8012970306c494484e716ed2dfe6ac8d4a84431a7440987f30fca2dea054c22101512dee2c38fb71c6a46525bac5530a962602561c1dd08324a9a4d9cbf30a9a26ca534c63516de2a0421d836f158614220d8c06f14d206c25b9cb730a42147c5e04b73973e14745d145378c6a14dc19a84331976135c64090eb092d2dc634c860e959b18947154ac79ab2316416e4ac396fe135a4bfc9590a96256a4bdc60f25dd225e31b86d51f411b7e0a48b7116e50d060a483991dc21b7c49141b1912e0d040d8869906de01bc561852d0d0619d434e881312f625fc563851f141d2b1e71b86350876135c8758f3492ff2b0c29686830d3a204c4bd8b6f159a147c563897f1c362dea5b7d39527062c547de4acd8d061a7440a88130cea18845668b6f241a15345be4b6f92fa4c1c4c04acd8c42400a561cca1026e1a0c34e88130eda18845668878957f128c263497b8eda2b0c4bd91d91c36093c8228b6e9507320424b498587321b7a44bc3410362225a4aac5870b4a33143ea489780de225c341852d12aa04dc28484171f6e2e245ba8c450a3e485a4aac6830d3a204c3b686751ca641fc3118955157e1f2244bc68300de1a74409876d0a5a19d44c28137112e2a0c3e48acda0fe255455fc54d1591261634e8813207e142420b8fb7159a261470d8b80912f1a0c34e88130eda04dc44b8e5307322afc6ee48978d061a74409876d0a5a04dc0a58e531f6e377420b831d157e140444b86df10cd2f8631087c8868306c4037834096ff405484190eb18150d064c183409597188443c46df86560a5c7e5939d0bf906c636f81b115032a0453ec6c513b106c603786df02921a645b88b7314fa2b2c28f81b095971a0c0a4869916e22dcc34d88130fca2b2a5b9c2250742078c0578cdf17c214b48664b71844a14dc7d58ce903ba1b142c04a81844a05242968ca103ba1424674844123de40323b5cc290e251b7e341806f0dbe2e646c2900e8dbf01bc3418e510dbe05243b58b731502242c1278d8e9503138c5bf476b82921dac485824f1f022b242ab8ac68ed7139c5b892f116dd1b7e03786830d36204c3f9876d0fca394436f8b73172a3c6c2c390c9232a431c20b824f16fe318454046df80de1a0c728876b09ce1b7a3b5c76b17024bc45c4476b8d061a6c40a876a9ca339446c2d093082e1f948648cfd227e2e5236fc06f0d36204c3f9869913de2dd436f922a98431f846108ff6934b26942a68bdc94fb2b1c53e8d851711394e83f8acc86831884458426990ce19c4713829704d20d0471d4abf863a2afa6eec69d102619d42c38fb71012105c6ee401ba3b2273c00d8a089c8b18a452a4e4193f226fc45b89d29c7f27dc5aa89329c7b093c09b890a9c6f24dc9068a0c9bbb13b4843414d85b6440c16e4145829a05144704cd9a30e228c1414b558aa20f7a565ca15138646524a4c06f0cea2d543e48ddd129222dc4254a959552138454a4abf86462afa540cacb23b62a0225cc4b919b1119e2338d688dbf188c36f858716c238d6127841718c138c62a788b09c5b1b1437a4953956a259c98389689097254c61d8aba8ed7188c33a876b10961f5a714c62726fd389e4338297223d38760e0874e9bdb37b44cb440d88b610342804e1b8cf24832178c2ef05e1384e33c931892cb14b44b247fd8c4238d239ec0fb0ff9171e10185c68dc718a4371444b8b261cf20a7c08f029d0d4e1c2844a825b0d4c0964cad89ea32b2704c679262d380e33b87d699ab019c83d4c53840a4b221e6c60118a50cb619683cc84d70b8c135412f83da04ba535c82f19a90ba633c91ea84730ba411c48cba3fa232a533c7e50cea22dc2c390c914d6299c20b8681262d29ce0378b3f116e29ca6fdc6290c422cfa630c85b243a31826c2c31d1b091dae35088130eda1f942c3876b219137be2a68ad6936b26a42ae89b49bd3198c5444dbf900243249169212999f28a44cf4cbd89fa19ca65ac75f19992cd62a48551135925b64b6854d166931164c2854d171d25264a4855114dd2b161d48f88946f)) (q (ReplayFast.packedGroup 6 0x58a0c7cdad021a063a57cc3a720fe225a13ad03704ea0cea57bcc9322292bd66c68ba105452bce13b8c1723362d340b08cb295e340dc93b4acb8c4242aa55ec67d223a21e44098abd23f2421255ec9cd0c6628ba3c4c1f70f1129de316862b14ed2aee3108e449573034c04487e7013d2a5654a8672956f026404a80d301be4e42559c099130d2aae9328866952b09344334a8d83061602542d39d0355197632e92688a7b14f494f41358cde04d2541c92f0aa2272a539cc81092914f62a4853c93672cd44d94a71a57215fa4ccc4e709c626621b9c04106e523fe28f852111fd29a6340867f17dd257e329895e94cf2a0c2674a29a7322c2250cc521152127be7e582030bf90a76074829d040526d664783cb871a0f2c101c38d04063f2a4d0c5030cc636d24cec99d07620eac5a1499d95e20ea4581440f881e3f0c94340bba58602ec06b8ff8932b03b489c45cd8b9a0ec48d28b44930f4e1c16a497f8d9e1ac24b7c54d0aa22f1a4afc677233d095e4af82571341096635f807d04b225fa0f3c1e703d21bfc810870888ff25bc23d847e92df11fc239847d1aed239627384e3145911fe23f847508ee360246ec5df0b0122ee4b788ba9117222c6a548db8b2233cc35f85b681cf1b4407345c39e2e170c7aa48bb9ea211b46b3488b88da3c3a23fcf7308fe35d2423cd4708da3bf204fc8e511b622ec4458847013e2372155cedd1b8a0aac77f42e785ce0bac790497f89ae12ba15cc2b922d125d617f90ee800b00fc01e80048e431c84231872692db25b48b5496f88fa11a46b1496da2ca46824b5c09b09a1259e69f8d391a79254e9ca843b1b491f7e3ef869c92972efc2a689948b93172448549499a0e2672478c45d0d722dcc6f68b550a9a2f1a2e4d395087618d496e84d700b6004c9c180b701b6477c7ed458b8b1614342e4489792fe154c6f748099012154c2a5894c9013252c2a68a8e8dbf1b7c2a9854b12e91b7e5ab854d12e515565ba8b7d0a9a25f2253c7e50fe6432494090dc855f15342a58998850715543ca84a684d324fc2a68a428443039421c9187050608f404c8063080a23c445791008037202436f801b044209a44b78699112e154c1578b26912f1b7c4048699055e06c400d822110cb18ac5934863a5c23b1c886480980360884134896f00de19d488e88151bf61f5c2a68b368dbf088400d8b3b1662155c59b426984d22a04110801b04d21a6436f8a7313cd09a6110801b04d22c9c59d928909ce2c6a134c01b0442139459d422184d2006c1108a810d3214b45348775074f2ad44b3854b12d109a61d38269003625b400d8221074e01bc59786810d3a20643758b0b0d321b7c7038a70874f006c0378e410cfa01bc00d8269044214b434c86df074e18e42c386b90d3a3edc7cb88131032204420b824f0a12140433884f506821a7c7168c6d10c6147c1b7880890c72adc7048af2901346447ad469f8c72214a1d3c2690442006c0378675223a204c40a87e52192105c35c852d0a1205244a94269803601bc110852d1bf621e43408c21156d08863ba826900362024110877504d201bc00d86a110261db435c8675074e1a7c425c8650aa215244b4476ba72a242c89781430296238234fc1490056242c127869f0a922aec3db8af68d3f2ae43db8af4874f4e5421d88130eda20549c193810c92248c09b8593225e093c19b884a84431dd4134801b101208843ba801b00de1a844098811102a2524015869f03660e9c431469f8d72152490c939b0d3d0e9e8a7876d112e2af45388af922de0dfc99b82890232309c09e83a70ed5225e5338ab890c72c2c5338ab284431dd4134801b00de0884404c80910c621964b5854d1665218e2a4855112d220269448b1284431ae471f86b90cfa088490c477580de19f4565464997124c4a134c01b04d2192467c8cfd0eea2c8c3f0c4e3162d1dd62a786db89ce2c42324c06f0036192436d8b230a3a2c7a36dc62516b11926037801b07be18945918559164109a600d82690b3f46b492a4269803606640d8c06f16b1066631186251649006e13481b10d0601bc4f3869d063a46dc40981370eda4764127890b036201bc0cc86830d3a205400d82690cea2a045148ba28333066400d82690d320abe2968a688333066485d8c2880370abc0d8819913ce1a0c037869d10261db440d8793229e006c50c42af836206644f3868300de1a74409876d23b2093c18e91b7026e09a401582af1216257a157c1b1033209a44f3868300de1a7418e91b7026e204c3b691d9049e00ac2cf8c290c9218cc157890b00de499c693899e8c93187c485848d152a2a322cfcb9712162e0c65084e116ed09a6341826900de06640d889e7063a4dec8db81370db619242cf89b90a5a14245fd84170a9a45ec3f0459f863a01bc34191b7026e1a744098675116e254429691250a122a9427684170a9a20242cf87e08c9348ac32446db8362066413489e70c920c740378683236e04dc34e881b0f26311401586db13722aac4328c008db701bc45b8aa9207e41da324c68300de1a74409876d229e206c3c9801a84d306c41348b9a86f71a7440a8e0284d306c40cc8a8500de218a0dec099012a41520ccc1990362279c0de831d0d0601bc5b78519236e38f47c041bd8362225c0cc8a190d0601bc34e88110eea204c8a789e7063a) (q (ReplayFast.packedGroup 6 0x381c54845158c6e0e843078b24891b1a6425c803100de046c33e869d1026123433a90bb0f9248545628f1c891b123401544b988ba046a246c02515b21104217897b16390a0e29f828288bb08941ecc52d0af509d613a827c861b03e46fb430b8cea205456f93071615046e0378675061a0f6433e869d1026046c43c845d0615046e018861f2176103c21a811a87b30c3428c803100de19f434e881b0f26123425c8435210e19b40a985bd10f2202436183d889730c34246806f0cfa12e45888878897319f434e88130fe619d428a920d10f2138c25c451596b222ac2a9851f1351123630f840f086a2fb4843440f8c5618845e2851f17490c3603786a11026103c186848d1ae22a1a246c4350062187c85d811b8b7a2adc33685950b26046a207c03100de1a8440d8793061a10d429490870cda19f40a985bd21761b0c64a8b1307b34ab42aa430d8cfa01bc4a483d90c420c321ecc06f0d42204c3f9862b132238ba1a4d12117590c365e6855f17890c2e4b78dec84db18843158bc484cf03b43bb412b84ee0d92018c03119fa04aa125ca270a0d051633681450a0d04ae01888b10062124c6c3806f06ce04ac31b81318cfa1f82095c5311ffe10d424685bd0296050c33786610b2a04ac2078167092d04ae336866715c5027e67091d7206e099a018c12b0a32124c34c8031013e0e7c0988637220a2c5c220842f0496025415d88a100660c2a098c12b0a3204c404fc03109261a6404f8637073a0c348828c771b5a0d2412593a30c1e0eec97f836704d907763108caa813f04ac04f8a1900de0f6204fc6d3025614642bc403182561464249809f03ba2c5c0188149044629ac28a41dd82561464098c49306ce05241118bbb0832065204fc4930d32027c31b839d05aa0b7457a91930132164459a93aa813f124c09585191b0e1a64098836703ba1b1c360809f22090f661f48b5883bb04ac6c381dd074628641f4886483bb124c09585191b0e1a64098836707b60fb488286bd013f110421781dd0b2206e41508ba911fe027a0eed1050c1e401c2dc8b23157233da098c03106ce1adc19291d7107a1d7c679412b825604c4249869903ba18dc1868b17220a36b41ec430b956600e497f82a10c1d092e31b9105061a36b418582db0692183c12543d986ce052411188a71b26062a0eec12b1b0e124c015839f06ce052411181dd03c6364c461425785421cda095c131092604ac2c88257061a054c63b8dad069318dc1ce82db013216440a986951d2a10bc598889f1c964b6c8d383d8825704c4249869904ae18dc1ce830d061644143078c7708824bfc97782db0cc20a8c04c812b11c1095e0988d87060201bc34c90bb04ae0f7a133d09d06b504c62498b270d2a2cbc1cf81310c6e0b5458b8e4b04cd0d1638f870d0e521c2c388809303ce448a133c3670062052411188d91ff21452098cb2f073e1a6436d8131220a1b0c62d413189262c9c597813100560e7c0a48223213e078c20c8591247235ec39b81b9054104c61cf86950b221c94113905f02620d141dd83bd0692099c4808419163e1afc54a8cf3105e19ea597c493164e16445978637073a0b5416e815321122cd663b805d085e2cc4725869501b6317c2f6cfc70bd92cc635b829717512cbe0378d87217635c41ef4b1f8da61b2496d8d7a85430c9c60b41b98d2a1be414f81b9054203b45444af58c6e0e7416a8b1f15e92c9e34c85770db601bc3078f5e964b16e433386c8963f2c7c330860f25fd20f61cb83bb08020f6c330883c95eb183c88292ef15e92c8e64b85b8963f338414b8637072e0eec192827d15ed24061138901169d219633e86750ddd0fa622e8b1087b30f641f4835c8db70d9c249459fa63e276a249c49310ca2a0436d806f0b3e2d6258bc637073e1adc7d08fa715b210bc2208b1d052e0b541ec88ca90cb2194341806f0cea1a74409853d162d2c7644c88a110ce00e427f8bda962f4cb43e44a1d8c422872584c62b10f12a46548854f0a922a3a56cc153028a4c4a548ca9f260e2a42559c6370b2a23840578d8c943b18ac5ad48b1886a2c22432ca8109251b6e310886489272acc28c88b1086a2c2458d806f09261a7440986db162e2c743b6843500de28740a9866d24152ace458843500362b641ce863702a619b42c9859515652c764f889331c3627f2559cc2d1566046a58bc4e513b52b660378b1b143a2b62589c80907bd2c26301926a95b319d43508813137e27dc4998e2913f9046e298811a959f48344f34a1d8d061f8685d8d7110f11b6e4f0893f163a28b2270cb1b09c21f8436d8b228fc3138458d8a1d0fc22b642738ace95b3139c3108ba48fc313840378b1b17aa188458b44e180de2c6c56c84e10fc12b663158a1d1636138c567cc33236528765678a1c89c318ac2708b08943b2c6c5898ad891632c6c03788e51ae2287431588b0963b386c5284b1389c62b3c56a48b187be22c45894b1b9b0e006a58bcbc716460abc4584b119296147c3974b0b9316147c4d14adf902a204c33a9307241a2ed428f8be292df25bc3e44a878cea1f224c8c55309c622ac25cc4b91321252664a872f09c6333c4a4926312952866315862d14322a1a568cadf0a422b42184c2e507a20c22223c5cd1602111c57d4adf95be147c56a4b0998660f7a263c553098d2c0e0ca819103fa) (ReplayFast.packedGroup 6 0x26644c6486f8c6e097422091048b2b18dc2ca825b0b7921b63368e9510cd1cbe5d78bd28483090439748498d0a2c1a2dfc52d0b7e219c2178500907b052421d92d2905f320480384ce9047208c2ca93649047112c49183c6900b1dac01847e18cf2278a3dac311019e184477745eda1d6299a04fc3bb013e1a544114317a512489a0c7c3770a661a4c359860d0b2e1b1435e86c31afe4a3c284867109ee13d40c781610f6a008413b8c1b06ba17b41e48b31186e02a418b84388f6b13dc338886711f2017402b82dd05b601c40ca47b38d0a1a1c51e435b93ce09544e742ed8d260bb41ad4777a1ce12c23abc1d105b11d564b086e28e630c14632472fa02e261a392c9cb0a3a271a0c7c18f03211c3614b80288dd329cc1f940a9829202a22f6c0ed05fe17b236dc3bb195d16b660288de883714a494c40b181623ad2207c01b049717e412542a7a2623fe2125c37108364e241b8822304961b4c4ec837084970dc4915837108360e7c34c859d223a204c3f282a70b5a103c86484170495103e4f3883f153a2aa2125d289244a092c33186690cda19c407591990e5a44f2153c41b223a204c3f2837123920e7c207824f0b5a4a7415384170496004c0748507053e0a0488f42a78b3a45ec8c590c9054e2aba2d6c14906e1103e8ca89e7116e103a20dc41b0a32046c12783710c5219f434e88130fca48bc2d6441b8236093c9ba841a8daf00dc77d441b8236093c20d86a08d3f44345b4931c8cf7098408d45a9882e16a222bc531162a30221b8c01b0bf244748878371073a206434f839486e319ec2ce917b223a204c3f987e5079e1b5c1b886db0b0e46546558d9d020a115a36dc2a7139d1b5e2ce917b223a20447c388130cfa2d642a682a7154a161c7db84170dae1ecc7048a5e8daf447440987e5232a161c3f98a611956367412887b4854f447440987e5116e279c2c391950cfa0a9a33dd11d10261f942ce863b232a279c45b895084d309a42a89160872b16742fc83950a9f0a4c1279374872b0e544ed441b90261f948ca89e6872b0a4c127862f2482336c3178293049e054c2a98293049e18bc88e88130fca16b420d84170eda48fc9848957072a4802149c0310526153c5e1855f1791167e53488788a9f0a4c0188ddb0a9e007c0dc45559026206c3b6914f0f26218a25fc4370a110a4e25f854f003e046c0188afd16b20a4c6dc8371223a20447c388130fe61f9433e897d133e25644249195116e094465586cd25160c1c0fc82cc85272d6488e881b0f26204c8a7876d102219f4149854d0aaa225c4318b568527267c4ac829312e512fe2a7801f0b3e12fc33d8a368b3f167c2a7467b8cfa3eda320c37b082e3dd41ef459f8c5e164e00f8b588a9f046c00d437b8cea0dec329905a872b2e2c09b8af88543166415042af8a920aba1a8c35107290a9e31382a68a2b14c446644f98c4240d2260c3a10dad12e62a6873080b30164320438ba1fe0e2a1aac17906a9124e0928ea48527161c1498fb6881f29ec3ab8aae87d30c7418f89ea823701bc08d4293882e382208dcd87023600c46d58afd054a0f3c149911d10261fcc33e825709ca3ee2149d11d10223e1c33e886f10da1b346018caa84af161c2608fb6837319f4584415392be21e208dc15304ae007c0dc88b7138a00c4149801f116e046c4e54293803e344c45b89c5116e18bc3aa892e8373095c0a989bd052618c400f911d102619d40dc4365803e44748fc88128527344c12b8153137a007c88e829310250d165db8ce082a7095c1a28031003e344c0a943458062095c00f867d1526376c43c42578062095c2fc8d8706ca2a4c1f48345245a38ba1f4c39f0a3205245dd822315850d966c3867513362a4c35d87731a9e0d9212bcd87006219d40a98a93223a204c12b89cb138a38c44df436585162bac8ec8b38868b0a2c5758f8116710a4e44b91f884af22dc0dcc59f13c1054e5268a2f0237153c55e40d182fa1422018c699092600c408d81b90b22054c31b8fdf156e095c96d92ff0b820a4c0a483a1158e0c2c36a80730cd201f419f87290a0640cc068818706890c2e0a48a008527124c018811b0372164474a8153085e2adc31b8fdf04ae01bc14988f10616103c5ac430b823606e403786371fbe23c499683de85272adc44f86950a5a16fc150827705260c2c1f481a305ba239c3628af314e2258c1b243e99a3a15ea185ca25062d095e2c88153085e3a5435b8b3104ad06e608d88b100621a640378675217606e45ac83e906160d2456888051e3a44746a1881505122a42185c519061605244ec86c519510fa625c802b07d112e628c929906172c4433e830b0d3906e608d90bb0b2201bc27c83df037216f436184b90a5a276428486df0a2a225a0dcc06f092600c408d8591217613e41ef8311088210bc25c852d03721af46788a8d0e9106e629681b905422ea404a8dc32532202227cc06f092600c408d859121761a8440d87930d2a1adc1928cf309ea0f7c27c85bd0d861b1c2c9802b11e1164e29685090292052c46e8555101219f444a83050dd113e635b8cbd09f24964188872f0aaa2024182874f09c6385c0e089388a2b04dc84a448d81b6317c544411b891a33f408d44b98a7a0f7a246c6990062046c25c86d500de19d433e869d1026206440a86eb0a2a42ec24687c91732)))) (q (q (ReplayFast.packedGroup 6 0x199c74d93810c6e00ec22592ff0b6e10cc03590b11ab21c7c32586ca80d71b0403580891bfe03640d182d880d701ac8ef84db024101ae03e87071fea0cfa01dc637007601ac2d982bf09ad01ae35b803b1c964e046af8c870d8219ac333865f0cd218dc29d8433085a2b1c9a8806b05ba469c8e5812080d71adc725871100d612d40d282bb0e521c7c08282e302421d4c39383fd1a1607cc815403b8cce3a6c36093810c6e00ec16d8ced08be069462c807d234e0e8c2748cfa807718dc2d984d7007602b49c090b10c6e16cc26a86c1054a133c0f3819d1ab2060c19a90bf07da04a20cecfd321424d4438a871f020a1c44090823709b606a4373837503e20b3201dc0ad270242c401d86c10c6e06741f8820703ca006409442078d824e048588637007602b4152819d07e216cc2678fd303ce428409482070e3d04a6335865f0d6e35643c283350c0e006c2bb812919f5081e9a887150dce0a1c38883750ee1079e26f8019024106762d984cf033a1b720f2c1e70e15067617f819c807718dc2d980eb007600d48ef84ce807718dc2d984d504b6199c74d93810d82273c35790b1043a00ec1f883bd1b6609ea01dc5b32162087407580d701d213546af86b7099e12842bf803b188e07949a887150e3e1b9c38583d122a107966ac86072596006c5f2403b9abe42c435b81e50cd2081c1e283390076409c6ac403b9abe321c01d93510e2a1c7c384828705c243c210ec3f7096a07fc0fe807d0816087c10e86be846308c446246bf8cbe01f4205866b0d7e0d7c00d827b0c0e2f9235fc18703060cbc24b8ba6843f07fc03e84a1189e1b041f6821f030600ec9a887150e3e1b9c390810506ea20948e846af8b6618dc26b45e38d6e42d47fd45bda70621b482e4299803e27e41d5829910c914ee2de86bf0ce51306094840f16190bee310862b174906be55682fa817702ec0d74323836e378a17ec31f0646274a13dc27b0046130435b8035006e14ec2f185771b2225d42e882fd00f9178e01184c1024114ee13d8023098200d401b8d0500fa3f4c17ec8a30e4109ee01184c1006e09ec17e876302410bf619f86c10d7a1adc01a80370e2204844ba8e052332317c373807d0e2a3fec0ce8b010dfe0bcc1f8837502de2bbc19e870884f709ec6c8812084f709ec17e812089831adc6ac808901b6402412c44a98d22438a238c6bb23e221e21d2d12f26ca093c2f792b286ab1a44357429d8b2218043488b2b19fe03b417e8fc71fb90a56127811a83f7007c45b418f907e2102095c06f26f501c6310806f195500768d48c2e800f14cc0fd8ccb000e0074104812b0f4e18149c786c30d8a142429d8b51086e201c6d98d71031e01c411e872e831f2a4c6d586770d761dcc08e89ed07d220b44e183308257332c0fd8533000e007427a86710cda19a4331812b0982044c396818f1172060c6d58113100e0a5412782d305ea36242548826852b04745d385fb0c520cbc3f484170f5625da0c7c36b031d0936236899e8257332c5d3824d1172060c00382610a66332c0fd8663052a1b1c36286ad0a1217bc20b882709a635cc250812b1b5633241ad42958a6619c4334866316a2044c3968aff108d09360fd8ccb0a6619c4334866306d60ddc5d386c506aa2d44089872d117507ee6658533000e007427b86710cda19a433181fb06d60ddc13886c506aa063c0c88261080200ac6298113049a0a720fdcccb0a66007427a84f70ce219b41d28471073223c40fd81ab052a03b41e582971632232c336866308aa18142f142959152362414a8b0488e30e9466584f50ce219b40158113183e362437c83cb0d8a1e9c23888cb9996209e4728ba68c87233450a43a5803a332c2998643174e13d433887a70d8a142421b88672332209c65a8ccd11960e9401546439996190c33886690cc6473c8cc8c5f09a60d6411748b98a6613dc1aa8b02908f060c130828b0255190e66588e48257211c23e84691a89037633886630255001e00e853309ea198c33683510c022cac27b86710cd21ab428486c3000e445a00ec6710cd2198c070801d06a21cb49c9401d81c2037c06e80d30cd2198c00e8e250d9e14ac358863f1bd20dac45c401d803a00bc321907924a21b1c36287a715563fa24ecc10d18ad218e3c987730f02218a4e7c25d04b600e24cfc00500f5266e1718e14814308cc050937293331b14361831122b2220416d499180c601740a649878cfa483a4bfc02b053d05ae8e7816a92fb35942a28d3092f7007c0a949738c6a3ada4b7c6d30965258e33c8c7492c30524969495f8a52334a4acc81f1dbe1da24abc5d11fa925468978030929314cc94886630d65207e25b881e870f0e1c6814939a102419c28b939f01790b2616483108b33271c1828a0e849b00dc2cc824d235e3622497c0ed2361240635b83c500fa12843738447007523fe17a8c5505a523c69739114853b0a740d5921a8a0b219c28248df8d2625fa194c3291fc1237621d93628ddb1bb419b44fb89f613f424b48d9803e36ea357c6010d5d233618289cc91871654436908680e301c44c348ab852e0a8213ec595029219220afc2db00e301c416e40a98c1e4bbc13e863725fa21b401c814302be088c0548bb8885f140421789228db730e40c5427d8c1e4bbc1ce863704ba44142dc827d00ba198436d814c9143) (ReplayFast.packedGroup 6 0x3c3c24b8069036d07d62458d4b26de1bec3e2856b103e3c4464085d11e2d06de103829b1e1a02942308f13036e3c3c2458d4b03ea4dba0dbc29b1e1a11841038f13088a30ac24b87a90f96148c2ba81b68537029423082071e26000421884fd0922120c6a58f0f050e371490285d8850f143410d81f58dee1f2c0bcc56b0a4502961038f13014a3c3c24e817902ce3acc72785750a2228e2052c20703ea0d4435980a5254107d60a4814302963c544398207026e00040fa8823086a23842ec84ab1ae2127c280842900de42ec3fb816716962b6c9368b2883eb052478a82071e26029424f81791d6615d41438fd303ea1342143c7a309561fdc5eb8bd1003e0e52052c1491e2a081c000843109fa109c63b84851b8a02942308d4b04361bec3e286f70f9603e44398c091e2633046bc856b0a4e13ac1ca8645098a2ce45c38aea840f14c414384b5040d0a1e27f8f0d050e05fc6a5804326de1bcc3cc9153083a3c3c1fd87511e210a1e23b817f1a95081e27f8f0d040e3c3c0bf87511a963c44124c477008608769b784b707f64532103c4ff1e1a000423183f9029205fc2ec8d4b1b8a010c9b784c3229907c65f2840f1b5506de0bc8eb282173dbc9f540a5a74a3c5a051c2f309b61ec2036c2a50619011e0b88e4e807b130c41d400180da37140838d4b00ce042c780803d1d6607b42b78001008e03c406b80a51dfe028c152918f06121bc437b8f0b0e820e1c10a8e93060620a2052c06703da3734867918e814701b46e281071a96019c0858f01007a3acc0f6856f000219bc332867101e20364124829b07160e147498f0b011e414a036c03d1d6607b42b7804701e2028c27587c30e82084c0368e0f007a3acc06b821c8147130c0f88f0c80db00f4759856f008e03c402281bf040e3c340f887cf014500f600080db01ae036443581111b8a3c041438e0f036e1cac01e82a5055201b477f8e9303e6092414d81bb02322de201ec1b70e02035c06c80db10d637140868d4b007a03c42ee82bd014a3c3478882b1896a43f20dbc0d701b2036c4358dc5021a06dc6a542878bbe3a4c0f9800101ae036406d886b1b8a02340868d4b007a0444780804727ba0b941708f0b06a63bfa103c4c30f9e3092053c5110e7902066d08e9280db000433786650ce2036415282a907163bfa034c51102ce393a000c00109ca035c06c80db0ade3acc4358dc502223c0403482a5055a0aa476e8eff05f23c5a034c0d701b2036c2b78eb310d637140868d4b008e4102000c0011e1e01a46e2806d1d66043404082b11e2102060868d4b007a011c5a980db096a130c053406d811a01b402380f101b6020409787bd057d029e87e8f0c81033c5c02382871a96043c78082e505c23c2c77f82e30f821efc8518d0d216e020478883fd09764c9c68585171d26393c1c48d92810303c406c82071bf23b7411e8c8f1c0a0a941c48081014d081e25a84c3040d0b8e02380f101b60afe27584b5097612bc78842879e2e011c07881b70f8213ac25a84bb09863c44103d0731e1906de02390cf043501a60008f0f00d23c5c78881091d6607b40858f01020e352c1038eff05c206dc37242079e22041c6a580d9040e0a1c15f8c8e850f352c1b98edc840f1bc483381b7203d01a602380f100d21bc437d90670f8a081c27583f7096a438478b4069808e03c406d806909d612d425742079e2e041c6a59091036f170420a406982123acc0838d4b008e03c43e090a3050e042c78081071a96036c1708f171dfe01a42568d2d006e0fdc1618e05212217043094069820e352c26582e2800300040348fd31e2102060db8e9280d3011c03487c10f7e433c68690b701023c04085810f040e3712040c04705ca0b847858eff067e37141ba8f0d043602046a543758ed230942a281b30b8e3a4a19fc047020e366c6a542e3a6de3c32034c04701e213ac25d84b71b8a3c3408582e31e0100060008dc5020e042c0848d4b1e020cfc32580691e2e3c54788802d103e3c3219fcd4b1d66011c078828780ce1f043de90cf025e000c03d40698c963c5c9a98f148003011c078808d0002393c03481f720320a1a17fc4b5097612ac7884001808e036c06c80d300023acc08693d71a963c0401e8b5309863c34171c64b1e2e00b478a42b19a9600f402384bb16a50006046804701b20ac409780670002352c0878f0105c63c4418682a5055a0aa476e8c8f1dfd0b8e0338d4b010e1d42158c04701e20a1e37887bd09d6130c25d8f0d1e221d44242934d1a95011e06d8461008e3c4c23984691e1a3074787404781b6011c1588f1508ea0a1a158c04708c2255c78b428798f63c3213dc1bf187a4c32023c46111163c3c231846b1e1a011c78a423782ea393a023c10d1d6607b402341f181b612d425d90fd1e21011e02b81071b8a0434759810f1e02011c788840502fe05d47078e4f022e07c4380821fa11a02f20f8c1f107ba16cc76e404780da041c6e284bb021a3acc0878f0101e2087c76e80471bf20ab438187450e8215bc1818214843f16cc2998610843b06cc0db85fd1d25081e10d8d4a83e3110c27f84b51846383a0f3c67719a1079605a938a834b1a34495419d8d720de430a87810ca606720d1c2b120ea1d720cec8390d9904a60f082851921048634992b6815b17942f484dd235d01ae34886ac8077)) (q (ReplayFast.packedGroup 6 0x1ef47498939213a393a039c07309b63c5a039c0471d66040c00081ed0ade01b410981b30172008c256406d807a3c34005873f219e4dbc6a5806d27ee3c3a036c03d1e1a1cfc867936f1a96428c0fa8c2a80c700f4786846108c61d44787404780da002c023800b00e600f478680631a964dbc3789081017901ce0348e0f022e011a031c185001500f600580691c1e018c6e282911e1e00f407c81bf1d6606146a5888b133e1bc40b889391c9d018e00585310002132c811805d0172330420283e300e601a470780631a9600fc0d9800b05223c3c04d846d01fe01ec37886f320ce40ec09e8115002a045c08c80392122393c74992ef0b8208040b186a512ca02a436a406380ba0004005848f0111002e0408dc501e6002c78684cb0955002e06181b300c6002c74981f300d2383c08c8f131a121c4c84093291c9e1b6406040f38102371403180511e2601a470780011e1e143407980b9096a132c7868c2b26e24c92079cf131e1e143403180691c1e002c7498119010237140d982071e1a132c0ae856b143e124478a90730b86179c94c8be880c7128403140c182da3aca036cfd31e1d002e0408dc51e2612840348e0f0ad6030406181d11d6607b4079810304261cfc84687af2652393c100800b1e1a132c0ae806d0959002e081856b03da084c39f87af0e2e1cec04d84a100d2383c00084731a12002c006806d057e04ba061c0811b8a1284031806924461e8a060c0811b8a128403180511e2615ac04d80691c1e00040d987a3096a132c786804d08e6030427587c1214642343cd87af22264ca420e84230a4e3c3c72783f706e2136463184bd113e0efa060cf13010237140d984a100c61e8c2658f0d08e601a4707804d096a43ac2b581970186030408181051d663c040b682bb2162393c77f8edd0a1e08d43c484f10971018e6a580ff00c503ce2b683f7080a102c7868f0f08ca1c3a040c08101463aca040c4a101023f4c07941b780024ef2079cf131e1e11a40794157a6523f1488940f39e1e3c4c0348e0f007a03e40e2816d1c9e15ac288811703ee24e40ab87bd0f8e13ac29285f50371028e0348e0f012f06fc01e40819a9603cc031cf131e2201a47078d4b007e11f42b5807b0de21bdc37d90670f961f1427584b500da018c786911309563c3a036c56b1e221364787850d0a45018e789856b1a9611f40348e0f007e01ec37d87c5056213aa022cd4b1e2611f40348e0f007e01ec37890812652393c02287d920ce15ac0318f0f093a14342f78449089a15841ff81f91091018e0db82bc808b01a470781fd04020204759403d807a0934031806d1a960114780863d054a0aa2022c06d007a08dc152804508c2222c20191d51f8d01160368d4b00d2383c10d81191d26025c08b8e4f008a000417084bb1e220a1c75980a31e2d01b601e824d00c601a4707821b022e393c08c8e930402011400087651e2a02240b68461091e3acc78985750c963c5c780824505e63c440368312849b02740008edd049a0a9415582ad1fa23c02126c0691c1e011401e824d00ae086c08b8e4f000202240b6848f1d663c4c2ba81ed18b9093614782ff046f352c0348e0f0436045c72781191d2600f404e881d08c2222c23e84031e26116c7e38ce902e21a548ea892f0b9e0e840f1421b80d2383c02282371e2609340ae82e31a96142c10d42a9855245d477f42ff854a0274000828f1fa20aaa171c03d00024ef411b8f13049a05740348e0f008a3c3c09e87190f9a14340bc415d88d20574787424d81f201a470780451e2212ec8bc423781f201a47078045046e352c1268f111062343a126c2371a9600f407c80691c1e011404e82911e1e142c126423781f201a470781851d6605d4727856f008a162201ec0691c1e01147868c43184a352c3808717007a11cc7898237027900f67868069007a383a11bc0691c1e045c11b403d984a1c0438b80f91a12005401e429189021d42147cd4b1dba4a8c780428780d2383c0df856f05c5081e889927f1a1107d62868517046e3c4a0dbc8730002192c78082911e2d02969b7915b103d01a6052820700d2393c0b2c1650af501a60348f0d040e3c4c00081f508c211e40db41f583ea3a4c1038f13014a158c28793f50c2d07d62ef82070af60292034c1f51e1e081c789846900d2352c07f8287038e1f02143c2071e2611a418682871b8901a678782071e2611a4052856300d2287c291849108621f1c78a9067264e113478890730b8507d61038f13051e352c24281671c9e143c0fa8a1e851f0a3c6e282ff040e3c4c23e821b0df61f1407980a50ac613aa147c2071e260cfc6a580ff08fa0a3c186433f80c200042428088861b052400085d9040e3c4c052856301fe11f417c430988c212146a580ff051e0be625a84ea85c703cc10d86f70e821e5a170c21b01e630fa15fc2df01dd0af62418f148537040c147c8a50f81071e4528d4a836f0a3c6a540a5826e081c78980a5036e393c0fa829b1a9603fc15e814903262b544c682090a1e148c3e387cb21021bdc673821b26be1cd40e342bd840e15ac789429b814a000414741f5800211cc23e8f0d1a96018404441b7840e3c4c0db847d02ce352a0dbc2071e2602940db8f0f0ad605243a88f111762427499741b7840e3c4c23480a50a1a287a052c2071e26029414d8f0d03ea) (q (ReplayFast.packedGroup 6 0x1a042b18305007e26f420b85a1008e2a0c704802b1381011e31483de807f2d841ad4017802e002401e804513ba22dc4e34017801218a401e80450be50056296828a801300f40228aed04c20c44321804700ce1844004801506de0ce400b8eab02f605bc0c18e0b1c8e350401f86810a3a144434e8ee91036120c3c983d717162e5201fc03f08c205642ea86f700fd005e01e80450012190c4e1806507ad0056321826106223b8c75d89c307ae1e343c7876d102a1a7432a8681002a04dc1998ae0802b09847718519002a0a2c81f8a93245a1f2200ac261044a01ca004c0670c22118430585c1008e190c022803d04c20c44004804f00d20dbc0368d4100f24fe437886f320ce418c3cc80151c8e0d340b4834b1db6382c77282eb04e6005c72b8ee709064244774401588c24fe437987990de2420488c90af002a3ba424184211dcd01e6021803f1dce382c24181691dd2029c723406d80da273412989e280db118403482090b821464036818d069a0d2c04080fb27f209bc37b8f030e8207ac28c826100f1020628c82611a92355411981eb05d609cc3a5874100f3415c0d9807399a60a4a036c10308c201a40b485c100da01cc6928d57215e14449f440738b824fe413786f1210201cc2e98f37215e3982039ce4d215e3c12036c5c10ba2175c6ae826f1e1101a62e082611dc6354c07d826f0002174c797404f8412146419c836f032a04dc06a89e28013019c30884610c16170432182610622124424580691dc63c9c794804f024e00241fc8dd50f4a306420c406980ce184424880470a320342033c0470c86011401e83111e5a0dbc03483391e5a09847778519139a278c8bd825300ce356c0be81731c32397c08b80cb0e3a40ec51d868110f2070409e406784120ce4796807701f6019c03c818d1cbe1bc409b81e92102367c0aa8681064246da034c0450622190c01e82611dde270c1eb878f102a1a74340882b1535019e19c834d06963c1c8da8f32808f190c01e804506221a8440d8793008e270c1eb80670c163cb479c836f030205dc0c483391c32397c6ad80cb0baa1bdc84740678c86011418880671e5a3cac298861080cf190c01e80450d42206c3c9804713860f5c188836f0672019c3088f39030205dc0c48e191cbe356c06580fb211a1cfc8bd83df038215cc3d640678d420f0c1d188190dd614c43268929152640fc58c84310a0205a406e40478c86098418887b50a623bb2022c03d019e007c1b783110bf2285432185f9053209847718045101a0984771841b008b18ec2a68a44807b27441888e8504c2487c3da8ee306de01143ed8067008e00f2033ccdd15da1aec7c9880b14361e4c3b08773050a282c741874f056e0cdc19283a3037e0e341cd8946808f011c20d8946808f1534525404594ae274450d818f13d100f618b89b6805b18843168aa880170364179937c800300f4786806700163c4403484bb1b8a017425a802d1d660d8c74980471a9603fc0008545008901a60238d4b00ce11840348e0f007e03fc03d86fb0f8a0004789856b09d500f6033846100d2383c0238d4b007e002c10e8f108003019c23080691c1e011c6a5803f007a00b4759800b1e22024c000848709023c5478680ff26de029425b887307f6459c37885a30f2a3b743b4864b1e023c5c15c84dd03523c2c2ad810a80cf002c78880671e1a011c1248d4a80cf020401e4047807a06dc02380690a11011e01681851d6500f6023802d1d6600f40b6888a808f00b4759803d008e03fc033404780163c440238f0f264e45fc37d802d1d6600f40348e0f13fe019e0b68d4a808f00b4759803d02e23c3c2868f12807b3c3c0168eb31c9e00f40238511030a3c4a023cf0f00163c441fe8e4f008e113c78b85c10aed01361c492d6808f01a470781170f52175405e403d9c9e3c3c0058f1100d2383c6a5803f008e222c01e9326808f393c28b8f0e807b1ea48bf85d50df6031496c402d81463714023802d00ce2dfa016c56f0206002c78881ed012601a4707802d2092304484681b3036a3a4c84e8e4f00da3c5a016c04d1e1a011c0168e4f007a01cc040c4131e2d01ce7878081111611a4039408180163c441fe90cf2146040c0348e0f089207d44ff8d4a807b15bc08181ed00d2383c39f803d042500b616f856f020607b4000802d1e023c5c036908d0e7e1c6a036c0691c1e045c0268f0d008e01b2016c02d1e2d01b605e84131e1d00b60348e0f022e0134786856f020607b432583031e2a0854016873f043e3c3a026c047014637142b7800b1e2202945bf40478ade040c0058f1100d2383c23080471e1a01341fd84b707c9011e0238f0f08c2028c6e2856f03da01a47078001090a352c03683090101011e23080a31b8a15bc08181ed00163c4400083fd01363c3404b8f130a1a11243d490a30e821f0402390568137002c78883fd0ade040c25b80a509d6352c3e081f52146112204bc461014637142b7810303da000424781c70e7e1f040238212810306cc63b407382ea3c4a036c03f27f2434470640638f421c62023c1b305f231da01ec1b3036a4274749400b80d2383c0238eb30016025c6e2400b80e6011c759856f007a3c3c08184b50016018c3a884eb09120a6c6a5403d80e600f47868463008e3acc08184b500d2383c03681ed0ade084c27581b3036a) (ReplayFast.packedGroup 6 0x27604e86d10d6a181c51080e70296401c45d409d829603ec20b813d013a36ac3718ea70fd5052e3688c68827b361c0738382819f08b4368857c818b31644ec83f4813b1b4435881371c21013e33b87e0808f02746c38017813a013c28c806f002e011c04f826d16b1027e5b7883d0089011e04f862121a5005e02780170a3e006c04e85190d32011c5de82fb16de22b2023c04715fa23d40b890ba808f36647f684310ce2011c1004045a52a172421d86350296011204ec09d013f013c0d8409d813a14743108a3e813b0274207851900de27844fb80d526f604dc1278195027a40fc062409d809e1464037809d026e052406789e71fee28fc28e8681013e46dc127831b063e06541498a0718024a541a086311551033e0278774813f147434086ed13c1027628c804f00de084c04e809f049e081c1a481f5153240f204fc09d0426278428c804f00de03e40628cd30692468c0fa409d8426278428c809d013e013c037819503fa093c0f580f924ce097412d8399019e0d243128bc10abe2f1a109c5210a3a287c650851d0a42287c81f804f00de081c1278212840f40fc04e8519009e01bc149802b0a1237f420b84370b5a081c45586410b3d0276027806f013a0854290851d143e40fc149824f1942084e10d80f90426468c901421b93ce468c5704215813a013c03789e1140e07ac149824f01f21edc3b9881b0d3a1a0413641eb809e14640378cd30a1217241a48417207a07d204ec5190a12105c027806f03fa027410a8a9319a60d24545903d0a4207aa10ac06f002e190451d409d83fa146464f84f70a12105c027806f0cea2c3c1d08b51013a081c3ee80170c821ee45f88bdf157e2f0a103c04f00de081c28e80c4840f081c109cbf10c5e2f12103d03d240507f628c8c9f0a12013c037819519fa10ec1278ad101f228641d0907d03ed07ae027836903d62f9a0fbc4f709ea273c0ca41eb9b52005a09eca230a4207d204fcce10776027c0158bbb05764cd204fc367013d033e31b8435037a1412027c1eb009e146494c404f819e0dc42ce81eb0a3201bc34c867503ee1a0428f869d102620443f2813d03fa013c0ac9195082e0c6c12782930402157c4c542018a0213dc33486630a1203041f9912b1fa6473c02c84950812182a0fec06f146e215c4c992951632257c0608327026e0d044f38cb912f104f628f851900de153409e8a37176a4a544af8fed018204dc338834113ce32e45b2413d8a9a01bc340869d10261fcc945828506e201bc340869d10261f948ca824f0526146402784170a12147c09e80c110be2b4a09ec5190d02013c20b850900de1a7440987e5232a093c28084f50cea20440ac831b0b0e20643f786390682135458c82a103fa04f457341fd9c1228120fbc0cf0a3201bc0fb85871276154c2a68bbf0cfa4a54027869d082e204c40885010a1219c456e88b71c122a5c1a08b5c819f07ac06781fd1346269c2a58047129507f62a9854d177e011c5ef40cf83fa07ac28f82010a9a379c02389111226033a100c55f135a011c6f341fd83d628dc0fb851f03fa153402389b883fb2ed45fd891902e214da0fbc9a90a9a2f8a0fad209144507ce8868a0683d715940f581f30a3207d447781f71b56065412d886d193d07de0fa867d255620020fac1f30aca01bc9c080b50c7207d41b484d7130e2faa0f9c06f1d0e159459e81f30056281c03787e5229e07dc28f81f5174e33f484984171b7d07de5ee8beb0a820dfc4f041f58a3e4a245d341f38aca07ae9188263134a153428f890d1212033a0f2c7b7140d071e09b8168838b279c037919483871d7c28141b9803e1a720dbc683102a06d6037869c833b188c0d84195a08a00c2067c62100de19f403881b118fe36ec1728553019d063e1278137121600c20afc6c302be375a0bbcc4b11fd05c621a88c282d34e545cf415da72a208a0acc62312a905566fe8b30827b1a142c5404180823352097ca7d061504a61a38af0824f18b464e41198b2a192208ac3671eb5042e33c81038f9220cc86240fb8da24c1207cc67508e103ce3118b7a80771af401d40dd8f6e384c127858312a1033e08282308197007c88e406587620192062c6291b51030e061863104aa0c1415b8679018a0cdc0df81c5252503163b9876d0d761e340e1874e8187095431886790eba1d842528fe30f220cdc3a781c10d75030621885290dea42f4841857a817b1b8c3f287ff0fc63e1c3148ff31a464ce432640a98bea32aa053c6b70736437c015406b8c0201aa052c51704f5028e75083231d89026e31381b0812f0c9457b40818aa618cc3eb407f8b863d7a03cc9d3137e09544fc4073a43e3bda036c63903c901a61cb900880cf4d9421d939502890196144819d2035013e0378fb6808f172421d86350a5a052c94a8b6f008b135c05b9189099d00fe1d080b50252216a01ec67f0fbe172a00bc06f0f39005624190068013005400b803d008a002445b803f0c52011c32985a70fca1ffc80940478c522daa01fc30513ad005e00a80090c5200f4022923f1379005600a803d1386005c1828009008a011c40987e5007e105c864835a807f270c00b8305007a0114004803f051618a44de8509026e2ecc7fb854d12c218ea023c69d0d02271a00ac015007f270c00b83050012011401e8563138e1c9441088131022))))) (q (q (q (ReplayFast.packedGroup 6 0x3d5c1fd84b70d42107c40c879f0f421bac81886fb04d6193207dc6031ebd03d60698dac81e33d2c2338f52819310f4433407d84ce01f2063c18112d902c6436842f0a05029630582150c19028e2ac925281332fe49258b92812306e4409876d0f6e281c2728b56811f17e42a7408d827a22ba041d28313910126018843f12a62542006c62d041e0032011cd591bc6008c06b80db021e0434796808d010602440bf8167011e3b147348f5b0aea378c02481b30bfa028a024c1e918ba012460e8f4a8123008c041810d1d8a043c6ac8de31f9a3884048810107721c0438b80991a9a39a204ccde31c420ee4381874102ea3d6c0f69056811b3d4c0468f5b012711a4510408d8046043476280f11ab2378c0ba817f1cd2023471040919e5a378c047c2a5055a3c7c8ba8ef6811b07a42b780a48047000c6ac8de301120a346d680531dee3d2c71080231ea6023c380873f011a3d6c0ba81851cd2390c7628101022e145c07a83dd077208446808f2d054a0f3c16f830e811b0fe423281570e4639a40b68ec480470224011808d1f8d023e851908d22263d6c0ba82c71cd1023626e8f5e811707ac30c406385ee0264443934e80c325cc018404d8d2649ea007c137007d00369bf928c8007003440980b10006003c1e7801b0116023c048804d124e032c40987330eb61db48a78cbf118e1adc1928061024a224c9c089e710aa32149c18921120621b40b88cf30342238c2fb888280c3000c02688f3001e0f3c00d80cb102a19d43159307122d0136001800f079e013400d400f8006003c0da867d0005003e00780611026031c001824b124e024c40980c71026018c046939701f50236399808f011a1ae431580c910aa073409b816911e503ee40a80030cea248427280c918762152064d38111e5031e3f98ca28127204c3f980930122186c001824b10261db43ad808d012222d449388930c5a279c83f818f056902c63f98c8d1109018e10f821c80c30184026c0030126024464580ca801f024c048800f10261fcc063401190da33ca007c003001e007c34e868111a1003e00d8002801b000c037911c8007000c07d88688007000c42e8011001a0824107887b181e02c2006c30500224924047808d01221ccc3ad81cb0d720aca001c00d046a02c43678011011e024c04880630ff61e040308003001e1534026400f81f6023c049809111a6244c65f8e391182154c3a388ea8007004405886cf00c61fe403087bb0ff61e0439c87f1001e087407d808f012203244698cbf0006230447583990965032600880630ff21f4c03087ed011e024c2a685470ca2188480040638126024430d8061922e157c4814011801e213c2af884c801b00340078559109d00362a8800d190a1ce42ac889b0cf21aec3108916801b03ec03040038c4200440068003011e024c04680910aa6131c6638e39039a138c2108063027d02c6007821a809b18843e8400f801e2474007855f120d003e07d8c13001e00ac02640618aba2342026c00f009a22442ae888c809b0134503855d117d0136007804d00c2023c048837d229e1e343bf87f1094a1e0406480b1024b0234048812711ad032604980910ad20f54063c61b11ad02c604980910c4e187432786ba80c3003c11f855d009b023c046809111aa281c1098890801f024c030808d046e37c411b808d01260184026814f12e237940588d931b4e08fc28b8deb001e023404980910ef6373a007c08d0126003c00680c7019217042f08dc7067a314413940b1809a08dc030808d012603b40a78d931b4e43946f280b109ba08b46f540b1812602346f84061809a02c426d8061034d02c602682370162069c6ca81e1011a02444b88dcb046210e48ac8124846302440468d951b26368c2558c07045b145c11f41259ff200d4092914919be12b20f0c0e9054d069e04682370122374a058c04d239601861168237011e02346db404d846e0134030823101d6477c202918680c308dc02683a100c22d040f0808f011a05ec6d74061809a08dc03083890872091486d40618e1a069c11b804d0742319c1ac918719b202c4030815e84630d64269404d846e024c0468233009a0dac6ef404d8466024c04682370122373c14b814f009a379411888d5075622ca119c6b704650916046809106d6372211fc8d1075222fa11bc0b5046208d6486855f11f908ce119823189ca08c2119c08f0126024446a89210c361fec3f88781106e32fc8628a0711661a4c192877684631564475422da16a44047fc421f8126023404886b7190e08b4620821f189908b6643904f0d6e02d487c822d009a0a8c03e80ed095d08b664390210122200c6384213824e1d643bc8cbe81f7084c07d8888843f44042f1421d9abe321a10dc859011e024c48e854d043a1f4c10d8546843b24b404980910ff2186a10dc4ef120d084e10982070ab2247210ac52f00d1084e49282078a6601a2100c59d0d3200220fec40f03f607f42b389e083fb0d9420741f383e627820facca705a907ae8c082dc835b3de425d8df2829700e444c9368819f033c01c413d8e1a00aa02bc50900ae31ba073c23b0ecd033e11f823d150a3f5a062c68b0d1e27ea04ec7e7200e11fa034c36d00d22774034855d019e2782034c0fb00d23fac4f9855d13ed01a60a586d10d6a3fac04e8c5913b2031462b80690359) (ReplayFast.packedGroup 6 0xc0c34381108023016c0268099153e243c5fc89df0cf20c9435b809707462fdc31080c317ea04bc00840c38d0a09a4377409993be19e402d804d01020c942a8820f018603740f983a3075e0eb488a8e3b032e0a1404b891b17fe188481c81c9013216342c7813b02720c1c0804097864a38ec14b9115213a18dc6fe83990d6e1a4c04b835f0252445c6798d19026623e20f9c2171c010376107855101ba0f5c3c68be11549037604080828187272410785510cf20c94522862903ce20b43f683a3222a38ec84e828525162ffc349808f86d60d7a026c081009a2ba44f08ac9001a19dc572835102d1013613480810cf2030c31687c90ffe023c02680dd171a2e3c303816989ce288206ec5ef1c0d030e5c9800d17f1023e04080c31421016e06588151026020434c801f0cea1b5402d808f01ba086c0b489831506030c4d9416994ea1d0c55040dd81021a6406588130daa016c33a80dd023f29d45f08bfa81bb1d1c6b8408f92b626b445b808f0e8e253202dc0810d321b5435b805b01ab0e64845405b80b6047c54f405b8196206c3c9808101aa26044d58ab100b5035606a80cb102619d4316937e81ab032c40c86eb003e381c5c6408181aa081c6888a4b0196204c40888150cfa1db43f98f87042605a44ef8d8713562a7c0fd808117e62f1c316843b0cb603745038325072e11bc5328bf682d3361c152821301aa081c52580cb10321bac409876d102a34441e789ab121213cc5e388d903f2087450381f3076604dc0b48bf301f6404a10ec2131356081c68880d51496032c40a84f3178e18e41ce8819003e33845fb82850ffa214c5fa804317e5086e53181fd15c9084e06a82071496032c4098d1104264dfc10bc55d0c422f8a109c55d134507be09b83c681ab081c06a8a4a83d3138c51040d5842607a40f2867d00de085c9ca8169087600ec9c1886d026e140428c8c950c4207bc06a8b36842f0a4c12788790c562b5c9bd8b20842b097412d86371f9235442df421383d20794109889701520e9a109c169007604dc037895d01aa212a108c62d0c562a3a0f4c1e51b0e01bc0f4818f03df27840f6c55d15b907a633e8969166629b43168c7e83cb0dc452240c18182257a0f0c473144107361d4882c809b14cc02641cba562218c41c41b98ea213420dac40f019629d4409418fa6f6063c06a41ad9f5e08241d4869e80cf183c03341a78fea20d48f1928a80e7098403941a3886213420d0c0430c1d067e31580f883173e0c7c08aca830b14343824027835e009c51e417583fe436a095c1e513c103be1cc8c1f022607bc11788f107820e3a063c50725ba2c72054c31d0d0604ac127803100de067c485403d8be216143148339007a02a487b88d91336436408280ee816f01bc0238ed71c6643540d682171be50186063832e80b718b42c940438d2a018402182a5068a1a6402d8635016e032c409876d027e16444a8824f066e04dc2e4805b80c216444a8824f00860a9409f801f245618b46f380f88087018435b85910d2a0c9433980431bfa04bc43640438b222544127813f003e010c02d845d2176053e40480f880b7010c030813f0b222544127801f029e00ac6b840438086018435b85910d2a0c9433989510c6a10ec02d40b7a1ea117436a405b8d6e1a5426b805b04be09dc246922b016d053e85d80f8825f096c455403b80764e5a030c13f0b22032c409876d12a2093c0978061066e04dc2e480cb10261db412787b7003e29dc0a74061827e032c409876d0b22254412787b7025e018400f9395119222f44228047159901862c8895104b604bc127813f0196204c3b6886d00c200ec06588130eda1edc36f8a1d02af007c07c412f8086055c9c0859112a204fc06588130eda093c3db812e82db356436585b304f901862c886950e6e0184339412f825e038a0abc157272a04fc06588130eda16444a8824f02ae10ec8028c7d00c210fc01c8d1704ee10ec34a85910a0e19a40b58fda82af011c021813f0196204c3b6859112a2093c3db8a77191204bc78e40618ce20c6c8548506808704fc2c880cb10261db400f83352622187c0218cfd00c2093c3db814f8dbe03e2021d3110d8e164421a909900c2010c3018695064a49e446d880f0bca33f48cc875e827f277c2af89dc824f157c2cc412585a2096205ec63525c9000e00180bc8083000c0204111800616aa080c00320c103ee001901c81df000c70f40e38822281a021c8b10b22180c21a93430b6e1b0c1aa8043003e21cc07182790032040422a85e101f604441ab83bd01de45b4114818a82231b1c36183db07de46fc08891dc8203180c2c8834e81f73a141648f2e81c7180c2c884350086038c2db86c306aa4d0c458824f003e1a5489485e508aa43a431f82f107b63a1452e89e913a2068c50540e38b22180c21a85b70d8e4d0c34a840101c60d5c89485e508aa43a2071c5910c0610d4458869526860c941b0827704be14c4289404391621644301804325e6006407140438c06010c19a84ab1eae164407d84810b6e3d2c36184b706aa28d207dc4350c063eec02180fb066a12ac7ab85e108a6115434a926b1e96127c25b805511ee227c874835c8087010c2c8860325e610d41a740438c0603ec2c8833508aa114c2f08001008e11842ce83391eb6120424485b71e9635a430f84ad0086)) (q (ReplayFast.packedGroup 6 0x424c2f684d6809714c42189093008a140494a903f0c72012c2678a6723be05f40b380ed01d60d0c81f84310a621ba494a85010ce20d0405283c8809710c4298863909aa2c6428086710cda19a4331827702d6133a016c0610092012c3a68055005a00fc00d806f079e356412f900b01120e7484480db00da05f40c485c90a0a12bc2d980b680db015443380230b6602c40bf850680c32c6c024804b00aa00b401f8a21006e096c2ff808901b6477c7ed8130808b2dbc022404b807e012c01685c9087628847ed875100c1012e023804a80bf28b42518a5080971384016c06f007e012402f8047005a006c34c82150cfa096c437839f049e088c0a48bbb23924b746378119139e05b4196911b0b5e1a5c025924720d6104202fc01b073e00b4024803f1502088c0a4802b00be197463e80ba805b00fc024824f144220f49ca843b028a4e040a8802b005a27841d28a06805b00b429083df0a920032016c18b0a4200b2024c03f00622d7c5b888dc807f006c6c3824b1b5500f6125806f0526093c9bd8b3f1ba2066407c400d807a00346098e88807b29243108049007e292c00693810062097412d803d074218dc0de801b019620447c388130fe601b41928ce50086291a01fca45149619f401e803f0036032c40987f300de020c042825715ad021601f89e68107292c33e803d007e012400d80cb10261fcc3f2806f001a03cc4f3403f807a292c00d80cb102619d408f8a49007a292c00d80cb102a003402483a10cfa00fc04186b900de07741838a4500920034525806f03ba0c0433e803d0036032c4088f870d9a0e8c11081f9054a204c3f9923f04a2095c94588e90599020e5c78b91168e0c940d3403f949619f401e800d00920e8400d80cb10261fcc8a7876d00de1edc88681ad049e04dc5c78b91007e095c5be4049807a00240248a4b007a006c06588130eda02143db808f00de020c0ee408f949600f400d80cb10361e4c409875b001a2e445528b6523063dec1cd83250631020e01e80828093292c024800c810b292c01e8ac913ce298c182807081030ea46dd406d801a4e044ef8a4b0062093c06588130eda0cc432a85bf012100f6525803d049601b44e481fb13bd01b6525803d001a292412580cb10261f9400f919500da0a5201eca45007a292c037800d073e0214525806f001a02049598049849e0122040c9e71496020452189c90ace026a01eca45149601bc88e8815010200341cf86750cae1f5c01e80858da6089c27c8a48807b0034015803c8103292c00693810c6e00c4127806f010a4acc0408a2b09ca290a042ca4b00de44744088f870cfa00344f38ad709ca0774366864713c102061cf86d3044e021427c923280d70c041d1822080b744744088f870cfa1b3403883b7076a03ea01ec567140d005e1cf89e700de00ac36984f8801b005c525800d1f0a00f44fa404d87561db43c68cc2807b277c01e804d0216431402683ab13be20cc41c876d0f2641fc1ea81c1127901360408a10807b00f402686290c5a2a82026c00d007a013429c8f850d9e020403580830c5a29b453f81a51545013600b862d154d00f600b800d007a1b3c3108bfe807b00f430f8c9a807b02045088017007a2d9c00b804d14b62ba40e589b0809b005c48f800d0c522ff42c8862b179e3a6c9c185be807b00f4314862117f500f6006853900d6277c5238a05039624f200bc00d009a0dc4065801f1026005c149824f007a225c56b862f12f500f63b687e50bd60cc409b86590b524b4a00bc081009a167434c8009001a14b4040867d009a0dc400f80cb1026005c3f288110cea00f418f81591422032c2aa89ae807b01340068371003e032c4098017107e00f42968b19064e016c502403d911e18e49324017809a0dc444e800d0a5a2c6404b824f007a2b9c150808f052e005c560403d809a00f41b8401781022b2400f80171589025e02683710196204c3f281c4811f0204100404d801a0134572852d013e19f4026806f0d3a204c33a889717c2279a026c00d0cfa01344d68805049e01bc34e88130eda0cdc09b907125a6288421d84e3132d0136006804d011e025c9ca85bc812f023c149824f04b6025c04cc55300de067a04bc00d11da14b4058408f810219d40478293049e025c065801f1026206c40a876d0f260cdc10884f3029e055c70e8b7c812f023c149824f00de08440c78ab501f1023e006852d013d013604086990012079448a800d0a5a013458c83270196206c0408b8f00b6218c5b1405b963200cc010929506820a5c0a5939d038501360f282931bb22f24127862b02ad004603781951fde242a006ca43001a02047d8400d948607b40088a43127a016c10785510cf2003402691c3039a18ac31083a90aaa338c04780971f3a2a9c0e38bce812f01bc5ff408f81022ff4065801a809b083c026861f0c4218ac5b2855d063e0ea40e5876f049e2f7c88b876b1795013633c820f0aa2013202dc20f0aa219e4314804d839a2812008ca43127a00440408a11217221d43c5401193ea24f4040805b009a277c33c80111726260c53f808f07462e4433c80810c421bbc3438b84811f0c940408e3b012e2e441428b8f0c424162008c05b009a0c9404c8bf9153e1a4c0089115213a023a008c09900222fcc4ef83a30c52242433c8269105a1714377820d0416) (q (ReplayFast.packedGroup 6 0x204c3b68931127e0044149824f06620cdc32c813720e2010c49d8a210bee250a008c0091262003c00b801f0d3218d4023843b14424414021893b0a3e093c30781ef102d003e00780091282005c04480cb1026003c33a8be114a9002600b80cb102a003c34c867500360044004802d145e233c006402d819620447c3800f0cfa2954366806b00e10046689801080370044689801b270200ec99683a10c6e00c412e825b049e06f400b80cb10261db440a86750fae00b42dd403b80364e0400b80cb102a007c33a800d119e28340408a028037006c85d8017019620643758815003e19d40069307138a49cc506401b802e1a64023804a8023005c06588130eda003c34c89e1149a006c01d80ab140e04ac1278010807700ec4e5800f149a005c4f08031145a093c319853d02ad00ee43e800f149a005c4f080cb10261db49c08031049e096c12e812b005b0cdc09b806c803721dc00b80cb10223e1c1e7867d14a2006c15286cd00e207e417280fa8037003c526801713c2032c409876d0056281c3db824f002200c200bc017005a006c01d89e1139627dc50383e9076206dc3be92df14a100ee540803e803700b400d80170cea00ec4e989bd13aa0bf403289e6807700fc1f4803b008e026408d403b944201242ff824f230900b600d808f007e00ec10a811a802f006c0078017054a00b40d98d1300b62932016c0170036003c04186b7084a046c01682150079005e00d8017011e00fc1cb86b712de046c85d8091013224c42a981b08133093c04880a9013224ca048c9db015227c2047c00f0105005e00d800f002e020e4f080831499005e00b803f044e1b4c1cb8315023601bc127937b09f227f200bc227002d00b600789e310c200b202dc01b079e023c689887713ee01bc02d8a50811f210c49f802d82e200b2041c0a913ed003e33a800f081e032c40a87830019004e2a5800c801f004c12580cb10261f942fc800f0236093c8ca8a32802717e4314800f00260a4c127923f112e054a009c40f0bf218a40078083019602445ac856310261fcc3f2808f074206cc00990c921ba0fec141409190261fcc0078c0b21ba067429f800c8107023c1cc801b064a032c40a8083001e28ca041c67d034d004e0658813229e1db400f8b5b13ce06b45c1400f881e007c00784170106167455d837a801f023c0078639081e004c26b80b50135004e0479187011e003c1cc840f1bfa024406588130c72004c12785eb026e32b428384d709ee02cc0674013811e18e400786b70732103c1928dfd008e007c2ce869905ba117c059829710ce004c280817f1246288467a8181105e0292041c40f001e023c1cc8dfd0122032c40987e5003e18e435c923f049e027c04180e505ba117c059829710ce02dc280852d246102de1cc863905ba02cc22f80e50d72105c21585a52316160c0aa80891375020e04f8091081e007c35c923f049e023c0078dfd0196206c3c988130fca0c04041809b082e10ac21e85a52316160c05b815514b102de19283991bfa1adc67083931c76080c1d1875f07a6239c5ce409b8c720c941cc84d70576026a041c85b052e461c2158082813f103c06588130fe61ae42c3808f0122007c91f824f0fca432420b8c61001e0c9404f40a58c1203c204fc08f073218e426784a119060a1404dc9ef0726080c3af8506801f06d4048840f0196204c3b6809b229e023c00786b9013e103c06588130fca007c2d284170122204433e8e08813f00342a685871289026e047840f003e032c409809b013e0674504409f801a153449a409b816a1f9431c84d7082e4324504401389aa004a04bd04b156d0246207801f0196204c4f3808f0c72129a047c2010496032c4088f8710261fcc19c83cf0cea023c04885870cfa4a2c36690dd03f208e43ea854300190246100824b06ce0d6c100824b0b3a1a6400f82611dee1844023867a811f08040fe8d130496007c0658813107e24c48fc80898a9a0032042c1052615019e03382611a81019e6ac817d02e6060c1308dc11c16391c0338eaa810710f458e40738c6e0e64192825b052e4794670827480db21b40634067822e347a030c32f092e288202cc1a102b9012e0218066801f1edc886824f001d011e02580470a5e432c331938f0d9e49d4711404b808e10c49288047219613b41a8804b00b209c4134800d023a36ac1c181e70b0a0ba40514059808e4e3c297843102fa127c023938f02fa14bc09b8351009610c4302826914ce187c31c811d12c649b403c4047a07e04dc02c8047009601840368073256a43b403791b680e7012c02c81f100c20034036804b00de063c2ab89f280db016408e406197ca0166218852912be01b402c8595018101664af80470a524a2424985630096118424d83c506de130474e8f3f0036149c3e3908102ca185c7314047a51210c4023852912be0304843912b130a13dc02c40478096018430f863517ca103c023806f13660f7a030cbe5009619f4207867508621354023806f0d36205403089b3207e115c4c2917b0fad01862988044809714c42189093008a012c13085010ce219b43348663207e01840368277054205ac0d182d7246e40543d380d90ebe00248eb829e80db4a540a1892300b225aa030c04b0a6210c4849804500c21b0c1bb8009249e182c1b38073008e0452030c5310862) (ReplayFast.packedGroup 6 0x3f1c083810f00ee00840228c1b096a01b430f86c30d8e18e426480990a06078c331875f025209840e18173014e22541d18067027e056c33c803c80cf098431d80cf00ce065c4a740a7834202cc06f4099808a01b4361802909fa02640be80e50251026603686c3005205f40b6406d81b600dc01480451836041c8ef84d2808b00a408480c701ae041c08780330a021424331813702fa04a40c086c5217a491c0f58a930056038c7fc831f03be0abc7df402b821e041c0f58121014e03040b38243169500a60148037005e0084015811b02120114053929702790116010802f00da00ac01480370236062c0848045017d01b604c860d031100ae0c480990c1a00a40cf806d004200bc01988e10052036c01b809908b2035c0ca800d23be063c015875f0151063e0ac8578831702640c48029005e0084306813b00da067c08e4189813200c2090c037004200bc44c80d701b200cc0cc81c712fe06aa014c099006200a404c860d0876036c01b845900c100a6014800d0066036c01b809908b2018406b8ff921fa02a609280a88053035c06d80370132116408480330242058c0b8856f0051048608480c68133026413b8021006e00bc44f8121013209dc01b80db005e00cc0108787031e036c874409981b600dc7e381890212035c03084fd013102ce2af81c8805317bc0598073011200a20c4c02f006600843c3815301b6036401b819f25aa091c31f818e821300dc06d8fc70212043406d80d90c7e00cc017802100621e1c0c44109821a018408485b3208a08ac41341098212183203dc1f9027e06bc1f4876f00f5042608680610212003c06d80d9006600bc01081530f0e072c6bc90fb0c7e062a0e5c4fd000d05c60a781cb035e28e2080c171238d02de1f58c0d016d03ce080910881bf040407940a58202029201dc10101bd00a601d802880970404025420f82020cea059c0b30051010e080804280fb01f4014403d820200f2007c101001d025e0808096814f029c01440ef820203ba106c1010b31082e0809050840f0404938415f8202057a101c10121b508060808998800f00a408080068243048401441fd853a00a20fdc101125d07e608089ec83ef04048ac4065820201920f9c101136907c6254802883df040448041ed929200a20f3c8df00510796176802883bb040455b41bd820206f20e6c1011329072e0808a28839304042e641c782020f2a0e2c1011339044e080811280eb01d401441c386ee00a20e0c10122bd06de08086e0836b040448241b3879a00a20d8c101161906b60808afa834f040447d419b8202066a0d2c1011385068e0808fa883430404168419f820246a20cecf99005106660808ccc832f04049374195a3fe00a20c7cd890051062e8c6802883133eb40144185a1be00a20c0cc79005105fe080914882f33f3c01441759f7600a20b8c535005105b635a802882d71ab401441658d4e00a20acc6cf0051055e351802882ab1a4c01441538d2200a20a8c52f0051053e08083c4828b180401441438c0a00a209dc101062104e60808a128267040450b41318c0e00a2097c6ab005104ae359802882531ac401441278d5200a200ec101003904961b58028823f315c06d8c1c811f0d44014407b8202283a012c07b1afa023a008c01104c1005e08080290c1a009400b929124a2110453c85b31c4e029a08ec0370237226414b8e3a823314cc01441178a5600a208ad25100510446803840c817702ec604410b999600a2080c207005103ee140827f01d200cc0b140f99cd6143c7ae40f3862206bc2cc803e814b0c440938eee80d30984052806901e50296255806080d300a40348261062217bc05280f91dd635041248ee681f300a454980690c8603e43f489e081f300a4034820f0fd2275a052c02904c20c4405240f39d5a34dc1248eb0814b02946fa893681e3042c53740e58cc219947d940df93ca27ec50b8a531862042a038c02900d23b242e6844700e23d4206ec17d0061033e2b58ed50a8a3a42065c0290d5a1a4401840c7a68200a60168028818707ac02b40c18ce2080c3af8fca817714c427a8867124612fa05bc4f50a0101f610386bd0d22429435b86690c0a1aac280850302fa02dc3a8807d183902de35587490c0a024c39340b392ce024c69d40ab931208ec2da40a992fa022474f85451e9d02962038b49127d027e049809d80e6358a04dc0e31fca491a04cc123031901ee230807a812311848aa408f88c205e2004c4610011022e2318a20811311b4510408388ee2882040c47b144101ce23e8a2080e3146c510406f80422642005c0e9001501b6097807280d70f840ba400b81be002a032c39911e1010607e804080b717ec51040598f661bba025ca0f075627ca024c1851cfa143c7bb4043878a00fc51485570b9900fe79885451d3100f614589c31c0218ea01dcec10d563b3a018c09d144100b62af800c8013002429340298012290200fcea30a8a3da200dc6b7064a19ca00bc2f504fe32dc01440119ab21d34045400f81b61adc0924009801201bc272800f002218842b38b588023011c519400f9442139c004c017001e0024023869900b1002600880170196204c33a8009159e276a004c0090526093c00780170196204c3b688150cea0cdc09b84f3145a21c4892852d03ee003485d91568023003c00480170196)))) (q (q (ReplayFast.packedGroup 6 0xabc03440238002046424880d080132bfc011820702760464047826105163bb400487cb1dd235042868cb08047000400d8165023215e200dc0010036008c08080748047006c047826115fe0a2c09d8207004600a46a081191dda00243e586f701fe0242014c0010232121406840238002006c08c8aff040e023c145813b04c23bb400487af0e7e011c24e8419030605f40b98dc11d56382c72381bf21e5006e00680010232006c8e38074803700040928aff13c2006c0ae92670cf227dc09c8a2d0a96040a00dc2610516029402d91f28033011c08c808a80030464000401587320662008c6c50d860bd405582ef22c6083a000c0a30002008c0ac81290cc614040bc8159000200544ec8c148003063c017808f003202dc26e81cd01da0004008813102da04ac36186c50cca19842dc81f300510046008800104c2006a017c00102aa079c0958011026209842bb801b8ad60a2c77c401980020984008813b0ad60a2c77980891dc50006017804500e215dc0178045008e00bc00081fb03ce02040178155008a01c40f380110256320424584830ad63d646b58f4d00be2562000c001005e01140aa812b0032006c5a59026803700bc0228155025612440504001801a00bc00c815502521b0c35e86c5037a0114038812b026200d402480610096006c5a58161169a0e8c3d985ef0002079c19c91df008e10dc27d80bb175607ac1b1886b12fa0b7c07f8c491b5642cc91d401b82aa0ca40fa90170b3600e400d806e809700bc2138044809300bc0228071016d00d6017815502560114098807102521b1435e86c30032000419c81f70346012464083eb250e00dc01a86d7064a00340a681c11ff2033477c897d05ce03fc62440498602018420b802f02aa04ac022813102521b0c36281bd03ce00646d5804907460d7419380ba809318a4022807103ce1d5409989e5149e02642e2404583ce008a015c03d1b5a00aa017c045005e028c2bb8028808b00bc0228ce900920e648fe838f065602ea017c04519d200bc0e6819f025a053c0318392808b00bc02480a300960e8c0e6819f029e0e6400e8dbd014e064c43f8191008a03cc0e781d70282051c16c82d3029618dc36b404582b205e43a382250262176c02782d3008a093c6ed8c9919ad012e02580a30aed012e7a180f9009500be02480a3005e07dc0fd81a3021e080c4408051005238ec332832b025204ac10081310c310146017804903f607dc05181a304160064028805302ce058c019803507d60154248850480ab01fc0168a3c80a701240238049005e0154095810f00a207dc0fd82cb0406028c0d18881270a014c1c8806680ab00bc05181a303ee080c0fd810f1102199471d8066805f063c017405399d20d8c0ea86da805f004402480730922122c02a81dd014600642808509005e059c0298e27029e15dc04e407380aa01240b686c30d8a0b740838051008e07b405c40558092011c02a816d0d8a4224024808700e608f405d407382da1b1436181ed17a5015602a80490262124413280730d861b140f58107008e045405c40738092124495081288093028c039802302f2183431b804907b1006600c809b05ea027c03b815303e204a407385b480ef006404d809504fe32dc03b933f01f6008408e8f551eba02767a1809d1cd5026e00c809b013f07dc0fd8d968137027c0aa81290d8a1b0c09581e7013602aa04fc1550256079c04f4019815205540f381290256004436186c50032027e81b81430045006616d82d900320bbc81791070286027a054c2f502ee054c0f881290d861b141c080aa814f07fc102819280db07ec03640a382a605d40a1812902b2008a050c1670a11027628881c8813704c401140998ae20042040c02f002214342b58a3880e3050c0ba402f9e52008c3258f531eaa050c2bb4023802201cc04c8081004601c44ec811f005e15d40f48a2c80e301cc00880810046024c0f08f4512ae01c204cc0731ab2004404c81b9012601cc04c801103c23d1204ccdad0117034c0078b1880e701cc00ac015006101ce0ba8011011617440398d6a8117027c00840898a1a0832008c0111eb901b6087874d1ab20802008c08902ea050c2e88f510022066c087806c802302240ba85d11ea2174c000815302521b1436181430bde07c42e08f2b00da33bc6ac80111bc2028477a40898aee3d72041c559147101de13f8281006e346a038cf5d03c23d3200ac07100da005404e8f5080e301c40f080731ac101c67a480831acd01b604980891acd01ae059803c80cf3d0c07c81c880cb053c0cf81cd110e01ac032875701dd009e0a7802680b31f2439880f0809304340ac8179025227641468ca4808b4cb402c403d807a01cc0498d6c807b35bc0448f64805f3b0c0498ec0805700ac7b2808b1ec500ae0f080931ec100a60fc8f42801f003c0064027804e01240e4400f808a0524022813701b600dc0148107007a02f4010802f0066238408480c701ae3f1c00781ab02ce0abc0be81f1248e19e40158067032a052c85d86bb0ee641fc051406781b206840f2807102e100ae0148107007a02f4022817d0212031c09b82af0cc613f4094859503021b1485d802b013501160148107007a02f406d8109018e035c01b8fc70a06076c3af804502d22282022c1d3012636c201ec0db0052042406380d7006e) (q (ReplayFast.packedGroup 5 0x5ac241801f0049000e51d800313e5009600d814f0012012401f800d008e001c0858171004a08ec1408c5502ee0b7c1b1804303f231cc0d78035008203f4746930b1c9100962818663003601240a78009012e19c4336866904122a54127807a803f140c363800d01824aa42af8082800b109c023800b001a140c3318009086e10d404b804b009200fc00d86710cda19a420b8007009e013400f86c507320e840b5814f1a3a17bc24180ff000a01447b581af0049014657e81ad0362071433b918b0a963f0200fc4b1012e061436482d900ca1cbc046802f06c6007a027cc5503f62a5461a82c5005e1b22026c427008e002c0068503001210dc27b8435012e12c400d8669009a0d8c68e81d9029608647d081b5005e007a026c4270016140c3318009086e13dc21a80970072012c024803f003607ac3628399074205ac0a7932b090631ac02680511a5e360c0a7804f0a2204140e48d54809f144402740519a4234540dd8d34809f053c0e4930b1a6501360a78c6b036e3dac6998d6d1a52355428880848097001c2bb400181ba0002024c16f000101160be8000807f060c000402f82ca0002015c157000100660978000802f049c000400b82f60002003c00102f600040058143028a001c00c8c1b1fd204bc281801718dd0066000800b025e05ec284400780020494000800b00fa04bc0a1814502ca05ec00480190a0614243a38f91012e001c06482cf0586447c2eb814f03f200aa005c001030e054c0b580090d8a1b0c0de800b25de02c2005c01b02a605ac00480110002002c0bd85090a06268400380471a39002e004815302d61b1436181bd005e07ec0bf8597001500be0a9816b0d8a002436181bd003600bc00882c1016100d62b58d6e805f00040bd800902a605ac36286c3037a05bc01781d1015e04d405a91ef003617942f480ad095613740d48391001a007e0fc803f0c96007a017c15302d61b1400486c3037a006c16c82f50b2e02b200dc1250001005e02e80068013000408c802f001214240be8060801301140068001006a006c2d88125005e06cc0048aff0232012400b814f02e205cc035404980022bfc4f086790036214401a876b24ce04942f78139055e0162022c0010012046400d80350b620594092802f03662a340f78fa30d9100d600080090036059457f8119024a183401a8079034a0a2c22e804d027e41fc09b91250b0208ac1f381ca806b006c4288aff006a042c1034035805e002408c813b1dda024c774402f8012006c57f8119027604442e8814504c2042c103828b1de10026000801b15fe0464047804700460024241800d022a1424085817b0516) (ReplayFast.packedGroup 4 0x1600086c30d8a06f405d8021011e006c008801f008e00bc0ac801703d64db405c88a7022a127467484170a2a15dc013813d074636ac3aa8004803f0004023801b0d8a00bc3618017004a02dc07080db01d607340fd84510932002405d8029006607ac08d801f18ee3fe400188a6804b1b143618025037a0022012c009000211540038047011e006c017802b002e02ec0148597002200842f280250c7e036407480b902461bf2012c01f00420004023801b0d8a1af401586c3002e07ac0fb8123099a063427e8240803f00040178017093d000600d86c5005e00ac3618017001206f4000801f0b2e0094008898f1655000636186c5001206f40178017006200040368d590185009636186c5003600240de802f0056005c00f8597002217a200fc02f0d86023c8c992fd03f900165278a310075000e0038435084e10dc005850309ee006c0048097007200141428297000628f40d68a5314b203146c540038016140c004843709ee109c21a80970072001414b80470006006c20b83631a3a44cc0fc87551b55000e0058503001210dc27b8427086a025c01c8005003608f400682a5009200fc20b800700060fac241819d00ea1b140af8112800734ac24e85ef0abe000a002c427008e002c2818663001210dc27b8435012e00e425880050d86))) (q (ReplayFast.packedGroup 3 0x1c00480970176008401980370656047414b814b273a4f640d58149022a000c0c64007801a183400383d9001200140008747104d003600286b700020354004400b8232011402b8509001e36b2002c01b000a001c0a78119007e002c0068509000604440354005823200140a781f91d9100160fc814f0022005c0098007022e001200bc3d9002700b451c4011805a023c023801107b22f9c5968bc10cee18bc34480130ddd00460a88010800b044401f803c800300240008017000a0046001800b0a11001600086c30d8a06f405d80370042023c00d8011003e00bc00b8005003a07dc08d8123093a069c17985e7004d) (q (ReplayFast.packedGroup 2 0x140a98006800b042c0058005023201142814005800a000c0008119019500160058003000a00040a8816b0a0203dc2818155084e30d407080eb039a02342fe800302a200040b5815501d6199400280150011002e00180010cc6001e08c816a800700640018023008a002c07a850880070064006801b000a) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35408 : (runProg 6 (evenMask 217) (s35408,get4 s35408 0) p35408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h47 h55 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u39 := (R u47 (R u40 (R u7 Z1986 7) 40) 47)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z742 71),(R (R Z5103 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1677 1),(R Z5839 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2694,Z7068,Z2694,Z2694⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4170 u20 20) u84 84),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z968 u84 84),Z5240,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1846,Z6236,Z1846,Z1846⟩,⟨(R u57 Z3021 57),(R Z7289 u55 55),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4598 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5431,Z1182,Z1182⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6632,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3375,(R Z7578 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z588 76),(R Z4983 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1475,Z5602,Z1475,Z1475⟩,⟨(R (R Z2506 u104 104) u110 110),Z6879,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1736 u42 42),Z5988,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7135 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z268,(R Z4294 u90 90),Z268,Z268⟩,⟨(R Z1074 u117 117),(R Z5286 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1871,Z6308,Z1871,Z1871⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7360 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4659 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1245 57),(R Z5456 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,Z6741,Z2259,Z2259⟩,⟨Z3427,(R Z7659 u55 55),Z3427,Z3427⟩⟩,⟨⟨Z621,Z5010,Z621,Z621⟩,⟨(R u126 Z1546 126),(R Z5655 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2570,(R Z6900 u55 55),Z2570,Z2570⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3947,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1758 106),Z6056,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7198,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4391 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1109,(R (R Z5332 u90 90) u109 109),Z1109,Z1109⟩,⟨(R u40 Z1936 40),(R Z6412 u28 28),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u126 Z3199 126),(R Z7446 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4915 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1363 u28 28),Z5509,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2299 47),Z6795,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3472,(R Z7739 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z665,(R (R Z5059 u20 20) u84 84),Z665,Z665⟩,⟨Z1591,(R Z5718 u107 107),Z1591,Z1591⟩,⟨Z2613,Z6948,Z2613,Z2613⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5194 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,Z6144,Z1818,Z1818⟩,⟨(R u121 Z2955 121),(R Z7247 u55 55),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4494,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2041 40),Z6508,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3322,Z7508,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z525 76),Z4952,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1391,(R Z5559 u109 109),Z1391,Z1391⟩,⟨(R u47 (R Z2423 u39 39) 47),(R Z6840 u28 28),(R u47 (R Z2423 u39 39) 47),(R u47 (R Z2423 u39 39) 47)⟩,⟨Z3534,Z7769,Z3534,Z3534⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1640,(R (R Z5791 u107 107) u109 109),Z1640,Z1640⟩,⟨Z2658,(R Z6997 u28 28),Z2658,Z2658⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R (R (R Z5111 u20 20) u84 84) u117 117),Z758,Z758⟩,⟨(R u65 Z1695 65),Z5874,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2713 u120 120),(R Z7081 u55 55),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4183 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1032,(R Z5250 u109 109),Z1032,Z1032⟩,⟨Z1853,Z6252,Z1853,Z1853⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7303,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4621 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),Z5436,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6660,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3384,(R Z7587 u55 55),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z592 76),Z4991,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1487,(R Z5619 u107 107),Z1487,Z1487⟩,⟨(R u57 Z2515 57),Z6886,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1741,Z6004,Z1741,Z1741⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7151 u55 55),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z287,Z4322,Z287,Z287⟩,⟨Z1079,(R Z5294 u117 117),Z1079,Z1079⟩,⟨(R Z1897 u39 39),Z6328,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z3116,(R Z7382 u55 55),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z422 65),(R Z4680 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5462,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2279 106),Z6755,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3443,(R Z7690 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z646,(R (R Z5025 u107 107) u117 117),Z646,Z646⟩,⟨(R u63 Z1557 63),(R Z5673 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2584,(R Z6916 u55 55),Z2584,Z2584⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4077,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u39 39),Z6072,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z7206,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4408 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1115,(R (R Z5344 u90 90) u109 109),Z1115,Z1115⟩,⟨Z1956,Z6428,Z1956,Z1956⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7457,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4922,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1372,Z5514,Z1372,Z1372⟩,⟨(R u62 Z2351 62),Z6807,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3501,(R Z7744 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1603 u127 127),(R Z5726 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2634 u55 55),(R Z6972 u28 28),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4139 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z5210,Z917,Z917⟩,⟨(R u40 Z1823 40),Z6172,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 Z2959 121),(R Z7255 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4521 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R Z5395 u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2048 40),(R Z6536 u28 28),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3333,Z7515,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z575 76),(R Z4958 u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1427,Z5566,Z1427,Z1427⟩,⟨(R u47 Z2458 47),(R Z6846 u28 28),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3550,Z7785,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,(R Z5797 u107 107),Z1650,Z1650⟩,⟨Z2663,(R Z7015 u55 55),Z2663,Z2663⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z779 u12 12),(R (R (R Z5119 u20 20) u84 84) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),Z5956,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7100,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4227,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z5261,Z1049,Z1049⟩,⟨Z1860,Z6268,Z1860,Z1860⟩,⟨(R u121 Z3046 121),Z7316,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4625 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5443,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2198,Z6713,Z2198,Z2198⟩,⟨Z3390,(R Z7591 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z596 76),Z4997,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1497,(R (R Z5628 u109 109) u117 117),Z1497,Z1497⟩,⟨(R u121 Z2535 121),Z6890,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R Z5143 u20 20) u84 84),Z811,Z811⟩,⟨(R u106 Z1749 106),(R Z6028 u55 55),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u62 Z2790 62),(R Z7157 u55 55),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z291,(R Z4340 u109 109),Z291,Z291⟩,⟨(R Z1098 u30 30),(R Z5308 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6356,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z3120 u122 122),Z7405,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5477 u107 107) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z6769 u28 28),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3451,Z7699,Z3451,Z3451⟩⟩,⟨⟨(R Z651 u109 109),(R Z5034 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u63 Z1566 63),(R Z5680 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2598,Z6925,Z2598,Z2598⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4092 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z873,(R (R (R Z5174 u20 20) u84 84) u117 117),Z873,Z873⟩,⟨Z1792,Z6104,Z1792,Z1792⟩,⟨(R u57 Z2936 57),Z7220,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z4435 u107 107),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1121,(R (R Z5354 u90 90) u107 107),Z1121,Z1121⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6456 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3303 126),Z7472,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z509,(R Z4933 u117 117),Z509,Z509⟩,⟨Z1378,Z5521,Z1378,Z1378⟩,⟨(R u62 Z2364 62),Z6822,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3519,(R Z7750 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z680,(R (R Z5071 u20 20) u84 84),Z680,Z680⟩,⟨Z1614,Z5732,Z1614,Z1614⟩,⟨Z2645,Z6978,Z2645,Z2645⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4148 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),Z5216,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1828,Z6188,Z1828,Z1828⟩,⟨(R u121 Z2963 121),Z7261,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,Z4530,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5420,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z6556 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,(R Z7521 u55 55),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z579 76),Z4966,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1447,(R Z5589 u107 107),Z1447,Z1447⟩,⟨(R u40 Z2465 40),(R Z6855 u55 55),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3568,(R Z7802 u55 55),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5091 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R (R Z5803 u107 107) u117 117),Z1656,Z1656⟩,⟨(R u56 Z2667 56),(R Z7026 u55 55),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z785 76),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1718,Z5972,Z1718,Z1718⟩,⟨(R (R Z2741 u55 55) u61 61),Z7126,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4278 u90 90) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R Z5278 u107 107),Z1060,Z1060⟩,⟨(R Z1867 u104 104),(R Z6292 u55 55),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3071,Z7344,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4636 u109 109) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5448,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2242,Z6731,Z2242,Z2242⟩,⟨Z3420,(R Z7604 u55 55),Z3420,Z3420⟩⟩,⟨⟨Z609,Z5005,Z609,Z609⟩,⟨(R u126 Z1535 126),Z5636,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),Z6894,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z828 1),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1754,Z6040,Z1754,Z1754⟩,⟨(R u126 Z2818 126),Z7181,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z295,Z4362,Z295,Z295⟩,⟨Z1103,(R (R Z5319 u90 90) u109 109),Z1103,Z1103⟩,⟨(R u40 Z1926 40),Z6380,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u62 Z3191 62),(R Z7433 u55 55),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z446,(R (R Z4910 u20 20) u84 84),Z446,Z446⟩,⟨Z1341,Z5488,Z1341,Z1341⟩,⟨(R u76 Z2287 76),(R Z6783 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3458,Z7728,Z3458,Z3458⟩⟩,⟨⟨Z656,(R Z5043 u117 117),Z656,Z656⟩,⟨Z1574,Z5687,Z1574,Z1574⟩,⟨(R Z2608 u122 122),Z6932,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1814,Z6120,Z1814,Z1814⟩,⟨(R u57 Z2946 57),Z7239,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4469,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1126,(R Z5366 u90 90),Z1126,Z1126⟩,⟨(R u71 Z2016 71),Z6480,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7485 u55 55),Z3318,Z3318⟩⟩,⟨⟨(R Z517 u12 12),(R Z4941 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1387,Z5535,Z1387,Z1387⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6835,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3527,(R (R Z7758 u28 28) u55 55),Z3527,Z3527⟩⟩,⟨⟨Z692,(R (R (R Z5076 u20 20) u84 84) u90 90),Z692,Z692⟩,⟨Z1634,(R Z5739 u117 117),Z1634,Z1634⟩,⟨Z2651,(R Z6991 u55 55),Z2651,Z2651⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4162 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z961,(R Z5227 u109 109),Z961,Z961⟩,⟨Z1833,Z6208,Z1833,Z1833⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7274,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4590 u107 107) u109 109),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1171 71),Z5425,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2164 106),Z6588,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3357,(R (R Z7530 u28 28) u55 55),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z583 76),(R Z4975 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5596,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),Z6863,(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,⟨Z3589,Z7838,Z3589,Z3589⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z5096 u20 20) u84 84),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u1 Z1663 1),(R Z5821 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2677 56),Z7046,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),(R (R Z5104 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z5845,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2695,Z7074,Z2695,Z2695⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4171 u20 20) u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z969,Z5241,Z969,Z969⟩,⟨Z1847,Z6240,Z1847,Z1847⟩,⟨(R u57 Z3022 57),Z7293,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4607 u107 107) u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u56 Z1191 56),Z5432,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6640,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3376,Z7579,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z589 76),Z4984,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1476,(R Z5604 u117 117),Z1476,Z1476⟩,⟨Z2507,(R Z6880 u55 55),Z2507,Z2507⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R (R Z5132 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1738 u42 42),(R Z5992 u28 28),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u62 Z2777 62),Z7138,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z269,(R Z4306 u90 90),Z269,Z269⟩,⟨(R Z1075 u117 117),(R Z5287 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1879,(R Z6312 u28 28),Z1879,Z1879⟩,⟨Z3104,Z7368,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z415 65),Z4666,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5457,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6744,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3428,(R Z7672 u55 55),Z3428,Z3428⟩⟩,⟨⟨Z623,(R (R Z5021 u107 107) u109 109),Z623,Z623⟩,⟨Z1553,Z5656,Z1553,Z1553⟩,⟨Z2576,Z6905,Z2576,Z2576⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4052 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z6060,Z1761,Z1761⟩,⟨(R (R Z2877 u117 117) u127 127),Z7200,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4392 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1110,(R Z5340 u90 90),Z1110,Z1110⟩,⟨(R u40 Z1937 40),Z6416,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3201 126),(R Z7449 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4916 u20 20) u84 84),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z1364 u28 28),Z5510,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u47 Z2306 47),(R Z6796 u28 28),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3489,(R (R Z7740 u28 28) u55 55),Z3489,Z3489⟩⟩,⟨⟨Z667,(R (R Z5060 u20 20) u84 84),Z667,Z667⟩,⟨Z1600,(R Z5719 u107 107),Z1600,Z1600⟩,⟨Z2623,Z6955,Z2623,Z2623⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4130 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),(R (R Z5200 u90 90) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1819 40),Z6148,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2956 121),(R Z7248 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4499 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R Z5390 u90 90) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6512,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3324,(R Z7512 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z545 u107 107),Z4953,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1392,(R Z5560 u109 109),Z1392,Z1392⟩,⟨Z2454,(R Z6841 u28 28),Z2454,Z2454⟩,⟨Z3545,Z7772,Z3545,Z3545⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1641,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1641,Z1641⟩,⟨Z2660,(R Z6999 u28 28),Z2660,Z2660⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z761,(R (R Z5113 u20 20) u84 84),Z761,Z761⟩,⟨(R u65 Z1698 65),Z5890,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7084,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z194,Z4208,Z194,Z194⟩,⟨Z1038,Z5252,Z1038,Z1038⟩,⟨Z1854,(R Z6256 u28 28),Z1854,Z1854⟩,⟨(R u57 Z3032 57),(R Z7306 u55 55),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4622 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,Z5437,Z1210,Z1210⟩,⟨Z2193,(R Z6672 u55 55),Z2193,Z2193⟩,⟨Z3385,(R Z7588 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z593 76),(R Z4994 u109 109),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1490,(R Z5623 u107 107),Z1490,Z1490⟩,⟨(R u57 Z2518 57),Z6887,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z802 76),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u106 Z1743 106),Z6008,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7152,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z288,Z4323,Z288,Z288⟩,⟨Z1082,(R Z5299 u117 117),Z1082,Z1082⟩,⟨(R Z1919 u109 109),Z6336,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3117,Z7400,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z424 65),Z4702,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z5473 u107 107) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2280 106),Z6757,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3445,(R Z7693 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z647 u109 109),(R Z5029 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u63 Z1560 63),(R Z5674 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2585,Z6918,Z2585,Z2585⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4086 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u39 39),Z6076,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z7208,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u7 Z311 7),Z4414,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1116,(R Z5345 u90 90),Z1116,Z1116⟩,⟨Z1957,Z6436,Z1957,Z1957⟩,⟨(R u63 (R u47 Z3230 47) 63),Z7464,(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4926,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1373,Z5515,Z1373,Z1373⟩,⟨(R u62 Z2356 62),(R Z6808 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3503,(R Z7746 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5066 u20 20) u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1604 u127 127),(R Z5727 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2635 u55 55),Z6973,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4142 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R Z5213 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1824 40),Z6176,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u121 Z2960 121),(R (R Z7256 u28 28) u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4523 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5397 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 (R Z2052 u39 39) 40),(R Z6544 u28 28),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z3335,Z7516,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z576 76),Z4959,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1430 76),(R Z5568 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u47 (R u40 Z2459 40) 47),(R (R Z6847 u28 28) u55 55),(R u47 (R u40 Z2459 40) 47),(R u47 (R u40 Z2459 40) 47)⟩,⟨Z3563,(R Z7793 u55 55),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5088 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1653,(R (R Z5798 u107 107) u117 117),Z1653,Z1653⟩,⟨Z2664,Z7016,Z2664,Z2664⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z780 u12 12),(R (R Z5120 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),Z5960,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2729,(R Z7117 u55 55),Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1050,Z5262,Z1050,Z1050⟩,⟨Z1864,Z6272,Z1864,Z1864⟩,⟨(R u121 Z3048 121),(R Z7322 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4627 u109 109),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5445 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u47 Z2200 47),(R Z6721 u28 28),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3412,(R Z7593 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z597 76),(R Z4998 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1498,(R Z5630 u109 109),Z1498,Z1498⟩,⟨(R u121 Z2541 121),(R Z6891 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z6029,Z1750,Z1750⟩,⟨(R u62 Z2792 62),Z7168,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z292,Z4343,Z292,Z292⟩,⟨(R Z1100 u30 30),(R Z5314 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6360,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z3121 u122 122),(R Z7413 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4906 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5481 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6770,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3452,Z7703,Z3452,Z3452⟩⟩,⟨⟨Z652,Z5036,Z652,Z652⟩,⟨(R u63 Z1568 63),(R Z5681 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2602,Z6926,Z2602,Z2602⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4098,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z881,(R (R Z5178 u20 20) u84 84),Z881,Z881⟩,⟨Z1794,Z6108,Z1794,Z1794⟩,⟨(R u57 Z2939 57),Z7227,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4439 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1123,(R (R Z5355 u90 90) u109 109),Z1123,Z1123⟩,⟨(R (R Z1974 u104 104) u110 110),Z6460,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3306 126),(R Z7473 u55 55),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z512,(R Z4937 u90 90),Z512,Z512⟩,⟨Z1379,(R Z5524 u109 109),Z1379,Z1379⟩,⟨(R u62 Z2368 62),(R Z6829 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,(R Z7752 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z681,(R (R (R Z5073 u20 20) u84 84) u90 90),Z681,Z681⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5733,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2646,(R Z6981 u55 55),Z2646,Z2646⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z5218 u117 117),Z943,Z943⟩,⟨(R u40 Z1829 40),Z6192,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7264 u55 55),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4539 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5422 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R (R Z6568 u28 28) u55 55),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3352,(R Z7524 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z580 76),Z4968,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1458,Z5591,Z1458,Z1458⟩,⟨(R u40 Z2469 40),Z6856,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3570,Z7813,Z3570,Z3570⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1657,(R Z5817 u109 109),Z1657,Z1657⟩,⟨Z2668,Z7032,Z2668,Z2668⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z790 76),(R (R Z5125 u20 20) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1724,Z5976,Z1724,Z1724⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z7127 u55 55),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4283 u90 90) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R Z5279 u107 107),Z1070,Z1070⟩,⟨Z1868,Z6296,Z1868,Z1868⟩,⟨(R Z3092 u64 64),Z7346,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4641 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1235,(R Z5450 u117 117),Z1235,Z1235⟩,⟨Z2247,Z6733,Z2247,Z2247⟩,⟨Z3422,Z7614,Z3422,Z3422⟩⟩,⟨⟨Z615,Z5006,Z615,Z615⟩,⟨(R u126 Z1536 126),(R Z5639 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2556 u117 117),Z6895,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3635⟩⟩,⟨⟨⟨Z35,(R (R Z3903 u20 20) u84 84),Z35,Z35⟩,⟨(R u65 Z840 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1755 106),Z6044,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7192 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,Z4376,Z296,Z296⟩,⟨Z1105,(R Z5320 u90 90),Z1105,Z1105⟩,⟨(R u40 Z1928 40),(R Z6400 u55 55),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7434 u28 28),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z457,(R (R (R Z4912 u20 20) u84 84) u107 107),Z457,Z457⟩,⟨Z1355,(R Z5490 u117 117),Z1355,Z1355⟩,⟨(R u76 Z2288 76),Z6786,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3469,(R Z7729 u55 55),Z3469,Z3469⟩⟩,⟨⟨Z657,(R Z5047 u117 117),Z657,Z657⟩,⟨Z1580,(R Z5689 u117 117),Z1580,Z1580⟩,⟨(R Z2610 u122 122),Z6939,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4122 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R (R Z5185 u20 20) u84 84),Z897,Z897⟩,⟨(R Z1815 u107 107),Z6124,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2947 57),Z7240,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4472,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1127,(R Z5371 u90 90),Z1127,Z1127⟩,⟨(R u71 Z2019 71),Z6488,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z7490,Z3319,Z3319⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4944 u90 90) u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1388,(R Z5538 u117 117),Z1388,Z1388⟩,⟨(R u47 Z2405 47),Z6837,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3528,(R Z7764 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1637,(R Z5743 u117 117),Z1637,Z1637⟩,⟨Z2652,(R Z6993 u28 28),Z2652,Z2652⟩,Z3754⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4163 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z964 u84 84),(R Z5231 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1835 40),Z6212,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z3018,Z7276,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R Z4594 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5426,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2166 106),(R Z6600 u55 55),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3359,Z7532,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z584 76),Z4979,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5599 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),Z6865,(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩,Z3591⟩,⟨⟨(R u71 Z733 71),(R (R Z5097 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R Z5824 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2678 56),Z7054,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5848 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2700,Z7075,Z2700,Z2700⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1023,(R Z5243 u117 117),Z1023,Z1023⟩,⟨Z1848,Z6244,Z1848,Z1848⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7298,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4614 u107 107),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u56 Z1197 56),(R Z5434 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6648,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3380,Z7581,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z590 76),Z4985,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1484,(R (R Z5617 u107 107) u109 109),Z1484,Z1484⟩,⟨(R u57 Z2509 57),Z6884,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z797 76),(R (R Z5133 u20 20) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1739,Z5996,Z1739,Z1739⟩,⟨(R u62 Z2780 62),Z7145,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z270,Z4316,Z270,Z270⟩,⟨Z1076,(R (R Z5288 u109 109) u117 117),Z1076,Z1076⟩,⟨Z1888,Z6316,Z1888,Z1888⟩,⟨Z3114,Z7370,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z418 65),Z4667,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5458,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2267 u12 12),Z6753,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3430,(R Z7684 u55 55),Z3430,Z3430⟩⟩,⟨⟨Z625,(R Z5022 u107 107),Z625,Z625⟩,⟨Z1554,(R Z5659 u117 117),Z1554,Z1554⟩,⟨Z2581,Z6909,Z2581,Z2581⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4068,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z6064 u28 28),Z1765,Z1765⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z7201 u55 55),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4393,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1113,(R Z5341 u90 90),Z1113,Z1113⟩,⟨(R u40 Z1939 40),Z6420,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u126 Z3203 126),(R Z7451 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1368,(R Z5512 u107 107),Z1368,Z1368⟩,⟨(R u47 Z2310 47),Z6799,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3498,(R Z7741 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z670,(R (R Z5062 u20 20) u84 84),Z670,Z670⟩,⟨(R Z1601 u127 127),(R (R Z5721 u107 107) u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2629,(R Z6961 u28 28),Z2629,Z2629⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R (R Z4134 u20 20) u84 84),Z88,Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5201 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1820,Z6156,Z1820,Z1820⟩,⟨(R u121 Z2957 121),(R Z7250 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4500 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z5391 u90 90) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6520,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3326,Z7513,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z573 76),Z4954,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1393,(R (R Z5562 u109 109) u117 117),Z1393,Z1393⟩,⟨(R u47 Z2455 47),(R Z6842 u28 28),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3546,Z7778,Z3546,Z3546⟩⟩,⟨⟨Z705,(R (R (R Z5083 u20 20) u84 84) u90 90),Z705,Z705⟩,⟨Z1643,(R (R Z5794 u107 107) u109 109),Z1643,Z1643⟩,⟨Z2661,Z7003,Z2661,Z2661⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z772,(R (R Z5116 u20 20) u84 84),Z772,Z772⟩,⟨(R u65 Z1700 65),Z5918,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7088,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4219 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5254 u117 117),Z1044,Z1044⟩,⟨Z1858,Z6260,Z1858,Z1858⟩,⟨(R u57 Z3033 57),Z7311,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4623 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,Z5438,Z1222,Z1222⟩,⟨(R u47 Z2194 47),(R Z6700 u55 55),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3386,(R Z7589 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z594 76),Z4995,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1495,(R Z5625 u109 109),Z1495,Z1495⟩,⟨(R u57 Z2524 57),Z6888,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z803 76),(R (R Z5141 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1744,Z6016,Z1744,Z1744⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7154,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z289,Z4328,Z289,Z289⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨(R Z1920 u117 117),(R Z6348 u55 55),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z3118 u122 122),Z7403,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4715 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5474 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6760,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3446,(R Z7695 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z649 u109 109),(R Z5030 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u63 Z1562 63),(R (R Z5676 u107 107) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2586,Z6920,Z2586,Z2586⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4087 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,(R (R Z5172 u20 20) u84 84),Z859,Z859⟩,⟨(R Z1790 u39 39),Z6080,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z7216,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),Z4421,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1118,(R Z5346 u90 90),Z1118,Z1118⟩,⟨Z1969,(R Z6448 u55 55),Z1969,Z1969⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7467 u55 55),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4929 u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1375,Z5516,Z1375,Z1375⟩,⟨(R u62 Z2358 62),Z6811,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3505,(R (R Z7747 u28 28) u55 55),Z3505,Z3505⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5067 u20 20) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1605 u127 127),(R (R Z5728 u109 109) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2642,Z6975,Z2642,Z2642⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4145 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R Z5214 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1825 40),Z6180,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2961 121),Z7257,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4524 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5406 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z6548 u28 28),Z2083,Z2083⟩,⟨Z3339,Z7518,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z577 76),Z4960,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1439 76),(R Z5573 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u47 Z2461 47),Z6849,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3564,(R Z7796 u55 55),Z3564,Z3564⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z5089 u20 20) u84 84),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1654,(R Z5800 u107 107),Z1654,Z1654⟩,⟨Z2665,Z7018,Z2665,Z2665⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z783 u12 12),(R (R Z5121 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1706,Z5964,Z1706,Z1706⟩,⟨Z2738,Z7121,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z5264 u117 117),Z1051,Z1051⟩,⟨(R Z1865 u104 104),Z6280,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z3059 121),Z7325,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,(R Z4628 u109 109),Z387,Z387⟩,⟨(R Z1232 u120 120),(R Z5446 u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u47 Z2206 47),Z6724,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3413,(R Z7595 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z598 76),(R Z5003 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1499,Z5632,Z1499,Z1499⟩,⟨(R u121 Z2542 121),Z6892,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R Z5146 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1752 106),Z6032,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2815 126),Z7173,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z293,(R Z4355 u117 117),Z293,Z293⟩,⟨(R Z1101 u30 30),(R Z5315 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,⟨(R Z3123 u122 122),Z7416,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z436,(R (R Z4907 u20 20) u84 84),Z436,Z436⟩,⟨(R Z1312 u28 28),(R Z5482 u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2285,Z6772,Z2285,Z2285⟩,⟨Z3454,Z7714,Z3454,Z3454⟩⟩,⟨⟨Z653,(R Z5038 u117 117),Z653,Z653⟩,⟨(R u63 Z1571 63),(R (R Z5683 u109 109) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2605,Z6928,Z2605,Z2605⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4107 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R (R (R Z5179 u20 20) u84 84) u117 117),Z882,Z882⟩,⟨Z1797,Z6112,Z1797,Z1797⟩,⟨(R u57 Z2941 57),(R Z7237 u55 55),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4443,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1124,(R Z5356 u90 90),Z1124,Z1124⟩,⟨(R Z1975 u110 110),Z6468,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7475,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4939 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1381,Z5525,Z1381,Z1381⟩,⟨(R Z2370 u42 42),Z6830,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3522,(R (R Z7753 u28 28) u55 55),Z3522,Z3522⟩⟩,⟨⟨Z683,(R (R (R Z5074 u20 20) u84 84) u90 90),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5734 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2647,(R Z6982 u28 28),Z2647,Z2647⟩,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,Z5222,Z954,Z954⟩,⟨(R u40 Z1830 40),(R Z6196 u28 28),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7266,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4540 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5423 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6576,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3353,(R Z7527 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z581 76),(R Z4971 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1461,Z5592,Z1461,Z1461⟩,⟨(R u40 Z2472 40),Z6859,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3572,Z7828,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,(R Z5818 u109 109),Z1658,Z1658⟩,⟨(R u56 Z2671 56),Z7042,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z791 76),(R (R Z5127 u20 20) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1734 u42 42),Z5980,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2744 u61 61),(R Z7129 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z247,(R (R Z4284 u90 90) u109 109),Z247,Z247⟩,⟨(R Z1072 u117 117),(R (R Z5281 u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1869 u104 104),Z6300,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7353 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4643 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5452,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R Z6738 u28 28),Z2248,Z2248⟩,⟨Z3424,Z7639,Z3424,Z3424⟩⟩,⟨⟨Z618,Z5007,Z618,Z618⟩,⟨(R u126 Z1541 126),(R Z5643 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,Z6897,Z2560,Z2560⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1756 106),Z6048,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7193,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z297,Z4380,Z297,Z297⟩,⟨Z1107,(R Z5321 u90 90),Z1107,Z1107⟩,⟨Z1931,Z6404,Z1931,Z1931⟩,⟨(R u126 Z3195 126),Z7437,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R (R Z4913 u20 20) u84 84) u109 109),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨(R u47 Z2296 47),Z6789,(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨Z3470,(R Z7734 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z659,(R (R (R Z5057 u20 20) u84 84) u90 90),Z659,Z659⟩,⟨Z1585,(R Z5694 u117 117),Z1585,Z1585⟩,⟨(R Z2611 u122 122),Z6942,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4123 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R (R (R Z5188 u20 20) u84 84) u117 117),Z909,Z909⟩,⟨(R Z1816 u107 107),Z6128,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7241,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4484 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1128,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R Z6492 u55 55),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3320,(R Z7491 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z519,(R Z4945 u90 90),Z519,Z519⟩,⟨Z1389,(R (R Z5551 u107 107) u109 109),Z1389,Z1389⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z6838 u55 55),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3530,(R (R Z7765 u28 28) u55 55),Z3530,Z3530⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1638,(R (R Z5789 u107 107) u109 109),Z1638,Z1638⟩,⟨Z2656,(R Z6994 u28 28),Z2656,Z2656⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4164 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z966 u84 84),(R Z5238 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1836 40),Z6220,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7277 u55 55),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4595 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5427 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2171 106),Z6604,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3372,Z7548,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z586 76),Z4980,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5600 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6867,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3593⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z5826 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2680,Z7061,Z2680,Z2680⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z754 u111 111),(R (R Z5108 u20 20) u84 84),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1694 65),(R Z5858 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2706,Z7078,Z2706,Z2706⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4182 u20 20) u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1027,Z5247,Z1027,Z1027⟩,⟨Z1852,Z6248,Z1852,Z1852⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7300,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4615 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1202 56),(R Z5435 u109 109),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6652 u55 55),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3382,Z7586,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z591 76),(R Z4987 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1485,(R Z5618 u107 107),Z1485,Z1485⟩,⟨(R u57 Z2512 57),Z6885,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,(R (R Z5136 u20 20) u84 84),Z800,Z800⟩,⟨(R u106 Z1740 106),Z6000,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u62 Z2781 62),Z7148,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z271,Z4321,Z271,Z271⟩,⟨Z1077,(R Z5290 u109 109),Z1077,Z1077⟩,⟨(R Z1893 u39 39),Z6324,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z3115,Z7377,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z421 65),(R Z4679 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5460 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6754 u28 28),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3441,(R Z7689 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z631,(R Z5023 u107 107),Z631,Z631⟩,⟨Z1556,(R (R Z5672 u107 107) u109 109),Z1556,Z1556⟩,⟨Z2582,Z6911,Z2582,Z2582⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4076,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,Z6068,Z1773,Z1773⟩,⟨(R u56 Z2891 56),Z7204,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4407 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,(R (R Z5343 u90 90) u107 107),Z1114,Z1114⟩,⟨Z1949,Z6424,Z1949,Z1949⟩,⟨(R u126 Z3208 126),Z7454,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4919 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1369,(R Z5513 u109 109),Z1369,Z1369⟩,⟨(R Z2320 u61 61),Z6802,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3500,(R Z7742 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1602 u127 127),(R Z5725 u109 109),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2633,Z6965,Z2633,Z2633⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4138 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z5208,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1822,(R Z6168 u55 55),Z1822,Z1822⟩,⟨(R u121 Z2958 121),(R Z7253 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4518 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R Z5392 u90 90) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6532 u55 55),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3328,Z7514,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z574 76),Z4955,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1426 76),(R Z5564 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u47 (R u40 Z2456 40) 47),(R Z6844 u28 28),(R u47 (R u40 Z2456 40) 47),(R u47 (R u40 Z2456 40) 47)⟩,⟨Z3548,(R Z7781 u55 55),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,(R Z5796 u107 107),Z1649,Z1649⟩,⟨Z2662,Z7012,Z2662,Z2662⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z774,(R (R (R Z5118 u20 20) u84 84) u107 107),Z774,Z774⟩,⟨(R u65 Z1701 65),Z5926,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7097 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4224 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5260 u109 109),Z1046,Z1046⟩,⟨Z1859,Z6264,Z1859,Z1859⟩,⟨(R u57 Z3034 57),Z7313,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4624 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),Z5441,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u47 Z2196 47),(R Z6712 u55 55),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3388,(R Z7590 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z595 76),Z4996,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1496,(R Z5626 u109 109),Z1496,Z1496⟩,⟨(R u57 Z2525 57),Z6889,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z808,(R (R Z5142 u20 20) u84 84),Z808,Z808⟩,⟨(R u106 Z1746 106),Z6024,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 Z2789 62),Z7156,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z290,(R Z4334 u107 107),Z290,Z290⟩,⟨Z1089,(R Z5303 u117 117),Z1089,Z1089⟩,⟨(R (R Z1921 u109 109) u117 117),Z6352,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z3119 u122 122),Z7404,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4904 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5475 u107 107),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u106 Z2282 106),(R Z6763 u55 55),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3449,(R (R Z7696 u28 28) u55 55),Z3449,Z3449⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5032 u109 109) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u63 Z1563 63),(R Z5678 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2596,(R Z6922 u28 28),Z2596,Z2596⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4091 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R (R Z5173 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1791 u39 39),(R Z6100 u55 55),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u57 Z2935 57),(R Z7217 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4423,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R Z5352 u90 90),Z1119,Z1119⟩,⟨(R (R Z1971 u104 104) u110 110),Z6452,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3302 126),Z7470,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,Z4930,Z493,Z493⟩,⟨Z1376,Z5519,Z1376,Z1376⟩,⟨(R u62 Z2362 62),Z6814,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3517,(R Z7748 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z679,(R (R (R Z5069 u20 20) u84 84) u117 117),Z679,Z679⟩,⟨Z1606,(R Z5730 u109 109),Z1606,Z1606⟩,⟨Z2643,Z6976,Z2643,Z2643⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4147 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),Z5215,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1827,Z6184,Z1827,Z1827⟩,⟨(R u121 Z2962 121),Z7258,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4528,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z5419,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z6553 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,Z7520,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z578 76),(R Z4962 u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5587,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u47 (R u40 Z2463 40) 47),Z6852,(R u47 (R u40 Z2463 40) 47),(R u47 (R u40 Z2463 40) 47)⟩,⟨Z3566,Z7799,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5090 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,(R Z5802 u107 107),Z1655,Z1655⟩,⟨Z2666,(R Z7021 u55 55),Z2666,Z2666⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z784 u12 12),(R (R Z5122 u20 20) u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨(R (R Z2740 u55 55) u61 61),Z7124,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R (R Z5277 u107 107) u109 109),Z1054,Z1054⟩,⟨(R Z1866 u104 104),Z6288,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7342 u55 55),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4635 u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5447,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u47 Z2207 47),Z6727,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3415,(R (R Z7596 u28 28) u55 55),Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z5004 u109 109),Z599,Z599⟩,⟨(R u126 Z1530 126),(R Z5634 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),Z6893,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1753 106),Z6036,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2816 126),Z7179,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z294,(R Z4356 u117 117),Z294,Z294⟩,⟨(R Z1102 u30 30),(R (R Z5318 u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u40 Z1925 40),Z6376,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7427,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4908 u20 20) u84 84),Z440,Z440⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5484 u109 109) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2286 76),Z6779,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3456,(R Z7717 u55 55),Z3456,Z3456⟩⟩,⟨⟨Z654,Z5040,Z654,Z654⟩,⟨(R u63 Z1572 63),(R Z5685 u109 109),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2607 u122 122),(R Z6931 u55 55),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4108 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z885 u20 20),(R (R Z5181 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1813 u107 107),Z6116,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2945 57),(R Z7238 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4455 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1125,(R (R Z5365 u90 90) u109 109),Z1125,Z1125⟩,⟨(R (R Z1976 u104 104) u110 110),Z6472,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3317,Z7484,Z3317,Z3317⟩⟩,⟨⟨(R Z515 u12 12),(R Z4940 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1384,(R Z5534 u109 109),Z1384,Z1384⟩,⟨(R u47 Z2402 47),Z6832,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3524,(R Z7757 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z689,(R (R (R Z5075 u20 20) u84 84) u90 90),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5736,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2649,Z6988,Z2649,Z2649⟩,Z3746⟩⟩,⟨⟨⟨Z141,(R (R Z4161 u20 20) u84 84),Z141,Z141⟩,⟨Z958,Z5224,Z958,Z958⟩,⟨(R u40 Z1831 40),Z6200,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7271 u55 55),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4548,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5424,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6580,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3355,(R Z7529 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z582 76),Z4972,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1464,(R Z5594 u117 117),Z1464,Z1464⟩,⟨Z2499,Z6861,Z2499,Z2499⟩,⟨Z3579,(R Z7829 u55 55),Z3579,Z3579⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5095 u20 20) u84 84),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1659,(R (R Z5819 u109 109) u117 117),Z1659,Z1659⟩,⟨Z2674,Z7044,Z2674,Z2674⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,(R (R (R Z5129 u20 20) u84 84) u107 107),Z794,Z794⟩,⟨Z1735,Z5984,Z1735,Z1735⟩,⟨Z2772,(R Z7130 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z267,(R Z4290 u90 90),Z267,Z267⟩,⟨(R Z1073 u117 117),(R Z5285 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1870 u104 104),Z6304,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7355 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4644 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1242 57),(R Z5455 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,Z6740,Z2250,Z2250⟩,⟨Z3425,(R Z7650 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z620,(R Z5008 u117 117),Z620,Z620⟩,⟨(R u126 Z1542 126),(R Z5654 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2567,Z6899,Z2567,Z2567⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3939 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z6052,Z1757,Z1757⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7195,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z298,(R Z4387 u107 107),Z298,Z298⟩,⟨Z1108,(R Z5327 u90 90),Z1108,Z1108⟩,⟨(R u40 Z1935 40),Z6408,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u126 Z3197 126),(R Z7443 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R Z4914 u20 20) u84 84),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1361,(R Z5495 u117 117),Z1361,Z1361⟩,⟨(R u47 Z2297 47),Z6791,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3471,(R Z7737 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z663,(R (R Z5058 u20 20) u84 84),Z663,Z663⟩,⟨Z1590,(R (R Z5717 u107 107) u109 109),Z1590,Z1590⟩,⟨(R Z2612 u122 122),(R Z6945 u55 55),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5193 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z6136,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2954 121),Z7246,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4490,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R (R Z5383 u90 90) u107 107),Z1129,Z1129⟩,⟨(R (R Z2024 u104 104) u111 111),Z6500,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3321,Z7505,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z522 76),(R Z4946 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1390,(R Z5552 u107 107),Z1390,Z1390⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z6839 u28 28),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3531,(R (R Z7768 u28 28) u55 55),Z3531,Z3531⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1639,(R (R Z5790 u107 107) u109 109),Z1639,Z1639⟩,⟨Z2657,(R Z6995 u28 28),Z2657,Z2657⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4166 u20 20) u84 84),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z967 u84 84),(R Z5239 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1837 40),(R Z6232 u55 55),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z3020 57),(R Z7282 u55 55),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4596 u107 107),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1175 71),Z5429,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2177 106),(R Z6628 u55 55),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3373,(R Z7568 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z587 76),(R Z4982 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5601,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),Z6870,(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,Z3594⟩,⟨⟨(R u71 Z739 71),(R (R Z5102 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),(R (R Z5833 u109 109) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2683 56),Z7064,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35408 ok35408)
