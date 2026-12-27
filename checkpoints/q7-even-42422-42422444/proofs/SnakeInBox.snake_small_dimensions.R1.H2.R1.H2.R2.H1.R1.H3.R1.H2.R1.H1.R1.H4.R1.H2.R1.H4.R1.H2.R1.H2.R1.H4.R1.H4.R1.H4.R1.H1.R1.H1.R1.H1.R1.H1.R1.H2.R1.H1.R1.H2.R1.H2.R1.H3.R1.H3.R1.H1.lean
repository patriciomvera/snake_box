import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s36512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391797) (lf 7453178242589612261398) (lf 90117)) (node (lf 10625756967207516209168) (lf 918839882200645643) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9445602264933595545760) (lf 112155823800372) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731139018789) (lf 1103463281961631756) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42334217805837) (lf 3162463) (lf 8560199061995336056858) (lf 42334217805837)) (node (lf 2617548809) (lf 119852807929867) (lf 2617548809) (lf 2617548809)) (node (lf 57729259986953) (lf 119852807929910) (lf 57729259986953) (lf 57729259986953)) (node (lf 991337) (lf 999881586956746760) (lf 991337) (lf 991337))) (node (node (lf 5570256915) (lf 123154362793995) (lf 7453340380972290916390) (lf 5570256915)) (node (lf 3288719399) (lf 864776895999770652) (lf 3288719399) (lf 3288719399)) (node (lf 630857) (lf 1008911876090396736) (lf 630857) (lf 630857)) (node (lf 7986798679) (lf 909834881834975240) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043492070650799079562) (lf 105557411659787) (lf 7305793463174249873470) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 94563771940908) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 8412697194487219961932) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 7453250294686092181516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3244351) (lf 7453277321781414592534) (lf 1335431)) (node (lf 123708011454609) (lf 119852807815179) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 1026940568519524404) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041038983332) (lf 909818392046288934) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046280383705464964) (lf 3359079) (lf 7453340377673756033056) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 119853881704459) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 1117018059967332406) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 972865486348091400) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801122309) (lf 918820095219302428) (lf 7305703380186586021930) (lf 46732801122309)) (node (lf 12819226791) (lf 85767679016988) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8486511185782886891584) (lf 14698569875) (lf 14698569875)) (node (lf 141303956185273) (lf 5682263784414951669772) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506840682651) (lf 125351036878859) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953559227) (lf 1026915279752036396) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034719) (lf 1008926169741606996) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244303) (lf 8781559983183671934988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 7305631313796454940698) (lf 2483200005)) (node (lf 12013887651) (lf 136348502523976) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 102261695397942) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 765688905285599240) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433745) (lf 3441009) (lf 7453250307880231714852) (lf 1433745)) (node (lf 26941055131685) (lf 1117018059967332359) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 1116994970222919738) (lf 121509793800333) (lf 121509793800333)) (node (lf 958563) (lf 882796790993436680) (lf 958563) (lf 958563))) (node (node (lf 10805764245) (lf 1116978477548142603) (lf 1044936280431722544) (lf 10805764245)) (node (lf 864788446912544912) (lf 1116978477548781596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 47834326425623) (lf 125351037141064) (lf 47834326425623) (lf 47834326425623)) (node (lf 1810621) (lf 5903633720499123699724) (lf 1810621) (lf 1810621))) (node (node (lf 1302559) (lf 5637586955) (lf 1302559) (lf 1302559)) (node (lf 11732417495893667069982) (lf 9150620983040286703660) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018337) (lf 1035951066443415638) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 828750302298767380) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4899086345) (lf 3424597) (lf 7305676349792728727578) (lf 4899086345)) (node (lf 125355869642914) (lf 9060401236) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630687948871) (lf 126450682888246) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 882786895388639240) (lf 1908841) (lf 1908841))) (node (node (lf 139277) (lf 3539321) (lf 6494019617145101828134) (lf 139277)) (node (lf 130303739125901) (lf 9150359765465805717532) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 105558754000960) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 891809487940616200) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 94567060389932) (lf 972881985465417790) (lf 50031738724379)) (node (lf 12550824083) (lf 94565113970732) (lf 12550824083) (lf 12550824083)) (node (lf 12691900403601495457864) (lf 1035951066443415624) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2105593) (lf 7010483400919983849484) (lf 2105593) (lf 2105593))) (node (node (lf 12819095707) (lf 102259413696523) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421857) (lf 105558888153140) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (node (lf 3408169) (lf 7453277320681902964756) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 286727) (lf 3522869) (lf 6493992586751244533782) (lf 286727)) (node (lf 12953329823) (lf 1026926274868150283) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 1117004865827602484) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 765696606900404250) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 81000834017453136398098442) (lf 3342687) (lf 8560027928508030550048) (lf 81000834017453136398098442)) (node (lf 7046750217) (lf 123154631229526) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 136347495612470) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093924) (lf 101165404733448) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161191059) (lf 774704907143184412) (lf 7453367402570055188518) (lf 14161191059)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 794697) (lf 1116998268757901376) (lf 794697) (lf 794697)) (node (lf 16712130791) (lf 972886377069330440) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 9328721972) (lf 7453376426261984362564) (lf 1286173)) (node (lf 1414164371814563866) (lf 1035922479140896812) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 990912328639266970) (lf 8486511192379956658252) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 882806691430170636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3375425) (lf 972878684648833046) (lf 1597579)) (node (lf 2885984291) (lf 123151745351691) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 1026943867054456884) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731273252903) (lf 909823889604427824) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253969) (lf 3506535) (lf 8191264183819008819232) (lf 253969)) (node (lf 90068884478223274941366282) (lf 1026943869403299936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982156300426) (lf 864793388674187322) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960527) (lf 792723697592205320) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537312403) (lf 85770967367708) (lf 1044936280029069354) (lf 10537312403)) (node (lf 3288719405) (lf 1008892084881113116) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623812) (lf 1116998268758081600) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445854497302812229816) (lf 6272559594774731063308) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506572230797) (lf 7113965579) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559197) (lf 1008900880974135340) (lf 12953559197) (lf 12953559197)) (node (lf 105784551419033653416149022) (lf 1026943867054456916) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 7453160227091591118868) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 6272631660065350516762) (lf 13221601413)) (node (lf 3557072931) (lf 112159514869836) (lf 3557072931) (lf 3557072931)) (node (lf 1026932878448541828) (lf 105558753935414) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608413863) (lf 891789696731021320) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695883) (lf 3391859) (lf 7453277329477995986980) (lf 1695883)) (node (lf 11068262641749675245580) (lf 126453166194790) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062962225558880396) (lf 1116994970223018042) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 999890383049900040) (lf 974931) (lf 974931))) (node (node (lf 14563942551) (lf 94567328546860) (lf 7305793455477668479024) (lf 14563942551)) (node (lf 105564995960976) (lf 981879282806980652) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151126) (lf 119852807929928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001663) (lf 6051225687487578062860) (lf 17249001663) (lf 17249001663))) (node (node (lf 6375612447) (lf 119852807667723) (lf 6375612447) (lf 6375612447)) (node (lf 12953575583) (lf 5637586996) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212121) (lf 1117018059967332438) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440925) (lf 8560009907512451268628) (lf 3440925) (lf 3440925)))) (node (node (node (lf 221195) (lf 3359063) (lf 7305703371390492999706) (lf 221195)) (node (lf 125355869642884) (lf 119856096297044) (lf 125355869642884) (lf 125355869642884)) (node (lf 113263053914246) (lf 112155958018102) (lf 113263053914246) (lf 113263053914246)) (node (lf 7047274597) (lf 999880487445102600) (lf 7047274597) (lf 7047274597))) (node (node (lf 3288604689) (lf 3391869) (lf 7305703377987562766374) (lf 3288604689)) (node (lf 103915728511117) (lf 864776894657511452) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 1026926274868215872) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 104465953177608) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590831888008332066826) (lf 1008900883591462956) (lf 999906881764573252) (lf 85232590831888008332066826)) (node (lf 1387172460461703188) (lf 9150422824656682041388) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 125351439925320) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 6272631652368769122316) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966841503) (lf 102260353220619) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 1035933474257109044) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024035) (lf 1117018059967381604) (lf 6913024035) (lf 6913024035)) (node (lf 3162411) (lf 1044936278552674324) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 7305658333195195957270) (lf 548883)) (node (lf 12953329821) (lf 1116998268757737483) (lf 12953329821) (lf 12953329821)) (node (lf 6644392003) (lf 125351037141044) (lf 6644392003) (lf 6644392003)) (node (lf 128108474425509) (lf 909811794976522266) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 95118293082253) (lf 3514795) (lf 8560036935707285307424) (lf 95118293082253)) (node (lf 7046832137) (lf 136348502523990) (lf 7046832137) (lf 7046832137)) (node (lf 7047028745) (lf 119853881704502) (lf 7047028745) (lf 7047028745)) (node (lf 16644907236) (lf 738678302235164680) (lf 16644907236) (lf 16644907236))) (node (node (lf 12013756563) (lf 85771235541020) (lf 7969903258232626429990) (lf 12013756563)) (node (lf 7449600047) (lf 1008892084880998428) (lf 7449600047) (lf 7449600047)) (node (lf 12396644405983100600336) (lf 105560230510656) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1693419988264583272) (lf 999910174259494920) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888187405) (lf 5637570571) (lf 8560262135479863541828) (lf 18143888187405)) (node (lf 105015911276715) (lf 918828887755554860) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 9150611993433217990732) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 999900281742016524) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7305793441184017317910) (lf 7158066364012550996100)) (node (lf 6644129827) (lf 125351037042699) (lf 6644129827) (lf 6644129827)) (node (lf 55530505183301) (lf 1035953265466703924) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 1103509465208782916) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647179) (lf 3441003) (lf 828753601907441700) (lf 647179)) (node (lf 102815948431523) (lf 1035951068926492768) (lf 102815948431523) (lf 102815948431523)) (node (lf 5167996941) (lf 918836583665827898) (lf 5167996941) (lf 5167996941)) (node (lf 16040911055) (lf 909817289648668680) (lf 16040911055) (lf 16040911055))) (node (node (lf 47830836371475) (lf 981870490002604060) (lf 8560181056392919564330) (lf 47830836371475)) (node (lf 4362477613) (lf 8486484144393913319452) (lf 4362477613) (lf 4362477613)) (node (lf 12544308436063486509076) (lf 1008918473160097864) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105581) (lf 7231790286609372577804) (lf 2105581) (lf 2105581))) (node (node (lf 103914386137229) (lf 136347495333899) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244535) (lf 8486484153190006341676) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 1117018059967332436) (lf 15101321435) (lf 15101321435)) (node (lf 3162391) (lf 828747003763834900) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3490125) (lf 6272640667264605274138) (lf 1105927)) (node (lf 6778363941) (lf 1008918476045942860) (lf 6778363941) (lf 6778363941)) (node (lf 1630279) (lf 105560230330422) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 1044912086343319560) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433759) (lf 3539315) (lf 909828290805055524) (lf 1433759)) (node (lf 1351104630041640972) (lf 1117019160754192486) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 8412724206189379584058) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 101166478606344) (lf 679987) (lf 679987))) (node (node (lf 14564139157) (lf 837764098019508268) (lf 7453376415266868084784) (lf 14564139157)) (node (lf 3959857203) (lf 94565113954348) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 7114244168) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577847487) (lf 828747003226963980) (lf 16577847487) (lf 16577847487))) (node (node (lf 4228112407) (lf 123154631229494) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 125351036895284) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 8486511200076538052698) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178785) (lf 828753600833699860) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1269899) (lf 3211609) (lf 909828290133966874) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 126452897726548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 112157300195382) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032807) (lf 747680004065902600) (lf 8121032807) (lf 8121032807))) (node (node (lf 11879456909) (lf 3506557) (lf 855785095410728998) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 1026906483658768412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 918839882737614912) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 118759604551688) (lf 958549) (lf 958549))) (node (node (lf 120407194837147) (lf 1035922479140667403) (lf 999907981276201030) (lf 120407194837147)) (node (lf 34638307581975) (lf 864785692227010604) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 136347495776328) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227907) (lf 828753600296828940) (lf 3227907) (lf 3227907))) (node (node (lf 35736342732817) (lf 1026922976333217803) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115557171361) (lf 5637734452) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 16443179016) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 7453367392674450538516) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 7305676347593705472022) (lf 1204357)) (node (lf 123708011454621) (lf 5637734411) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235326147) (lf 123151745466420) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229124) (lf 792724801734443046) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112710479093893) (lf 3424613) (lf 7453277327278972731424) (lf 112710479093893)) (node (lf 1333122667527831560) (lf 1008926169741606923) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 58829979607107) (lf 123152416636982) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545428901930) (lf 101165807435784) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 29139004465171) (lf 85770967253020) (lf 8560262118987189125158) (lf 29139004465171)) (node (lf 16040468655) (lf 1116978477548503068) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 8486484164185122619456) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456473) (lf 1044953867785797640) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1279039888305586188) (lf 119852807651339) (lf 8560262136579375169606) (lf 1279039888305586188)) (node (lf 855787295844221098) (lf 9150503889449974857772) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1008927827197264028) (lf 123151745466452) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293453) (lf 7453376395475658784780) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 6125039693076896153626) (lf 4630585349)) (node (lf 15235063971) (lf 126453166161992) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150469) (lf 1117019159478976564) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407277777123) (lf 693631310173929480) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 8560036937906308562980) (lf 81605370723245044590002182)) (node (lf 837765199746654346) (lf 1117015860944044043) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886871749) (lf 1008908577555415098) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944113) (lf 765703198936973320) (lf 7449944113) (lf 7449944113))) (node (node (lf 10256777031044682629126) (lf 1035913683047514123) (lf 891813893100847152) (lf 10256777031044682629126)) (node (lf 532529) (lf 1008892085552283676) (lf 532529) (lf 532529)) (node (lf 52232775720983) (lf 1117004865827602504) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 8191020978444014092300) (lf 2007261) (lf 2007261))) (node (node (lf 8117414157133615939732) (lf 4832280583) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356211743) (lf 8486511174787770613804) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070879) (lf 1035947767908483158) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 8559982885914686996500) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3260753) (lf 8781397861293667696666) (lf 581639)) (node (lf 55528894341157) (lf 112159515033676) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 5771952182) (lf 56630151028807) (lf 56630151028807)) (node (lf 8781695141208057757862) (lf 747678904554258440) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 3424633) (lf 8560172045895129923620) (lf 1187857)) (node (lf 97318390292621) (lf 774704901304713244) (lf 97318390292621) (lf 97318390292621)) (node (lf 909391) (lf 9150611983537613340730) (lf 909391) (lf 909391)) (node (lf 2007251) (lf 909820588183601160) (lf 2007251) (lf 2007251))) (node (node (lf 118759605059732) (lf 918828887084204043) (lf 8191264192615101841456) (lf 118759605059732)) (node (lf 3691405347) (lf 94563637575724) (lf 3691405347) (lf 3691405347)) (node (lf 53332287332425) (lf 1035947767908483144) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753999085758) (lf 8559982881516640485388) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10805829783) (lf 136348502523958) (lf 10805829783) (lf 10805829783)) (node (lf 1441187619047604256) (lf 1008908577555300404) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005191840) (lf 9150621008329054142554) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326241) (lf 8560036929110215540756) (lf 3326241) (lf 3326241)))) (node (node (node (lf 24740957921293) (lf 3440987) (lf 7453367395972985421850) (lf 24740957921293)) (node (lf 126455045701766) (lf 136347495596039) (lf 126455045701766) (lf 126455045701766)) (node (lf 5973286983) (lf 123151745450038) (lf 5973286983) (lf 5973286983)) (node (lf 860261) (lf 882787994900283400) (lf 860261) (lf 860261))) (node (node (lf 1543675923) (lf 9060139019) (lf 972878685722574886) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 8264979100320919928860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510207049) (lf 8486421113790339317824) (lf 6510207049) (lf 6510207049)) (node (lf 2023543) (lf 891817184522125320) (lf 2023543) (lf 2023543))) (node (node (lf 102815008776339) (lf 1116987274916986924) (lf 1071967774337515594) (lf 102815008776339)) (node (lf 93696104730988573316399126) (lf 864785693569187884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350171) (lf 1117004865827668044) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326211) (lf 8781397853597086302220) (lf 3326211) (lf 3326211))) (node (node (lf 10625756950164884652048) (lf 1116994970222805003) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197695649) (lf 125351037042740) (lf 141300197695649) (lf 141300197695649)) (node (lf 1035953273856082082) (lf 134703730999304) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457325) (lf 5903651740395191353366) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 7453205264187376533526) (lf 155653)) (node (lf 10805829789) (lf 105558753935371) (lf 10805829789) (lf 10805829789)) (node (lf 9445602264933595480224) (lf 112155958018100) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13134604255219359170628) (lf 1103466580496564236) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 80999653353768227677749252) (lf 3244383) (lf 6272631663363885400096) (lf 80999653353768227677749252)) (node (lf 7046750245) (lf 119856096297046) (lf 7046750245) (lf 7046750245)) (node (lf 5973286981) (lf 123151745466422) (lf 5973286981) (lf 5973286981)) (node (lf 860233) (lf 1044917583901540360) (lf 860233) (lf 860233))) (node (node (lf 10134659219) (lf 126452897726475) (lf 8560145025396877279270) (lf 10134659219)) (node (lf 4228259887) (lf 864776896133988380) (lf 4228259887) (lf 4228259887)) (node (lf 5167980561) (lf 1026926274868314176) (lf 5167980561) (lf 5167980561)) (node (lf 7986798647) (lf 972885277557686280) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539944263818) (lf 4832264199) (lf 7453367415764194721854) (lf 8043618172539944263818)) (node (lf 32439015923739) (lf 981879282807144492) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253867210) (lf 981896876067078220) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3277119) (lf 882806692101259286) (lf 1597575)) (node (lf 8265006124671624773776) (lf 119856096297032) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235375299) (lf 1035947767908483124) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103492970520854566) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 3408231) (lf 7305793446681575456800) (lf 7527046286980976582794)) (node (lf 58827831894059) (lf 119856096428122) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221763) (lf 126450951569462) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307430383788) (lf 999887084514967560) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10182836931262867980292) (lf 85770967351324) (lf 7453277332776530870314) (lf 10182836931262867980292)) (node (lf 16040452263) (lf 1008892084881096732) (lf 16040452263) (lf 16040452263)) (node (lf 119860928987282) (lf 9150593972437638709312) (lf 119860928987282) (lf 119860928987282)) (node (lf 136904835801273) (lf 5903624713299868942348) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86322065875085) (lf 125353654517812) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 94565114216492) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 1026940568519524436) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260687) (lf 8560262104693537964044) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 7453205266386399789082) (lf 4630683653)) (node (lf 15235113123) (lf 136347495497739) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 1116994970222805046) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 792710503452475400) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695889) (lf 3457393) (lf 828759099465662500) (lf 1695889)) (node (lf 26941055131661) (lf 1117018059967332363) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 8265060181606887161914) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 891803990382395400) (lf 958547) (lf 958547))) (node (node (lf 12416376981) (lf 1116978478823964700) (lf 1071957878195994672) (lf 12416376981)) (node (lf 105564995961004) (lf 864785690750517292) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 126450682986568) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153055660864929980) (lf 6272568601973985820684) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 2214846491) (lf 9328820278) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 1116987273641803820) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338081) (lf 123152416637014) (lf 6510338081) (lf 6510338081)) (node (lf 3277083) (lf 7010483405318030360596) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205138888510980100) (lf 3473749) (lf 7453250302382673575962) (lf 9740205138888510980100)) (node (lf 1026915284114751620) (lf 5772050443) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 7114129462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274597) (lf 891794094777597960) (lf 7047274597) (lf 7047274597))) (node (node (lf 2214731785) (lf 3187075) (lf 828755801064947750) (lf 2214731785)) (node (lf 103915728511141) (lf 85766739230748) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 105558888218688) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 909823886718533640) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 94567328825388) (lf 1044939579503476798) (lf 50031738740763)) (node (lf 102266595197074) (lf 1116987273641377836) (lf 102266595197074) (lf 102266595197074)) (node (lf 12691900407449987498056) (lf 123152416637000) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105569) (lf 7305631306099873546252) (lf 2105569) (lf 2105569))) (node (node (lf 14966579355) (lf 102263910105146) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 981890277923356724) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 9150621011627589025888) (lf 6913040483) (lf 6913040483)) (node (lf 3424553) (lf 891813891221798932) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 7453223278585886048278) (lf 155659)) (node (lf 15100813471) (lf 1035933474257109003) (lf 15100813471) (lf 15100813471)) (node (lf 4765294659) (lf 5772050484) (lf 4765294659) (lf 4765294659)) (node (lf 13134604255219358924836) (lf 1103475377529241626) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 81000834017453136196747268) (lf 3408225) (lf 828753601639006240) (lf 81000834017453136196747268)) (node (lf 3288637449) (lf 126452897726550) (lf 3288637449) (lf 3288637449)) (node (lf 57729259970569) (lf 1008926169741606966) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638249700) (lf 891797393312530440) (lf 15638249700) (lf 15638249700))) (node (node (lf 10403111059) (lf 85765396856843) (lf 7453376409769309945894) (lf 10403111059)) (node (lf 7449468971) (lf 85767544700956) (lf 7449468971) (lf 7449468971)) (node (lf 6510157841) (lf 981890277923536960) (lf 6510157841) (lf 6510157841)) (node (lf 2023655) (lf 999907975236206600) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 112155286732811) (lf 7969885260326791331908) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 94565114118188) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999919527894007962) (lf 1008918473831350348) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227913) (lf 891813890684928012) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3408193) (lf 999900282413105174) (lf 1335443)) (node (lf 6644080675) (lf 123154631229512) (lf 6644080675) (lf 6644080675)) (node (lf 55530505150531) (lf 1035951066443415604) (lf 55530505150531) (lf 55530505150531)) (node (lf 56631493189671) (lf 1044931878425788464) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 3539303) (lf 8781559994178788212768) (lf 385041)) (node (lf 90068884532267570048622602) (lf 1026943867054456843) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981897982089117834) (lf 864793388808405050) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960495) (lf 101166075904008) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537312389) (lf 85767678558219) (lf 7453340383171314171946) (lf 10537312389)) (node (lf 4362477615) (lf 85769021210652) (lf 4362477615) (lf 4362477615)) (node (lf 12544308436063486623764) (lf 112155823800392) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9187586568371679461560) (lf 6493920523659648335884) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88521223348365) (lf 9329000500) (lf 88521223348365) (lf 88521223348365)) (node (lf 12684992669) (lf 1026915279752052780) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756454942) (lf 1035951066443415636) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195157) (lf 6051225691885624573972) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 6493992588950267789338) (lf 11074183301)) (node (lf 29140078338083) (lf 981896874993221643) (lf 29140078338083) (lf 29140078338083)) (node (lf 125357547602052) (lf 105558888153142) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407143526599) (lf 909804095508938760) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302663) (lf 3424627) (lf 7969786163542802956324) (lf 1302663)) (node (lf 1351106279510458404) (lf 1117019159478976519) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062970472097464460) (lf 1008908577555529786) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974899) (lf 1044926379994693640) (lf 974899) (lf 974899))) (node (node (lf 14564139159) (lf 94567060127788) (lf 7453367408067613327408) (lf 14564139159)) (node (lf 105564995944592) (lf 1008900880973856812) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 123151745466440) (lf 1777753) (lf 1777753)) (node (lf 17248936127) (lf 6125012663782550487052) (lf 17248936127) (lf 17248936127))) (node (node (lf 2080595991) (lf 119856096297014) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 5771804724) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 126450951569494) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473693) (lf 7305649324896429572116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 352267) (lf 3408215) (lf 7453277323980437848090) (lf 352267)) (node (lf 3691307043) (lf 123154362794068) (lf 3691307043) (lf 3691307043)) (node (lf 1035941177349128326) (lf 981896874993221686) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032807) (lf 1044916484389896200) (lf 8121032807) (lf 8121032807))) (node (node (lf 270353) (lf 3416479) (lf 7453277330577507614758) (lf 270353)) (node (lf 130304007577741) (lf 85766739247132) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1035933474257174592) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 107764488110088) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897477251082) (lf 1008900880973791243) (lf 1071964475802632260) (lf 85232590957989897477251082)) (node (lf 11363716796102272647188) (lf 864785691287486508) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 1117018059967332424) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 7010501415318493364236) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 102263910219834) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 105560230330420) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181459523) (lf 1117019159479009382) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 1071957876316946452) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 7453232285785140805654) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 112159246352456) (lf 15100813469) (lf 15100813469)) (node (lf 13356277955) (lf 7114227764) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 1103492969715548186) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112710479126669) (lf 3539297) (lf 8781397864592202580000) (lf 112710479126669)) (node (lf 1333091880531165192) (lf 136347495612427) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 1663051) (lf 1117012562409111606) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 747685501624123400) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161240211) (lf 837755296490422283) (lf 8191264187117543702566) (lf 14161240211)) (node (lf 11879702699) (lf 1026906483658915868) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1116998268757917760) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 1044946171204288520) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1279039888305635348) (lf 9328820276) (lf 8781695121958818873412) (lf 1279039888305635348)) (node (lf 105015911276699) (lf 8043699245025388494892) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305037) (lf 9150621000632472748108) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 7453340366678639755276) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3522881) (lf 7969885235038023893014) (lf 872488965)) (node (lf 11208532131) (lf 125353654517832) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 125351439925300) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 1103509465343000646) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385031) (lf 3457387) (lf 7305658340891777351716) (lf 385031)) (node (lf 102816082649251) (lf 123152416636939) (lf 102816082649251) (lf 102816082649251)) (node (lf 5167947789) (lf 102260219117626) (lf 5167947789) (lf 5167947789)) (node (lf 16040911023) (lf 972867685371379720) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832446984211) (lf 1008892087498440732) (lf 7969903260431649685546) (lf 47832446984211)) (node (lf 401453) (lf 9150566931048665137180) (lf 401453) (lf 401453)) (node (lf 48934106587207) (lf 1026932871938015304) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105565) (lf 7305577262904345001996) (lf 2105565) (lf 2105565))) (node (node (lf 121506572181645) (lf 136348770959412) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244527) (lf 981879283881033772) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321423) (lf 1117019159478976596) (lf 15101321423) (lf 15101321423)) (node (lf 3211543) (lf 7010456383720266088468) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73735) (lf 3178833) (lf 828753601236353050) (lf 73735)) (node (lf 3557072901) (lf 1026932871938015243) (lf 3557072901) (lf 3557072901)) (node (lf 43435608825923) (lf 1116998268757737526) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407143297191) (lf 675621309442588680) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 3252619) (lf 1044936279626416164) (lf 1695903)) (node (lf 1351106279510409228) (lf 136348502524010) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 647243) (lf 8486511182484352008250) (lf 647243) (lf 647243)) (node (lf 13651122103079349665842) (lf 855777391849848840) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14564139169) (lf 864785690750451723) (lf 7969885249331675054128) (lf 14564139169)) (node (lf 3557187619) (lf 1116987273641361452) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348809) (lf 136347495612488) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577716415) (lf 7010456379322219577356) (lf 16577716415) (lf 16577716415))) (node (node (lf 6375596055) (lf 126453166161974) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 7113982004) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345441441) (lf 9150593986731289870426) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211553) (lf 7305658332095684329492) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1400971) (lf 3277145) (lf 999900282681540634) (lf 1400971)) (node (lf 127005338427555) (lf 126450682986507) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 1117004865827602486) (lf 4899528773) (lf 4899528773)) (node (lf 7047274569) (lf 765694402843820040) (lf 7047274569) (lf 7047274569))) (node (node (lf 11879587985) (lf 3539325) (lf 882806693175001126) (lf 11879587985)) (node (lf 8707709976289488486564) (lf 85769020948508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978770998051014) (lf 918839882871832640) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 958517) (lf 122058139484168) (lf 958517) (lf 958517))) (node (node (lf 102814874558611) (lf 94565113888779) (lf 1044943977549987910) (lf 102814874558611)) (node (lf 65424633159703) (lf 8043645201829859950636) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558295504352788506) (lf 981896874993287244) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 7305658327697637818380) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293661) (lf 1026922978950807610) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557105825) (lf 5771952180) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 108859503460360) (lf 15369789603) (lf 15369789603)) (node (lf 3375405) (lf 7969885233938512265236) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 7453250300183650320406) (lf 1335429)) (node (lf 12953329809) (lf 9328820296) (lf 12953329809) (lf 12953329809)) (node (lf 13624729795) (lf 7114244148) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 101166210785318) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552966797) (lf 3457381) (lf 882806692772347936) (lf 112711552966797)) (node (lf 1400875) (lf 1008926172627337306) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 1117015860944044086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 882793492458504200) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46732801122323) (lf 85766739034123) (lf 8560289140584953397286) (lf 46732801122323)) (node (lf 11745452199) (lf 918820091662532636) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 981890278997311552) (lf 6107586627) (lf 6107586627)) (node (lf 136905775456441) (lf 1071975465952673800) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88521223397525) (lf 119856096297012) (lf 8781695123058330501190) (lf 88521223397525)) (node (lf 855787295844221082) (lf 94563772039212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 125351037157460) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 7969885229540465754124) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 6272613645666841002010) (lf 1409392645)) (node (lf 11476983971) (lf 7114129419) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 136347495776308) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643271) (lf 720652908340805640) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187979) (lf 3342703) (lf 8781397866791225835556) (lf 1187979)) (node (lf 837764100167843978) (lf 1117015862219309152) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 1026922976333332538) (lf 112713566560397) (lf 112713566560397)) (node (lf 909361) (lf 792724797103849480) (lf 909361) (lf 909361))) (node (node (lf 10256777044239291965446) (lf 85771235967004) (lf 909828291610361904) (lf 10256777044239291965446)) (node (lf 4362477585) (lf 9150593952646429409308) (lf 4362477585) (lf 4362477585)) (node (lf 65426915254343) (lf 5772050504) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007229) (lf 8559955859918876213260) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615939724) (lf 9060286518) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 34638576148527) (lf 1008900881645305900) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708908190) (lf 119853881704534) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 6051252713483388846100) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3342673) (lf 6494019610548032061466) (lf 1237127)) (node (lf 125905692565667) (lf 1117004865827602439) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 119852807815222) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 792714901499052040) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140957193) (lf 3449251) (lf 7969885242734605287460) (lf 1140957193)) (node (lf 130304007577771) (lf 774704902646890524) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 9150620990736868098106) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 1044928579017981960) (lf 2007219) (lf 2007219))) (node (node (lf 118759605141654) (lf 918828891312324652) (lf 8560199074089963962416) (lf 118759605141654)) (node (lf 3959840803) (lf 94563771793452) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769429) (lf 119853881704520) (lf 66526963769429) (lf 66526963769429)) (node (lf 140753998954686) (lf 6051252709085342334988) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 12819112095) (lf 136347495350283) (lf 12819112095) (lf 12819112095)) (node (lf 175926222913568) (lf 1116994970222805044) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564941984) (lf 1117012562409242714) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227943) (lf 8781397857995132813332) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42333143965709) (lf 3473755) (lf 7453376403172240179226) (lf 42333143965709)) (node (lf 126455515504774) (lf 136348502523988) (lf 126455515504774) (lf 126455515504774)) (node (lf 7047028807) (lf 125351037141046) (lf 7047028807) (lf 7047028807)) (node (lf 8121032805) (lf 891795194289242120) (lf 8121032805) (lf 8121032805))) (node (node (lf 1812111379) (lf 9060286475) (lf 999900283486847014) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 8412553052910864777244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 647241) (lf 9150503900445091135552) (lf 647241) (lf 647241)) (node (lf 8121147495) (lf 909831583300042760) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073901723) (lf 3624304651) (lf 999917876880851032) (lf 120409073901723)) (node (lf 16711688377) (lf 9150449846254446313516) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 1008918473160179788) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 828755799320117260) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225564) (lf 1116994971498381370) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197630113) (lf 126450682888244) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 134704670638088) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 6051225692985136201750) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 6125057705276382412822) (lf 286725)) (node (lf 106113677910173) (lf 105558888153099) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933327044768) (lf 1008918473160097844) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13134604255219359170596) (lf 1103490769752735756) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 81000833945388945089052676) (lf 3277151) (lf 7305649331493499338784) (lf 81000833945388945089052676)) (node (lf 3288653833) (lf 123154362794070) (lf 3288653833) (lf 3288653833)) (node (lf 7047028805) (lf 125351037157430) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 720660604922314760) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403094675) (lf 136348502523915) (lf 8781505954281794551846) (lf 10403094675)) (node (lf 7449485359) (lf 8265006121918684200988) (lf 7449485359) (lf 7449485359)) (node (lf 794701) (lf 1035933474257272896) (lf 794701) (lf 794701)) (node (lf 7986667575) (lf 1044942872669356040) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 9060286516) (lf 8560181067388035842110) (lf 8043618171440365453450)) (node (lf 1414164371814629418) (lf 1008900880974020652) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253867162) (lf 9150566957436944203852) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 7305703363693911605260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3309887) (lf 891813891356016662) (lf 1204363)) (node (lf 1335331) (lf 123151745351687) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 119853881704500) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 1071947978631921702) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980775231620) (lf 3424615) (lf 8560172043696106668064) (lf 7527046286980775231620)) (node (lf 58827831861283) (lf 1117012562409111563) (lf 58827831861283) (lf 58827831861283)) (node (lf 8043708269824413548682) (lf 1117019159478976566) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 1044923081459761160) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 85767544340491) (lf 909828291207708714) (lf 10182981046450943836164)) (node (lf 16040583343) (lf 1116978477548601372) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 9150611986836148224064) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812360920) (lf 6051198665889813790732) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506572230805) (lf 126450682724363) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107357) (lf 1116987273641623596) (lf 12685107357) (lf 12685107357)) (node (lf 53332690001951) (lf 1035947767908483156) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293455) (lf 5682272796012252938260) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 8560009910810986151962) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 136348770959432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125358017388738) (lf 105557948629046) (lf 125358017388738) (lf 125358017388738)) (node (lf 135805324288199) (lf 101164465094664) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302667) (lf 3482023) (lf 7010555471708161441828) (lf 1302667)) (node (lf 24741897609229) (lf 1117018061242564708) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 9150503897146556252218) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958515) (lf 909818389160312840) (lf 958515) (lf 958515))) (node (node (lf 14563860629) (lf 94567060111404) (lf 7305766433879904206896) (lf 14563860629)) (node (lf 97318457409680) (lf 94562832252972) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426780905495) (lf 7114227784) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001711) (lf 7305586270103599759372) (lf 17249001711) (lf 17249001711))) (node (node (lf 2214846487) (lf 5771804683) (lf 2214846487) (lf 2214846487)) (node (lf 12953575611) (lf 4832280628) (lf 12953575611) (lf 12953575611)) (node (lf 6510288929) (lf 1117015860944044118) (lf 6510288929) (lf 6510288929)) (node (lf 3293467) (lf 7305631310497920057364) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1138699) (lf 3490133) (lf 8191120065332397817882) (lf 1138699)) (node (lf 125355399856260) (lf 9328836692) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 136347495497782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 909808493555515400) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 3219847) (lf 7453250308979743342630) (lf 3288473609)) (node (lf 97318390243469) (lf 1026906483658752028) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 981890277923422272) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 972874282441244680) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 981879282806915083) (lf 891820490707484740) (lf 50031738707987)) (node (lf 29140480991253) (lf 837764093523214380) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950553) (lf 1117015860944044104) (lf 16711950553) (lf 16711950553)) (node (lf 2105537) (lf 7453205258689818394636) (lf 2105537) (lf 2105537))) (node (node (lf 12819095703) (lf 918836583665713163) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 1008911876090232884) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 1117015860944126048) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 909828289731313684) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286731) (lf 3408183) (lf 6494001593950499291158) (lf 286731)) (node (lf 123708011454623) (lf 105560230330379) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 119852807913524) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132963) (lf 134702523695130) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 86321394720901) (lf 3440993) (lf 7305658338692754096160) (lf 86321394720901)) (node (lf 7046832165) (lf 126450683002891) (lf 7046832165) (lf 7046832165)) (node (lf 7047159881) (lf 1026940568519524406) (lf 7047159881) (lf 7047159881)) (node (lf 136355080093924) (lf 909811792090447880) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 12013723795) (lf 85771235524636) (lf 7969885243834116915238) (lf 12013723795)) (node (lf 4228243495) (lf 85767678918684) (lf 4228243495) (lf 4228243495)) (node (lf 598033) (lf 1008911876090413120) (lf 598033) (lf 598033)) (node (lf 2039929) (lf 1044943972181000200) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 112159514787892) (lf 8560181070686570725444) (lf 18143888236557)) (node (lf 105016045559979) (lf 1116987273641525292) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305051) (lf 9150593979034708475980) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 909828289194442764) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3440961) (lf 1044936278686892054) (lf 1597587)) (node (lf 2886000675) (lf 125351037042695) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 123152416636980) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 1103492972131467326) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 3359083) (lf 6272640672762163413028) (lf 253963)) (node (lf 90068884532267569981440010) (lf 1035951068658057312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 8265006138411358617658) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 882795691481792520) (lf 7449927727) (lf 7449927727))) (node (node (lf 85771907383428) (lf 85771235803164) (lf 7453367404769078444074) (lf 85771907383428)) (node (lf 401455) (lf 1116978477548617756) (lf 401455) (lf 401455)) (node (lf 102762974708232082422267924) (lf 112155958018120) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3113076) (lf 828743704692031500) (lf 3113076) (lf 3113076))) (node (node (lf 103914654638221) (lf 136347495333895) (lf 103914654638221) (lf 103914654638221)) (node (lf 864795044787617948) (lf 1116987273641639980) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913153249393488019486) (lf 123152416637012) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227925) (lf 6125012668180596998164) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 7453223280784909303834) (lf 13221666949)) (node (lf 55528894275619) (lf 981896878281670732) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 981890277923356726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526567) (lf 972854491231649800) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433735) (lf 3473779) (lf 8560081973902582349860) (lf 1433735)) (node (lf 11068262641749675245580) (lf 1117019160485757030) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 1116994970223034426) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 1071947978161569800) (lf 811091) (lf 811091))) (node (node (lf 12416458901) (lf 94567328563244) (lf 7969876242132420296752) (lf 12416458901)) (node (lf 1466419) (lf 1026915279751774252) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 125351037157448) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248805055) (lf 6272586616372495335436) (lf 17248805055) (lf 17248805055))) (node (node (lf 4228112411) (lf 123154362794038) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 119852807667764) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490649) (lf 1117019159478976598) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490077) (lf 7453223277486374420500) (lf 3490077) (lf 3490077)))) (node (node (node (lf 614411) (lf 3424599) (lf 882806692369694746) (lf 614411)) (node (lf 3691372583) (lf 123154631229524) (lf 3691372583) (lf 3691372583)) (node (lf 126457193447558) (lf 1008918473160097846) (lf 126457193447558) (lf 126457193447558)) (node (lf 7047274569) (lf 1071938082556772360) (lf 7047274569) (lf 7047274569))) (node (node (lf 401425) (lf 3441021) (lf 7969786164642314584102) (lf 401425)) (node (lf 103915460010125) (lf 981870486713974812) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 105560230395968) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 108863999754248) (lf 991349) (lf 991349))) (node (node (lf 85232590957989897410068490) (lf 1008900883859898412) (lf 909835988728627270) (lf 85232590957989897410068490)) (node (lf 1387172460461588500) (lf 7527136367765052981292) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558297154224275530) (lf 126450951569480) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162371) (lf 7305649320498383061004) (lf 3162371) (lf 3162371))) (node (node (lf 35736342749213) (lf 981886979388424203) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744801) (lf 1116998268757737524) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181459491) (lf 134700106678280) (lf 7181459491) (lf 7181459491)) (node (lf 3244331) (lf 7453340371076686266388) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 8560036930209727168534) (lf 1106053)) (node (lf 106113677893777) (lf 5637734407) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713411) (lf 136347495596084) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 1103500666297057306) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552868493) (lf 3375461) (lf 828755800662294560) (lf 112711552868493)) (node (lf 1333122667527847972) (lf 136348770959446) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 58829979623499) (lf 1026943867054456886) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 765699900402040840) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7748434236364146507923) (lf 837755301926486044) (lf 8560199068592405823526) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 1035913683047874588) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 8265123235300205346880) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988130267224) (lf 1071967769371164680) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1279039888305635340) (lf 5771788299) (lf 8560199086184591867974) (lf 1279039888305635340)) (node (lf 105015911211163) (lf 8265060173910305767468) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 1117004865827848268) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 7305793435686459179020) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 8560181045397803286550) (lf 1409359877)) (node (lf 11476967587) (lf 126452897726536) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 1117018059967332404) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 1103509465611436106) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385055) (lf 3539307) (lf 7453232293481722200100) (lf 385055)) (node (lf 6862972516324592599178) (lf 123154631311456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 102260353335354) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407076245678) (lf 1044925280483049480) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 47832447049751) (lf 1008892084880637963) (lf 8560199070791429079082) (lf 47832447049751)) (node (lf 35737416605713) (lf 8412724189696705167388) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106587159) (lf 1035940071326974024) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105533) (lf 7453151215494289850380) (lf 2105533) (lf 2105533))) (node (node (lf 6936696433977169445004) (lf 102263909990454) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356244511) (lf 9150566939844758159404) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321375) (lf 136347495776340) (lf 15101321375) (lf 15101321375)) (node (lf 3227927) (lf 7305604288900155785236) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3211601) (lf 7305658335394219212826) (lf 188423)) (node (lf 6778429477) (lf 1035940071326973963) (lf 6778429477) (lf 6778429477)) (node (lf 47833655337027) (lf 112155286896694) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394310) (lf 693635708220506120) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695919) (lf 3375481) (lf 7305766427282834440228) (lf 1695919)) (node (lf 97318390292645) (lf 136347495776267) (lf 97318390292645) (lf 97318390292645)) (node (lf 647239) (lf 1008908578226700346) (lf 647239) (lf 647239)) (node (lf 2023669) (lf 882798990016725000) (lf 2023669) (lf 2023669))) (node (node (lf 101165808402580) (lf 94567060275244) (lf 8560181059691454447664) (lf 101165808402580)) (node (lf 3557187603) (lf 864785690750533676) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769431) (lf 1008926169741606984) (lf 66526963769431) (lf 66526963769431)) (node (lf 16040845503) (lf 7305604284502109274124) (lf 16040845503) (lf 16040845503))) (node (node (lf 6375858207) (lf 9060565046) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 136347495350324) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564942040) (lf 1026940568922259546) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244321) (lf 7453232284685629177876) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1663115) (lf 3359067) (lf 7453340374375221149722) (lf 1663115)) (node (lf 95668720124038) (lf 7114227723) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933166964805) (lf 5772050486) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032805) (lf 792716001010696200) (lf 8121032805) (lf 8121032805))) (node (node (lf 96767761850508) (lf 3383707) (lf 891813892429758502) (lf 96767761850508)) (node (lf 8707655931444491223180) (lf 1116978477548355612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231113) (lf 8265060184905422045248) (lf 5302231113) (lf 5302231113)) (node (lf 2040053) (lf 127555697704968) (lf 2040053) (lf 2040053))) (node (node (lf 120407060603027) (lf 1116987273641295879) (lf 1071965575314260038) (lf 120407060603027)) (node (lf 11437512784544503578662) (lf 8265006130714777223212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350227) (lf 1008918473160163404) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293443) (lf 7453232280287582666764) (lf 3293443) (lf 3293443))) (node (node (lf 53330676293649) (lf 1035930175722176523) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288670369) (lf 119852807815220) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 134703462531080) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 8560181044298291658772) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 828759098526138390) (lf 1597573)) (node (lf 15100813457) (lf 9060401224) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 136347495612468) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 134702523793446) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 6346382602072256233604) (lf 3506533) (lf 891813892027105312) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 1026940568519524363) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 1035953265466703926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 891800691847462920) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004465157) (lf 85771235688476) (lf 8781695105466144456742) (lf 29139004465157)) (node (lf 12819226795) (lf 8265060165114212745244) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 9150566950839874437184) (lf 6107586579) (lf 6107586579)) (node (lf 136905775325369) (lf 1071984262045827080) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521223397517) (lf 123154362794036) (lf 8781695125257353756746) (lf 88521223397517)) (node (lf 855787295844155546) (lf 981879282807242796) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034775) (lf 7114244180) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 8560181039900245147660) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 828750302701420570) (lf 2483134469)) (node (lf 12013854883) (lf 9329000520) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 102259413696566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643239) (lf 738667307118723080) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187975) (lf 3375473) (lf 6494019616045590200356) (lf 1187975)) (node (lf 837765199679471754) (lf 1035953265466703883) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793849485) (lf 1035930175722291258) (lf 121509793849485) (lf 121509793849485)) (node (lf 860209) (lf 101166210138120) (lf 860209) (lf 860209))) (node (node (lf 84023517546408279781031942) (lf 1116978477548142599) (lf 972878686393663536) (lf 84023517546408279781031942)) (node (lf 106114751783085) (lf 9150611967044938924060) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 119852807913544) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 8781316788803793485836) (lf 1941725) (lf 1941725))) (node (node (lf 8117414155484147122316) (lf 4832280587) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 34638576148511) (lf 9150593961442522431532) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 1117012562409111638) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 6125039689778361270292) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1368199) (lf 3375445) (lf 828755800259641370) (lf 1368199)) (node (lf 125905692565637) (lf 1117004865827602443) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151012419) (lf 123151745351734) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870068535266164902) (lf 101165002031112) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 3473785) (lf 8560181053094384680996) (lf 2214731789)) (node (lf 95119232770189) (lf 8264916049926136627228) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1116994970223198266) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 101166881308680) (lf 2023651) (lf 2023651))) (node (node (lf 118759605141652) (lf 94563637493771) (lf 8781560002974881234992) (lf 118759605141652)) (node (lf 3959840787) (lf 981879282806997036) (lf 3959840787) (lf 3959840787)) (node (lf 66526426865737) (lf 1117012562409111624) (lf 66526426865737) (lf 66526426865737)) (node (lf 140753462083774) (lf 6125039685380314759180) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 14966595743) (lf 136348770959414) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421881) (lf 105557948629044) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564909216) (lf 8486529217773582450784) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260711) (lf 7453250299084138692628) (lf 3260711) (lf 3260711)))) (node (node (node (lf 24740957888517) (lf 3490139) (lf 7969885237237047148570) (lf 24740957888517)) (node (lf 1035923583015338118) (lf 136347495596043) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528713) (lf 7114227766) (lf 4899528713) (lf 4899528713)) (node (lf 7047258185) (lf 909809593067159560) (lf 7047258185) (lf 7047258185))) (node (node (lf 3422724115) (lf 112159246352395) (lf 1044936279760633894) (lf 3422724115)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 794703) (lf 105558888316992) (lf 794703) (lf 794703)) (node (lf 8121147479) (lf 972881979022753800) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 9328574516) (lf 1044957171689521246) (lf 120409073868947)) (node (lf 16644571321) (lf 918828887084433452) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066907) (lf 1117004865827684428) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 7010528436916257636364) (lf 3449251) (lf 3449251))) (node (node (lf 87046201075363972919820304) (lf 105562176553024) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7121298999747529801888) (lf 7114129460) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731139264581) (lf 134705744510984) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522861) (lf 6272586621870053474326) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 6272631657866327261206) (lf 548869)) (node (lf 123705863954589) (lf 1008911878707740736) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602263833815416992) (lf 1026932871938015284) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678058756990325784612) (lf 1103490770423824406) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 7453223284083444187168) (lf 81000834017446539126980612)) (node (lf 7046832167) (lf 123151745466379) (lf 7046832167) (lf 7046832167)) (node (lf 4899512329) (lf 7114244150) (lf 4899512329) (lf 4899512329)) (node (lf 136355080093924) (lf 747682203089190920) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 12013707411) (lf 774704900767711243) (lf 7305793449980110340134) (lf 12013707411)) (node (lf 3154468903) (lf 8412580074508629049372) (lf 3154468903) (lf 3154468903)) (node (lf 630801) (lf 105560230494272) (lf 630801) (lf 630801)) (node (lf 2040055) (lf 909835981346619400) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539877081226) (lf 4832264203) (lf 8560199081786545356862) (lf 8043618172539877081226)) (node (lf 1414164371814629402) (lf 1026915279751938092) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253801626) (lf 8412724216084984234060) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178761) (lf 7453277316283856453644) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3350935) (lf 909828289865531414) (lf 1335435)) (node (lf 2617548835) (lf 123154362794056) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 1117012562409111604) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616103) (lf 1103492970789290026) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 139275) (lf 3457383) (lf 8560181050895361425440) (lf 139275)) (node (lf 90067113590792198824411146) (lf 1117012563684425818) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927853687049044106) (lf 136347495776310) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960551) (lf 747687700647411720) (lf 7449960551) (lf 7449960551))) (node (node (lf 10182981059645083369476) (lf 85771235786780) (lf 999900283755282474) (lf 10182981059645083369476)) (node (lf 1450033) (lf 981870486714236956) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 9150620994035402981440) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812360888) (lf 6124985642184786214924) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186381) (lf 126453166161972) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559213) (lf 981879282807259180) (lf 12953559213) (lf 12953559213)) (node (lf 52232909938767) (lf 1117012562409111636) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 5903633724897170210836) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 6125057707475405668378) (lf 11074117765)) (node (lf 1351717) (lf 112159514853452) (lf 1351717) (lf 1351717)) (node (lf 112163408068740) (lf 918839882200645686) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805324288167) (lf 882782497342062600) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1433739) (lf 3359091) (lf 7305703376888051138596) (lf 1433739)) (node (lf 26941055082509) (lf 126450951569419) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 1008908577555513402) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 972868784883023880) (lf 974947) (lf 974947))) (node (node (lf 12416458903) (lf 94561490010123) (lf 7453340386469849055280) (lf 12416458903)) (node (lf 864788446912544912) (lf 94563637559340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151174) (lf 136347495596104) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001695) (lf 7453160222693544607756) (lf 17249001695) (lf 17249001695))) (node (node (lf 4228128799) (lf 9328836662) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 112155286749236) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315872) (lf 1035953265466703958) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375389) (lf 7453205263087864905748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 106507) (lf 3539285) (lf 8781415875692177211418) (lf 106507)) (node (lf 1026915284114751620) (lf 119852807913483) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 112155823800374) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 972858889278226440) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 139273) (lf 3375485) (lf 828759099599880230) (lf 139273)) (node (lf 130304007577765) (lf 1116978477548339228) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 1008911876090298432) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 1044931877552914440) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 981879286095626284) (lf 909834889216999492) (lf 85231410240267290920763402)) (node (lf 1387172460461703204) (lf 8264979109117012951084) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16644833497) (lf 1035953265466703944) (lf 16644833497) (lf 16644833497)) (node (lf 17249018081) (lf 8560009903114404757516) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579351) (lf 102260219002891) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744825) (lf 1026926274868150324) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181492323) (lf 9150621013826612281444) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 972878684514615316) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 828753600967917590) (lf 286739)) (node (lf 10805813393) (lf 1116998269764829248) (lf 10805813393) (lf 10805813393)) (node (lf 5033746499) (lf 123151745450036) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 1103490770692259866) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 95117487743109) (lf 3490145) (lf 7453232291282698944544) (lf 95117487743109)) (node (lf 7046733833) (lf 9329000534) (lf 7046733833) (lf 7046733833)) (node (lf 5973286921) (lf 1035947767908483126) (lf 5973286921) (lf 5973286921)) (node (lf 16644907238) (lf 972862187813158920) (lf 16644907238) (lf 16644907238))) (node (node (lf 14161207443) (lf 85765531074571) (lf 8560181054193896308774) (lf 14161207443)) (node (lf 7449468967) (lf 981870486714122268) (lf 7449468967) (lf 7449468967)) (node (lf 794641) (lf 1026926274868330560) (lf 794641) (lf 794641)) (node (lf 13872496543863466164312) (lf 972888576092618760) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15944730714125) (lf 9060384820) (lf 8560199085085080240196) (lf 15944730714125)) (node (lf 105016045559963) (lf 918828887621337132) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853197) (lf 1026932872340865100) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 972878683977744396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3473729) (lf 7453340372176197894166) (lf 1597603)) (node (lf 6644097059) (lf 125353386082376) (lf 6644097059) (lf 6644097059)) (node (lf 46734412161093) (lf 1117015860944044084) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427854647335) (lf 1103490773510832196) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385035) (lf 3391851) (lf 6494001601647080685604) (lf 385035)) (node (lf 102816082665643) (lf 1035951066443415563) (lf 102816082665643) (lf 102816082665643)) (node (lf 5167996997) (lf 9150449853951027707962) (lf 5167996997) (lf 5167996997)) (node (lf 13503516619794991923246) (lf 891802890870751240) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 981870486713761803) (lf 8560172049193664806954) (lf 1237015)) (node (lf 4362477615) (lf 8265123215508996046876) (lf 4362477615) (lf 4362477615)) (node (lf 12544308434414017740820) (lf 981896874993221704) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105589) (lf 7010429357724455305228) (lf 2105589) (lf 2105589))) (node (node (lf 121506840682637) (lf 136348502523956) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 8265123224305089069100) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1117015860944044116) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277077) (lf 6272586620770541846548) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 8560027925209495666714) (lf 13221798021)) (node (lf 3557138469) (lf 1008918475777507404) (lf 3557138469) (lf 3557138469)) (node (lf 125358017388676) (lf 1008911876090232886) (lf 125358017388676) (lf 125358017388676)) (node (lf 135805726941383) (lf 999876089398525960) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 3506547) (lf 891813892295540772) (lf 1695879)) (node (lf 1351106279510458380) (lf 1117019159478976523) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062970472097415308) (lf 9150566947541339553850) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811059) (lf 792726996127137800) (lf 811059) (lf 811059))) (node (node (lf 14563942549) (lf 837764092583575563) (lf 8560172052492199690288) (lf 14563942549)) (node (lf 3691421747) (lf 1035922479140732972) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 126450683002952) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577847519) (lf 6493947545257412608012) (lf 16577847519) (lf 16577847519))) (node (node (lf 6375596059) (lf 123151745204235) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299262110) (lf 123151745204276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179297) (lf 136347495776342) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522845) (lf 6494001592850987663380) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155211) (lf 3490135) (lf 891813891624452122) (lf 1155211)) (node (lf 6912663591) (lf 125351037141003) (lf 6912663591) (lf 6912663591)) (node (lf 126457663250566) (lf 1026932871938015286) (lf 126457663250566) (lf 126457663250566)) (node (lf 860263) (lf 738672804676943880) (lf 860263) (lf 860263))) (node (node (lf 10805715085) (lf 3473789) (lf 8560081975002093977638) (lf 10805715085)) (node (lf 130303739076749) (lf 1008892084880850972) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1116998268757803072) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 111063023042568) (lf 958565) (lf 958565))) (node (node (lf 102815008792731) (lf 1026915279751708683) (lf 972886383511928902) (lf 102815008792731)) (node (lf 30239992635415) (lf 864785692092792876) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275482) (lf 1117019159478976584) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 6272640659568023879692) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293663) (lf 1008908580441292858) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171377) (lf 112155286896692) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 82471224000520) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 7305793440084505690132) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 828755799991205910) (lf 1138821)) (node (lf 123705863938193) (lf 9060384840) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 119852807929908) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 999883787524096026) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 95118293049477) (lf 3391845) (lf 7453250305681208459296) (lf 95118293049477)) (node (lf 1333122667527847944) (lf 1008926172358901850) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 58829979639883) (lf 1035951066443415606) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 792721498568917000) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1220629) (lf 864776894657298443) (lf 8781559997477323096102) (lf 1220629)) (node (lf 12819243183) (lf 85769021095964) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 8412697187890150195264) (lf 6107603027) (lf 6107603027)) (node (lf 141303956300009) (lf 999917870841004040) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1279038238836817932) (lf 119852807651335) (lf 8781560015069509140550) (lf 1279038238836817932)) (node (lf 102816351084699) (lf 8412634126500250615852) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 119852807929940) (lf 14832738461) (lf 14832738461)) (node (lf 3260685) (lf 8560172032700990390284) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 6051252716781923729434) (lf 2483101701)) (node (lf 12013838499) (lf 126450682888203) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128261) (lf 126450951569460) (lf 46734412128261) (lf 46734412128261)) (node (lf 108203214782563847118569510) (lf 666609712007053320) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 647215) (lf 3285391) (lf 7969741127546529169444) (lf 647215)) (node (lf 783720904639398026) (lf 1117015861950873696) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849541) (lf 981886979388538938) (lf 121509793849541) (lf 121509793849541)) (node (lf 909417) (lf 1071946878649925640) (lf 909417) (lf 909417))) (node (node (lf 10256632915856606773254) (lf 1008892087766876188) (lf 855785096081817648) (lf 10256632915856606773254)) (node (lf 4362477613) (lf 8486511165991677591580) (lf 4362477613) (lf 4362477613)) (node (lf 52232775721031) (lf 112157300195400) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 7969660049559096819724) (lf 2007277) (lf 2007277))) (node (node (lf 8117288054694580748428) (lf 105557411676171) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356211759) (lf 8412724198492798189612) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070927) (lf 1008926169741606998) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 7453178241490100633620) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3244369) (lf 7453232287984164061210) (lf 319495)) (node (lf 29140078338053) (lf 112157300195339) (lf 29140078338053) (lf 29140078338053)) (node (lf 47834058006599) (lf 5637734454) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394278) (lf 720657306387382280) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574581133446) (lf 3408249) (lf 7453340379872779288612) (lf 7600842271574581133446)) (node (lf 103915728511147) (lf 136348770959466) (lf 103915728511147) (lf 103915728511147)) (node (lf 778319) (lf 9150593969139103825978) (lf 778319) (lf 778319)) (node (lf 2007267) (lf 891806189405683720) (lf 2007267) (lf 2007267))) (node (node (lf 118757994446996) (lf 94567328710700) (lf 7969903263730184568880) (lf 118757994446996)) (node (lf 3959873587) (lf 94562832269356) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 1026940568519524424) (lf 66526426882121) (lf 66526426882121)) (node (lf 140753999085790) (lf 7453178237092054122508) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 10805829787) (lf 9329000502) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 102259413696564) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714764448) (lf 9150612001129799385178) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277089) (lf 7969741118750436147220) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155085) (lf 3391835) (lf 7305793443383040573466) (lf 1155085)) (node (lf 1035923583015338118) (lf 9329000532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 119852807913526) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258185) (lf 101165136265224) (lf 7047258185) (lf 7047258185))) (node (node (lf 1204243) (lf 9328574471) (lf 909828290939273254) (lf 1204243)) (node (lf 8707709976289488486540) (lf 837755297430192156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510207053) (lf 8412634137495366893632) (lf 6510207053) (lf 6510207053)) (node (lf 2007269) (lf 130854232637448) (lf 2007269) (lf 2007269))) (node (node (lf 120409073885339) (lf 1116987273641295883) (lf 1044946176573243466) (lf 120409073885339)) (node (lf 11437512780695877238806) (lf 8412580083304722071596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350219) (lf 1026932871938080844) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 8560036924712169029644) (lf 3318163) (lf 3318163))) (node (node (lf 10625612834976808796176) (lf 102263910383674) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197695665) (lf 123151745351732) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 111058526748680) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 8781559987581718446100) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204359) (lf 3211583) (lf 7305703369191469744150) (lf 1204359)) (node (lf 15101075617) (lf 9328836680) (lf 15101075617) (lf 15101075617)) (node (lf 15235342531) (lf 1008926169741606964) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 1103490771497566246) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7526974222789667537028) (lf 3539301) (lf 909828290536620064) (lf 7526974222789667537028)) (node (lf 32438613270563) (lf 1035947767908483083) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291233317385788735498) (lf 125351439925302) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 909815090625380360) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801187861) (lf 918820090991050763) (lf 828759099868315690) (lf 46732801187861)) (node (lf 16040452267) (lf 9150503880653881835548) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8412724209487914467392) (lf 14698569923) (lf 14698569923)) (node (lf 141303956185305) (lf 5534689831825006821388) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914654638235) (lf 123154631229492) (lf 103914654638235) (lf 103914654638235)) (node (lf 846779546229620890) (lf 1008900880974118956) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690034767) (lf 136347495612500) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211535) (lf 8191264172823892541452) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 7010483408616565243930) (lf 4630618117)) (node (lf 15235080355) (lf 136347495497735) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 1008908577555300406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726957799) (lf 747674506507681800) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302673) (lf 3408241) (lf 7010528450110397169700) (lf 1302673)) (node (lf 1417261) (lf 125351439925259) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 102261695512634) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317522337840) (lf 855775192826560520) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 86871553228934) (lf 1116978478555529244) (lf 999900284157935664) (lf 86871553228934)) (node (lf 106114751766673) (lf 9150620974244193681436) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470535) (lf 123151745450056) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941693) (lf 5682272791614206427148) (lf 1941693) (lf 1941693))) (node (node (lf 8117414157133615890572) (lf 112159514787894) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11732417495893935505438) (lf 9150611975841031946284) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510338137) (lf 1026943867054456918) (lf 6510338137) (lf 6510338137)) (node (lf 3195163) (lf 6272613642368306118676) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1630343) (lf 3391829) (lf 7010528444612839030810) (lf 1630343)) (node (lf 94569074278532) (lf 1117004867103031372) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630687883331) (lf 125351037042742) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 855765297221763080) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 3506553) (lf 8781695104366632828964) (lf 3288473613)) (node (lf 103915460059277) (lf 8412490002516081475612) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 918839882200711232) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 882802288551657480) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 94567328809004) (lf 909831590682116158) (lf 1269787)) (node (lf 12550824099) (lf 1008900880973873196) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 1026943867054456904) (lf 66526963769417) (lf 66526963769417)) (node (lf 135255903944894) (lf 6272613637970259607564) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10671579287) (lf 102263641669690) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421873) (lf 105558753935412) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214430691488) (lf 1026943867457142880) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3309863) (lf 828759098391920660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42333143932933) (lf 3539291) (lf 7969903251635556663322) (lf 42333143932933)) (node (lf 3288653861) (lf 136348770959444) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964745) (lf 136347495596086) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032777) (lf 972859988789870600) (lf 8121032777) (lf 8121032777))) (node (node (lf 1812127763) (lf 9060401163) (lf 1071957877524906022) (lf 1812127763)) (node (lf 3288719403) (lf 864776895194464284) (lf 3288719403) (lf 3288719403)) (node (lf 6510190665) (lf 981890277923520576) (lf 6510190665) (lf 6510190665)) (node (lf 8121147447) (lf 891820483057057800) (lf 8121147447) (lf 8121147447))) (node (node (lf 6862900449933387776138) (lf 102263909990452) (lf 1071984267011932264) (lf 6862900449933387776138)) (node (lf 1531963) (lf 94563637723180) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 8265123241897275113548) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 7231889365801174908940) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516225552) (lf 105557948629003) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602264933595545776) (lf 136347495497780) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 55531981545509) (lf 666609718516678668) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375413) (lf 828747003898052630) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p36512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e409b533385f24cc60788348a4bb017492e532f84664cb61919272a657076406b444d805e113294bd2970559470603991c0a65313b432f47a38f4602e2976c05725d94c9e28a91c2a64b00ac010813ea5034a04043532386320d223d7c8b70f5d4c86035928ca63f20fc3c3477b80a601b43bd930490972394425531d80e60c4c06b44a980ea12a297fc05325fd4c6e029931aa4f702e493d8138a637018c0038462895701d4255531980ba0c5406b5317890e1442988c1cd00d24c4298ac0c3262703541a2531181fe0dc4946530f855a003c0b3530d8e0a470a981d303095509ee02e827aa61700cc043530981860d22982c4d300a6103c982530780a64c1623e8464a607008c06b530185ca49da3bac053006e08a43ba82aca5ff001c03147a78f4e02e297ec2bf06894bee0298138a5f34a3c42b52f781a2032c13a479d8f3a02e2464c8eb11921b4a97ac413088d122e02980390916018a979c3d10691208e45b88228fbb02e43ee81fea5e30afc1a052ef85ca0d2a976c0ff039601ac1c0837102ce4b5c975d27d0f8149a600980b924d21dba974c8870fe120ee469883aa5cf08d417b4847904e211a972c3e306914a0694080b8a5c7011c16e823504bd4b863cf80b8a5bf0e04935c0b924d6059a96ec03500a6038c0c580630f56048a96dc05301b6020c03192d9a51e1e5296bc0ff026d0a9e1c082a6a5ab14642ce856ea54f017495352d381a24b1a968c06b054d4b3e18b82f2a59b0cc41ed52cb80a6038c0e281f7026e49f43ea52c9916e1fba963c0bf06914b1607892b2a58703cc1a452c190b6209c3cd52bf8fe2221c3cc52bd81e20b941a052bb862a0d2295cc06f01e20b9494352b7843e177a95ac8d910591dd63f88013110e1dd2959c2e506894ac618a8274a55f1c44956c72d11ae23ac47452ab900a1f9646287e4a553047c63e47818f022192953c31524b94a9690e85c690ef23ac43b52a3a4fa1fb2950c33907a9236646d88d88f4b1e9405c485f91d6217a94fc6f306a20da2409c3d50f0b1e14409529d8432100a94dc35106cd1eae3d588e50f114a6628b91c2a5171bcc1a8928aa52f02e493487ea8fd3238c3f45295845a18b4138529391a61f6a948c7d5251f234c3c5528d80aa02e493d813ca5170d9c9218386a51323d4409479391ca1e4a8e1c6d30e5a470c46351ef8da647bc44a5287808e0272942c8e50fd54a0e0e1818d01720214940c79d11c61e423bdc84701721dec3d347a18f4202e2421c8d3108549fe93d80b8a4f349e405c527d91a61ed293dc7b511a61e8293cc7a323fe04da93bc04704bd1ec647187b0a4c302e49308786a4eb0c84939c05d04e949c645b87c2a4df072c09b526d91ca1efa41fc8e3107d49ae3df926991ca1e7a933c7d103f11f7693087d0830701c40c147b78f6e22dc3ee52658f62238c3c3526391ca1eaa8f7c8f5118d09a603982688fbf01d48f747778eee1f7a457c8eb115d0ae607581f684d30c7415c426184c2006c134418780e2042c0c3526191c61e7292fc05d06424976119827491871afc3bfc77f1185496e18b91daa4b3017c209846ca4af0074017825e91cf239c396525580e2061a408c4ed0ba91e0e3c18810a487490c409423f847a08fc37452258752165c91247818f02237a929c1610325200647588008efb23643be882d07a9494637885150a55493e380845b0a8d493611c80308f0b1e14414488d8b8e1bc428a888d10c214aa925c235008e098a924c829101723d4405524786724742922c85f11d6222a921c8f50ffd47ce1b488038e5a47cc40147138dda1c4a920c34f04de0dd231ac26f08b60dd436786349197232c369523f8f92218646d8860a47b21d447a87c6a4771c1c3ac523990ba48de47a8874a46b08642ef52338da621e446d88caa4632174434c8f510d148be1cd839d06be0ada916c7c92457236c40152298b2e024c10b81baa44f090c18f82b6a44b085404981baa4470ea43a15221863a0ad290fc31b056d487646c88db1119486e3b08726a4331bc42a785150a51485e00c802d088d485611b8235073d484e1cd839f00e608d418e82b6a4230f141cd51d588364752907c07509ce106c255520da40211ec784520b87460e7a904c0bf018616ea903c4ed03ce16ea40ec8e3103948163b29203874e1d0a900c48d08f23c32234c05f08d147fe45b87b688d711ac8fec63b0c8a1ba28fdc1e7027d47e606480cf006147de377860b23eb1cb444c91f391b623b211cc23704721ba28f8c05f09ce11a28f7c4e9095547b627880d6a3d7042429151e98b26132a8f3c1dd0b754796016812c9103238c44051e38b26133a8f0c0bd0196088a8efc6f50e0e1ca28eec0d10445476e07983f506914766288883f11c6214a8ebc7070e161a1a8eac07509ce12928e9c05f082611aa8e8c72d07aa23a4475882aa39f1a8436c91cd8b2e0eac3a151cb8b2e1d0a8e4c495238f15b48e2c72d10ea470e47a88e6a3830c7c15c51bf892a1a628dec6ed0e2218148ddc8d7112f23ac44b51b9859646de39687f9118a23ba8dac5930e8546ce24a8572a363044c0c051af8dc61b7c32d8655064609d28d6c6ed0dfe1c4a8d5c6ed0e261b2c1b351a986ae0ec41c2427d84760c6c13e51a78b3a469628c856ca3470cdc16551a184de0a52387c6ed0e1d467e28085091b19) (ReplayFast.packedGroup 6 0x112a983c4f903f14bee01e8229257f020c95f82a8a52b4a547ba82c301be3b1401990f7028e05340a990131faa44440e580ff031e020c47287950f5a49f4092854f02714b76396883307ad10662c98222882f106420b86e8a5b7011c17784c301414b5e0e7879ca52b03bc05c8e231d8a0a2c14890b521ee44541f2814d02a64ac40d681af252a44447ea804705de028426191090666149c5d152b187ca011c07781db013a027c11182ef05da164c94ac7430e431c841be52838ec2477a940c37510161ffa906c18f23f5480628b842f0a5147ee07d879e8f7f070c3df51e5803a479247ac067250123ce06e928288d7017c235477580d61dd23bdc4db0ef51e7e184879e854f01ac15348f181ce4c5a477c30d262123ae02c929491d303ec96e48e580ce4b6a471c6612419236e0e2933491a7071497d48cb89aa4c1a462c067261522ee025825e9173123c90048b780b647ea031c05300c5181e37786068c131bbc304416780d2059a043c067010d022e033808a855301ac154416980d205a20b6c06902d9119602c84648107019c041449d80da1272231c05908c5119e02c846682d701a40b5427180ae09c209ec055027904e602a81388277015409d413780aa04da24dc06d0935021603380848113019c044436b8de60daa1b4c6f306d10db6379836c8a5b1bc429645318de214c2297c6f10a5d14ae378852a86cf1bcc1b342ad80d60ab224fc06d093d1c4637687108e2b1bb438a45298de214a2155c06b0555182e377860a8c071bbc30146058dde1812452c8db1195226646d88a490db236c436480f91b6203a3f1c8db0fc5224646d8898909323ac47447f591d61fd23b8c8d30ee11eb646987ac8f3b238c3ce476d91c61db241ac8e3109120ce41a8832903720d440d4809906a20223fec8350ff91f9e41a87e68f9f20d43e7488f9122223a43ec89110f921be448886e90cb22444324851912221423e6c8910f9922ce46288b2914f2314453489b918a226a3bcc8f50ef122b647a88ac914323d44504827904e22ea444c8271111216e413885a907b209c41e4887910e22e2442c8b7110921ce45b88728faf22dc3eb476f91ca1dba41cc8e510711cb6479872c91db23c439648e991d21cb2468c8ef0e59233e476872c8da7234436948cd919e1b4a463c8cd0da51de646386d280271de400947738ee6004a3b8c77100251dbe3b780128edb1db4009526f81fe0154937481f8386207a94dc05d25614a1e379929aa44f01cc913521f80e6487a910c0732441486e37a921a894b01d425240a580de0292050c06f0141186e37b861a894f01d4253427980ba09e213bc05d04ed0af603982bc856b01cc15a42b780e60ada15dc07305751c9637a8724827f016c09f409f80de027a04ec06f0139028e03780a28c331bdc30c46218dee188230ec6f70c39187e37b861e8e4f1bd4393472b8dea1caa394c6f50e5146c603891b0830301c40c0417f80e205fa0c2c071030911b602f846c88df017c2375277883647c213ec05d04f9451e3b18742817302e48a34875828e457a3f8c69d0e851f16732818f1c9506de0358f751faa0b0c07d818f05564b240b340b9817206dc83590eb224601a40e68381061a08b415687f1110e1f1489d81472132207c0a18fe0903f01a407d818b02cd06de0db87f9a69a43923edc8050f8723143fc41b7817206dc40f87eb0fb61f0c0a1933a903f0c0c7629057211e03940e6838107a61efc7ea814321ed1fae1428e8c8fb70c0c11680fb0f3e062c1428e9e8f870a1473247bf831610163c581f6836f02e40db8147080906de05c814721ed06d60db874103691ed63da818d03163cd23dacf65031e3f1a3cfc06b039a0e049a181668f1701ac3eb87d3116e23943f787bf261d117635084c4877f073402b837125ad02e605c9146833301a49a240b988ba1f6c87590e51d8a415c809830300d60e040e680ff0f8605b40b380b9211e0f4c0c58fd503321fac472881f077d0666022806b06060ab4155822504520afc12f90b4817306242b480e500a601ac181807703d603bc94387ed0fd6234c472878b0f6a1e7c93b80b92226134409c851923ce15b42e78875222223d424787c700c600d40cc527781ca014c1819276a50f01ac03782ad055608a415f9287216949de3f687eb11a623943da879f269604e23e1c38100d60c0c3e188b70fde0ab4155822504520afc93b90b48fb74cfc3ed533980d206240d5816701f63ea23edd347061a01a40e6934f269a448a22ed14708ba4ce499f90eb21ca3b1482b8f75060601ac1c080e500660b0c15587f1110e1e64041818d031e423c0a68fd488bb4d248a38069039a117487590e51d8a404c7ba83030702014c16182ab0fda234c3da92d688bb07340348057061a4d44771912320423e1c1c0822d01fe036c01982ad0fda1fac46988e50ee21f6c3cf801304e202e4204845d0c4613448a8847180be11c29a8c30d039a01a49a6934f870208b415687eb11ca207c1e1534d850a3b629a5c5a70171451e8809147050a3bea9a4d057268f3a34142906aa68b05b49a1d2c905594d061d1839ca5934b243e1533f86e240841428e7c904b221c412533d8e661d041ff533ba27610161428eee87fb101439a83fca67343dc1b89026909f209c42753378f221ef647187bc84eb01740158274a66b)) (q (ReplayFast.packedGroup 6 0x404c88092bf862e496e1f48348a02703ec95f879e8eeb002407890f722ae0024078818920ae4444847818b1faa011404e82bf1d8a038c0e192b9216a43dc01b90e50452014c034910106120e0415387ed250a4a3c97080630eea03fc0a190128eeb134487287750812114c234910aa2233b1400490f721ca415c073911124b64402888d2b9216a08a41848381055a1fb494792b9216a00dc031848f02a644429a4c1e9079d001600180050f3d4c061c083090f7a1fa48f6800f05594bee1f4831725794afe1128229260242d28f6c381039a059a8abc3e3062e0d220dbc1e9036d10160e184048173102c23140098172002489d50eb809e111a84cc62308e141ae0168468a04307e40428fe18f261f4a004c0b9001244927c3c41708950bd62768470836f0c948f6408989da11ba004c0b920e200241168301036e0b0c15492e90f321fbc3eb80df00d6015c17a81c3031a07e404487a49c534be428841b7817206dc7c647f988261fae2768468817302e41d787f90fd643ac83591231c523e1c183822d204242640e1818d01ba45748648ee30066456415f92fb1fc20a24130915b0c2e05448a5915709124afc03152fb860e08b40c6803301ba45740e1806900ae38a41d780fb25920e0c9af876d0f3a102426892bf00c6114c9a952bf81ba1e343eb91d103ed457616292faa043448c8358f871dc640840a68fe0a0430c1c11680fb0066036c03480570512456c0a381532042455c0e5848f22b9456601980db257d1fae3fc80b9001245643f5828526914d8e1a88384a6934d2476c5361896602129a6c0c1017e0f3a9a4c22d06024d349a49360811313dc044534980ae0c041169348a69b4d3472553619c9639f401d81431cc94d2607f806901d2392c161818d26920aa29a6c0e9031a0b0c95f515980121fac00482f52699002682b800921c91fe605c81b721d641ac8918ee30ff2456484c535f8f521f4409181f726bb0d9c400882b07a9456607181c326ba40840a18fe1006a062c14082892192456c023915900c61e340a587d70b4e455a9aec069060e08b402b80ff05020a24864915b008e45648ae80392296185c1308265057e00bc154928525c2134426a935388d245428aec0630f0e1e743b684d109aa1364204915122ba4cee3208470a2b3121c23e914b261e45423fcd06b00d2448c0a3814d20423f840e5803501de0c1c02b806f01ce0a0414490c922b61fe403187870f3a456426a805f22a11fe6243848f2296455c3a5c6170e461a420dbc1b70ff10bbe17782ed0e8506de9a9822d00ae02e40db80d901de09fc1428eb11d1a3a7c0e1935d1cca011c17f806b26760aa415f88bb0e9600ac9a7535d8386062c3a5c2ff00d64cec154833103ee1f443a5879ca6b70d5c1c39359a512239a9abc41308d137e634e84c4836f4d4c116805705fe01ac03780b9050a3a3417a81c301da06dc6fc53538012415a8acc4d726a607a48ac53558a8604f29a9c4d109b2035c192915ca4cf1e7493353518a4e04929a7c18902594d2e3a68742836f134426b84d509b23c447838f1503d2017c0db534983861fbc94292710fae4b840b481f909a215a42cf85bd1e2207a42dd533ba50a4b843a5c4d709b21d2a98bd317079d1ebe3d787728e973c443aa8f1485eb002405c82850e963a7c142822d05ea053499d42f585fe4d2415492e90f3203b417a53498586392a3a5c2851d3e1d2c99d4df98f4a4ba46fc5347a68e4b22958c02104bd37e619982a88e9709fc1428eb1050e3c4c6fc86bb1e2a0c9414f804707ca076c958874b079e06bc3a1921505de1854133534786fe0f3a9a2c7430d3a0982964c16725920ab2855c37f02cd42a626c84d721561d5485453438472099a99ac7790ffd4c5e1928756a52b102c2324e2381aa0f3a17ace4b0f8a0bd473247bf90661cb217ac03b01050bc617a873f05e10f9e2cb83a903710aae4298510853f011c07782ed046306b404e41b7864a035a004c0b9252a423c76290f701d2388417f83af036e3dd400482c3031a00cc0a1808320261e441559334836f3b14148911521ee0a2c85a80e91c460bfc0238231057e0cc414f8fd5117609840158615025a06c40d981b6853f014c0e1806b031603ec01a87bf03ee0a7c3ea87d10eda4a3c3d6840900c6049421391090c2e112a118d0f7216a0ebc1f382311faa050c8099317266b054488853178386388415587d10b4f17140fc4231a16a0f9c87b80530386388403580fb262e44440a5872320264cd49a187b10f7a1fa43ce926f11a6207c0b482a90e0a115c2d38519070608c42a3886f11994d0e0e187d103f216f42b3533fa46e15b299ac0350386018c3c687d703ee0f441be531781f6011c0e193170fd20aa4112848f006a03ec031878924c6099409286170a4e442298bc0350f0e1ea43e88063024a15640fc43e7808e43dc71083af0312062c7ea81432026054488882ab0f0e0f9c01c91090c2e0994390c02b02590f9e247806285571ec4155926e836f1d0c1f3872080130bfc0748f750586063497d81c300d63f540db80fb0076020c3ca87910f2e1eb43de87e90fae04940918169055207e428b928700121ffc3ce86d3a46e167c2b645358c2e0982155c0ff0f621fa446982ab05521c1429a838304620dd43c186d2a623124423e911522164c3e30b930b8826) (q (ReplayFast.packedGroup 6 0x456240ec81d07c60c5c03587a525d221d671682a8903b455c1f18317103a21d40c68f93a2b238b615f83429c2713e427a902090eb03cc854481d89b2135c7d087551f3d1c8626b879c8a6b016c0f280d688a703c418b828126620f8c95990d0880b101483a8453038e07448219001028e41c2229c101080a002400285351eae00cc83a8307045a0a04144904d210241c422990430e4203043bb80630f0e1e343f4881d0fae0aa415f834307a207dc1e0819106e23edc0a190008eef123c243907f0e9641e23bac6170d211c868218281209a3d5c0198307045a1dd403187870f1a1fa43eb82a9057e44040c481911f6e012c39088ba8eeb41c41449081050241343ba8307045a050c80083710eee0aa415f82610c2e41e40a8848920fd1dde183822d00d6015c3f6928524fa4a4c970813b04e2134422b862308de41ea3bad0431eae00cc183822d00d6015c7db819122b20afc88087d30fa21e4c3ce84f50109114e83a90711eae00cc183822d01e60fd40a6845300c61e1c3f48e2d0551114e8388f5700663edc22981472001114e183822d00d6015c1b880f9026e1ecc3dc91ff0ede1ddc3d1840908a609c4268909920f514d60788e13050241347e6907087df0fbc3a1440582020014004840501e203cc3ba8f93214206343cf9183045a0c1c8ac82bf22ba435c1448535230d1e7e01984870966018c3ccd2d901091dd63ba8307045a01ac02b8381055a1fb43f79285251e49f493887d725c20efc3c591ed000603ec03187990f3e050c983909e8f3f4c1c8014799a60e3f1a3c5c7b50f163d1c0c69002880b10140e6877510ea3f52202c101000a0a241408307045a0024202879921ae461c8af8f9300661e7c850818d22b20afc1308617230644043ea928f090e018a3cfc3f50f3e063c8ac8e2d857e0d2a3ccc009000a04041408405060e08b4035805707020ab43f687ef250a4ba4947927d24e21f5c9708799077e38b4813908f0f1647b4001806302863e347fb909e8f17050c3c58f8ca11f3d1c8018033031a07e427c8062a04f1ed48f6800301f6018c79a8fc71fef021427f81f89c5b0014183822d07020ab43f6927d077e00240808281080a38b40a08fe5829a409a716ce2d028e3f947c64e2d9e8e48347d44405880a38b486b915f1f9b4ae417280470142165c7e6908f26893f361fb834a880b0c1c116806b00ae0e0415687ed0fde4a14947927d24e21f5c97083bf22123fdc88891ed000603ec0318fcd080a0f449779307210d10161c084050286427a7e6cfc71f9a07dc17290b4a223062495c90d1210e062c0a18fcc9fef016c268806f03b2035c18c9111031247b407d81ab09b23fda888d2b9028e4342884c38120164ae417281892672400c880c1f7216b0f441a54feda4920f527f2d20d1fc91e7e0a68fec8203001400481011d1a0c1c116879f017e03c40798e4b1d3e06340e190b51cfa3bbc0a186d31cca0dfc07d92c8a16b070c18b8307045a03fc964837f079e0f8c77750579cfa3bbc6fbc1430da639941bf82ad0fde49c440f81471d3d1e7e8ab8eee853b0a741a0478b831a427a369c1e5062e0f8c1e7459f83b60fa418b8307045a072c07f9346853b0afc1544101800a0c1c116806b00ae002408080f101e63a3477d8e9f1c961dd41c0818d0f164b24156930103f2000c942879125c213dc04241019d1a0014183822d00d6015c14e859f0eea415c6fb8efb1d3e0e043cf878b055a04040fc87ef250a49c497088e70da605aa82bc18d1d3d167e116859f1df6483497690569e2b0c641a04e2186320d122cfc077060e08b477d87c507020ab43f6927d077e050473e429d800a0c1c116806b00ae0024710829d0eea3bec7258e9f07024bb4037878b055a39f40fc87ef250a016c2de927125c205ac26885690b3e3c440f3920701ae3c1c18c84e31e29423e1f7834aa0af39f40a08e649c430014183822d1c420a7614e8005060e08b403580571df6392c1c081cd00de0ab43f6928524fa4b841df84d11cfa40be02d932a9fab07340e5902e853b0a740024e219df63a7c1c0818b055a39943f6927d077e39f40a18eee8eeb07340e190a0853b0c1c116805700120c640358efb1e2a0e040e684d9252d00160048e2120ae439476280051eea00cc06d8fd5062e1dd4880908f0386444c85a830b222e0d24061910900c623943c3878d053a1ef43eb816702d607e408085c3238d4426248848708fa4454884910b08264cea85ad05721ca3b140028f751faa440484781c30eea036c019805300d2457485a911100c61e1c3c4878d0f3a1e4c3eb808509ee07e2888c0db0066014c248848708fa4454884910b009e185c209911108921e442568084a2270f8c87b5101801244047ea511180d21e7426c84d7222e1d54889510187d2404e18b92c29fab3b140028f7501b600cc872905722020c24809915d260242d43c887870106021403182bf22223f54025848726224422888d3010f5203ec9068125044a10bc12f804f2211404e82b80051eea1dd60c6818f211e3f540a690f6800b00240788005062e4b9487b40058eea439482b9101000a415c8729013211e440418487751d8a038c1c0840507a2070c3c581f926021e1c00480f100d2018c88892ef216944460298229055a4a1427c92e0a0271dd400480f121ca415c88881ab1faa) (ReplayFast.packedGroup 6 0x24e454f89f514aa140451b4e0b823e065a701c5510e252af62a8900093eb29cc3628aaf0b622af42c28e030eae1b5437c8707151a2b3c2a88fdd13e9380e3628aaf0b622af42c18ac709421614036806b0d4a1ad434c8325116a1d6c40d86d50e0e27d45674abd8d8a2abc2d886df0eb61d5c1928abd09421ad255ec6c5155e16c436f87570d4a144c539806d00d62b1c34c88b111661754430854b0a52109482684c493eb1bb43628aaf0b622b1c4fa8a0b916623424fac06d00d61a6434d90710d4a1b3c55e875d0d3a1d0c7e6838f13e924e6034806d2005240e034806d0b1a400c54f47cb875e0f5a375d2890f8d1b1682b890300d2019c0358ff70d8a2a7c8408a0b20f627d43e587430db21bac37a86db14e62b3c2ad8971032a24e40bb8e030b0a382c1cd8e0d1c2a16e42db831d1f4226960a881b892e31f3c39647cb80ce01ac7f083a30f9625c44d287c3049e0b4283dd07b00d201ac84b508180d201ac84089f5134a421e3799086a12f2694843c8e706a24a241c55081a0ae3fdc1d087430dd61bd437b8a73159e2af4546855b0dfa19d483fd2ad0e1d1b167fb90570d8a24e4034806d20fe1d0c37588e714e648dc7d4507f80d201b483f908f0ae541fe034806b0d861b44473872d25121f3c1c5819513ea0e8450546c59fee415c034806d0d8a400e7d48a728d8b01a4035887f246e206c47386c50dd60e2c3a183a513e93fde8018ff71271400e8018a0b00d201b40ca87c70f9e48dc8408a9f0ae61b0c3965003a00641fc4fa83c50eb6166c843806900da15c4847c87d20f623b27fbc5971fed41fe801806900da01ac83f838907160ebc362875b11ce166c91b8571210f2a7c840c5050b1e295283fc81b0e5a41ee3788a72a0f30d441c55075846a0ada82bd0570a0a295434e8ac7157a41c6036806b1f8d415e4598ff7209b1a7455e86ef11a1409e3ad875907320c7c27886b4a01723644585003951a1c1c56785550dda1be4800d2ad0e253fde2828a549fcb1d4c1cd419580d2019c0ca4fe180d2019c1d28939032b07cc0ca4fd5a5aa3f5443c4fdd902a3f5646c87129f9b01a4035838a9f8f179434d4fb789d61ad27d4c5170ae53e8603780ef01ad3e7e00c825e9f33165c91283a901ae01bc0dd4f938e7e1d042624f658b1e1622463c633114e231a7a3c1f71fc2020a77dc049013d3b6602582649d6306440414e9f8b2a06fa73ec03908ee1194725d31f00c538b6716915309124522716c47708fe4532713cfa10c5a3e626fbc58d0b26060400c809e8fdb01c42d985b101ae007c0c047c583be042c0bf464f8d4213322eec57d2361175e2ee87330bad192e18b83448b3f020c7f081f888a707441b881368893038401f84b3010d107e0bf81830226160a202c5690b750fee0168107021211c41f9c64b0c9e1ba214ec317068d050e20f841d0dd10406035830925bd0016080800501ce3b62002c10101ce0012055c417088d00261fd83f30e8500167468101000a00240a180ab1dde05340758e9e815708b4055829d0f8a392c06e8e9f0b3e415a14ec0d91cca4afc2028eef015602a405380fb045a4b241bf831700ae0f8c6fb92bd1cfa3ac402083cf01a607a4788829d24fa1dc409c84090a8611a4783429d815603643f6829c877f0f7c1a34143800a04042248eef0156050c1df4449800a08b408080ab08923bec8fd8e64889310147778147077f08b477d8e7d07020efc95182ac880b39940c58e9e820300140048101080a112422991249c270c5c07983e9068121d628b856c88a70c5c83183e305020a248609135257a3e042298fdd009621d43cf912d0c2e1dde13284f5805e112a229c3e3062e0a0486092bd1f0200cc144913520c6063c3cf912d009e185c229901b09ea384c3e0926d24e2425c94787d30f2e070c7fb806288a70a048608289226a0f8c18b92bd1f02418c0c7879f225a185c02780fb08a601a402b81cb24de09b470990970eee0afc1304e13862e03cc0ed8341079e0b8c90a8264903b16740fc44f5828e1b4c84b837f103d112608091250202418c89581cd000a0c3420280691c4e015c00482810512430489a84491f02207443a84f5077e050c80d44f580661ecc8ff87930f1a1e8c04284f500c521d60c6814d212d207671390c108923e0483181cd061a015c7ee80fb031e114c1df901b10ea03cc84b881d03f217140a5913290eb418c71390c108923e047ee818f00d2051c84b8777057e440440ec18f006601a43ea87d1251e1e7470980628eef00cc47280830f22384c3ce445380661ecc8ff879324c61e340418085024a018c15f842f04c2185c896444981e23f32202ced902030014004822d060e040420283170892114c7ab803305020a24826908120e20f8c3bb80630f0e1fa443a445388920c5c140904d20e20f8c95e4449862e11240e18453213e1e2e079925a88a711240e181cb0502114c18b8307045a0f8c40e8f650f163e4a40ec3e30892070c0e5828108a60c5c0798341057e051c11683071e8e3f948ac818f1f51114e22990d125f6427a229c3e3062e4af48058147210d1126183822d00d6015c2298281051220747c690d122ee00cc71680c301e6427c0c6879f22b2459c15f804f0c2e098c0178f9f11e612b42244f9f89b213548bc933b22d938b618b8349062e0fa484f818d25fa)))) (q (q (ReplayFast.packedGroup 6 0x24427b7c2bf018e02ec037807300e243147a6490d818e0afc05d834512193cfe84c872c934701bc0388f3f1ea52436150890d0e821ccc1bd88bb1346100c1d78f6f13ae1bfc1ab90e5070d3dbe4cd8f4f85423d3a7b5c6ff0df6274a7a7c6ed13ae3f0c37f858d270240024d1c2bf00de005c01383e51e9e0e044d1825f1ed53d3e15f8017004e3d3a486d39706f622ec895899b043e24324d5c28104fe3b3a4d1c2c505823e0a486c3f107f20f941fa80c7004e49cc4868f6f1356268a7b7c6ed12fa093c7a1c803250d268e15f8017004e097c0378073200e268c37b87430d3a4dd40408f6f1e860dc47be50bd80e60ccc85e4f69a00e3da448849ab85424e7c12789aaa74324840b08a4ca73f275c37f93810e2626ac825c8d710024a1a7a7cf4f04be412a862c2c7068a416a7a7c06f00e20b141608f4e921b0afc00b802704be031c939806f00e62444486824f2096401c1c08f6b9ed60b0c8625395921a1bfc12792872717202447090ac9347093c12889a2a6fb0a849c95375849e2632895c37b1176266c9c1912b1ebe0a8484189d6a257420c48850e5902a236485650c18bca1812841c6ff217d3efe03a80710b62161a7afc07327163d7c0c6818f1f7d3d7e9c5806f00e63ca40c58f5e9ed301bc0398f69031a420a85fc6ed255a42b634087109f873f0c49d499f8b2a08640dd499b875201bc038821126fa06d40dd81170b22264c94f88090dda1cb24c9c6ed133e264c9ba899aa037125434a5007a17e401c1b890ac9ff319e43024fa7892a15b27d2c5170a552a562958517139529fe7d28f1f031a3e9a45dd39713f627747fc88bb12860584553901b0b1a2aec53f89b306ae047c1b4880710ca435c54a501b93f64e5c7fc88bb1286058455389dd06ae01d40388587152a29fc4d9811f06d2201c43290d70b622aea45dc9dd018e009c8609273272a0ea41ab806f00e601c439e8a7f0de222ec4bc82f707ea06d408b91f3136522ee2c88aa70b2e297c03a806f00e6009c03882bf117606d41f28ad70542125480d912aa1833fec4bc93950b2e164452f8aa700ea01cc4d98ad7049e0a8424a90c0a037406c1b890e4a73b14ac9cdc36927332024433504b80de01cc0388f4920920b0c8255395875201bc038928b842206ea7fdc3a900de01cc03882f105f20fd439e81ba9ff33fe47fd89b3049e4a2a7fccffb13ba031c0138071272a49cc7fc824f13654e5615f8017004e097a7fdc9dd06ae031c0138979074e4e6493989b30de63fec123904790060d9a7fdc06f00e601c417c869f158a09547fcd04706e23fea79fd39506e23e947fc81911e7d4e661d3806f00e626cc945824704aa0be434f8ac4a72f0314012813e8c7318e4374539580de01c481c8fad03223d2a9c9c07300e20e2c7049358a7230a841c586971166205a9c7c6ef1187230c468538d91a2226c301538b80de01cc0388f4d207606447d7538991661a5a9c3c0c7270d3d862f28f60a70f02ec1a45371802e009c132503f94161a5a7e1c16115453d8633a86049ea701bc0388f5326e23f0c0c78f609ea73d4c81f4fb390123eca81ec06f00e240f47a881911f614e161a891f2a707009400b812ca5b300cc03192d911894e0653b855b15694dfe4e1855b13a14df603780710b2a4dee10981baa6f31e0429553778efe23429bac55b0a2e2a7e54f88cea6e741ec294507f8dda41fa7d9c8e10e213d4e7d981911ea54dc60c5818d1e5d4dbe02480a0a6db1b1c3668546a6d70a84473928907094da612082430dd11cbe39a872f06be1ba4121839ea6cf08cc13b536581e60fd41a0535f81fe46c29a9c06d09ba1e729a8c29121f94d1e18681d50f414d1607882d901414ce60f0839502fd4cc6079932b83b6035a98fc0f32623077406b530789de11ba980c31306894bf60ed831707d20f3a97dc3d7105620b440088d923554bbe28b856ea5db179430452eb896212bc79852dfa55a46b2964c33723a14afe35f877f11b9392e7258462a57b019c8d852b580664ace2588084a547194c13b5297a4e21e5c042527f839603fc0b3527b862e0f3a92dc83310fd489644788eca42b010c9a8520d80e60c7406b47ab8912149c3d58062a40f03e407f8f208f571eac09251fb8b9606bc11151ed822249528d8c05524f5461e07c818f2307072c0b392eb027145e6027915f8c2e09928aec7630ead456619f83a70d42025417b514d83be042c09f509f89ce427a09dc1c524fe04ea89ac1e1072a0c741e7513385d60d2e07880a086870d2c0608342a25b48ac41651138b2e026c0df51118d0219e461a51098cde1afa880c5e30c09435e28a854d0a5543462b285950bb142d63b48742a1531da4850c37b0e51427e20d8470a1331f3c0cb5097912222c2227c6f311a11116222801d089d423e02484bb082a111a840c34f10120d9a83dc86511d9415e42f8528a09b163c04d900382ee06f27fbc8e7115a1a627f0c8610a513f7646888b30d353f3640a922b253d38562c88e0d82ee1612567c5f300612b1e4328aaf91be1c4a54fc8610a552a3646b871294e71b1c3014a558be617c401846c5958e1b143b08acf0dda1d8c557806d00d6239c42488ad11ae1a6c3638713151a153453946c5a11e1b1251bc3a30e8527d63898939a56a0f5a10bc217040e035a481c337059d1b163628aaf1206) (ReplayFast.packedGroup 6 0x163c52484ff143d00161ae87b5000a2a3c541896300e601c4150892d02c24172002c7b512ae0d6c9cb89090b2e00144908a9b0a0a2932490c92106ae01d403982a1224a0a842b59392800b031c03a8073004e01c453b8aa3000a1bc42b5893a92b709bc463490987521ed43b487070e4e166c48449278bc61bbc8e149098ed21bd43a180c9018e242435a875692131a1448e86a291ef01d403885910b0d0d761ae83a90f6a1da406480c501761c1c47b85bb0eae0844710840691ef0ea403780710b224a2a1aec7070f6a0324062835d0b7601c4484892714da23dc534491182c241ca484c7b506b60d7448487690e52152c06480c50b760d5c03a806f0a2a256c4af893715360584488875b123a0ebc39e8387099220542128fe092bf16742848a2292b701bc7c880bb00e6449c161913f1c421d5a4abc0c7129b009c9394909819203142dd807112da24244b388f782c21674839435d86b61ed403a80710e0e23dc2c385890b36144c1ae492192da14144ad435d8ed21c9c394891d06ba29b452384ff14350d7648e835d1241247603a806f0052005c48e893180ea01bc34e84ca92431bc42a5870506ae28ac48889211562493c43588c90bce2ad2490c07500de00a400b8685123b112c263491194561bc4528842f26e523de0378029002e01cc2c7844711ee28ac4b6893714da294421780811efe0a8455a48f78b1e1ed43b487070e52152c47b895f12b61bc428a88ed10ca14a4217895691ef163c3da806f00e623dc1ae892714ee02041508f7a86bb1bc483d835c91ef163c52386f111da219486b858f1242047c4c6435d8a2a153486b852906ba047c490842f12390d764c6842f13110d6e3da807500e20d6c4e8835d1396270c37888ed10ca271c47b90d70b36161c2c88911023e25f247bc6f111da219403780710a9a14541de81eb0a56045c0da8911031640f21ded2250b8d0d761ae891107522744037807113861bc44e383bd037a045c45dd07b21ad0ef64e889c70b3a270c28b86f10b2e26fc8e489d686bb05844e885690192031403885bb138e4b542ce887d1c2e23b21adc07913ba1ed41ad899f122205844d1894c86b71da43da807500e2272c2c685890dbe01f62b2872880f34e5c45d83bd132624c448889d100f227cc4e5407993861bb40b0851711ce48dc4568fa90ade13740b088f700de0194039807113ae0a8424c8f4d1ffa4e4c03c807d03a61b3c1ae835b0d2e1dbc35592e0934701cc038905d0542275a49dc3571ffe1cb440d838706e249cc829493191760ef43da899312624e5449d89a314da0a841ab939302c23efc53449a385420d5c03780732726268c7bd818d043e42524d1c6ed1092235c37f8e03151124ee53b86ff0dda212446b87130aba28f2498c7b511760ef44c9807500e63a542c6859312760a844d189311ce624824d1c3570dda0a849b5872d27260ebc3fe89f7274124ee45d83bd0f6a264c74a85930b1a24ec037807114b23f0c4d14e95926e3a542c78a9b02c22ad41ab937c9d2b1ed449b8a51010201bc03980711ef63d3c7a84993933e264c4e84e73892a4492720c8cd12932194294490d90ca23321dec3bd129224342de8992952b165c265490d92921bfc376890d124d264e1ab86ed00de01c41d48211037606d42c8811723e6264a4a4c5bd0dda01bc038891107524dfc4e188ed10ca08440dd81b50b22045c54a43bd9292270c45d87b5272e0ef253fc5bb0eb927de99e8081064e0b3a1dec6ff0dda01d4037806500e601c442488d70e2615541de8a8e934702047a843bd86ae0a849b5905d202e3dec89283bd077601e4269935e92931bb42ad92df0ab61bb442488d70e261bf44e348bb8f6a25344af88bb12121bfc0378025002e01c44d1896d129204b408f821f1f823ec40c68f2c93e716347df49a38dda24362ad900091771bfc1d4899f12da22ec28b8a7f0b22259a45dc55b00ea01bc038871311ae217c2958529022e06f42cb895b096612bc7c647b586f622ec48687b5134625344f989f694ff01d403885130a2e16244b349f786ae1bfc4af890913ee15444b149f79292047c1b4880911c21c4a4f9c94d0dfe0ea44cf896d12be156c38988d710be08440378071037606d42c881171f4a259a4d1c9a3064e0fdc1f186810dda42fc42486f9117e1afc352875893470e9c4bfc06f00e60bdc178869f26e125463028915913620123dac37b117626d437f87b511ae42b23dac90d12a239049cb837b117626d44bf8915074e1bfc063806f00e6009c038889724e61a0485688dd0fca1dfc3da824713e60bdc19383e307ea0a547a989a306e229fc0c5818f1e8127ce34f89f71ec227ca3dac97f122a01d4037807305e20c9c1f183f51ebe268c4fb87b50d021a4c35f4e4186f622ec4da890d12a225fc9c149eb869e0da24bfc99f1ff627bc1238e41022e25fc1a7836b101223844f54e41874e01bc0398071036a06f41fa873d05ed24361bd88bb121a39044da499f875201bc038899e93d746b42aa89ea9c831bfc4bf89ab849e0d3c9c5836693373eec0c68f24921b0dec45d93971336243401382bf002e097c4d582bf217a01c40399049018e009c93983e326ca3da24d5c0c7004e49cc15f80bb00e63dbc4d58eb905160d1487049ab818e01bc0398281135639cc72083e326ca3b4c74a8371031a)) (q (ReplayFast.packedGroup 6 0x45c45d85fb0d0a3a545138a17146a143c2828a1d21ae1454380885d10d2151c22f8fc11e823af4872c03900c610fc41c87889e833a5445d8a270a0a284c34e86f5019e033406580bd00ba3f0487990fb0c2e16ec7a0858f240a0d1274ac8bb0d0a223408b90e51d2a14245354e959efe152c2848e94a1cb121c87251138a2a493a74aca85155a145492792310a5922ee01180151efe223422581170cc2152c45d8a2714d62aa42198a850a2a14b4431885d113621a4301936d08fa3baa45dc1170a12285c37888bb1439223674a8023002a2234730844b0d0a142402f8a85155a116c7f1488d9d2a3dfc2a5805b144e285c0aa8a1d03d622327feca17023e246274acffd00b60554108805f0046005474a8685089643847bd4e959ffa444c02f8023002a3f0422590e11d29444e02d81550422017c02e90f508fa3dee7bd8a169ffb016c7fe8a1702aa08447bd4ffd80ba008c00a90e51d7a3ff477550e580be11cc7764e6180be398423e84871fdd398602f8e6308e63982870c47d090e4592862c023002a184c22550bd8d3e481285bc6831e1942ce34f87429ffb3f042254f7f9ffa4a0c383837b0ec23dfc392509990ca3e0e28a85289eff017c02e801500423e0c7bf847d221a3f04140826521b53dfe06680bd00ba00540108ec71f8209947bf4f83819a02f402e8015004242641328f831d8e3dfe759827f1efd426606680bd00ba3f044fe8349067243b27c1c0cd017a017400a802104ca426485b828b1f05426606680bd05020a141a490ca9ffb3ff484ac37b250540f61a7935c9ffb3ff406680bd00be0054010903d04ca425423c848f1d5e09fc1a48ee0a12b40f44fe8985144e26ec51785c5069e09541b3880120bb20ac824c33907b540f602f8fc1117226ec1378a350e12385a7e0c6851f82142478b4ffd9fc23ff2802c53d200939f62058e7ca02f017c02e8ec3200f42cc14590e89ffb285c7fdc05f00ba11e42478ec29fc33f84513854f15093f862a6855914393f0e99a83669f831a1474a4fbf84fe0a047724fb1a2023e4648a83669efb3b1c7be90b69f070d248764f7f86923b927bec28b21d93c5e4e6826f15593a0602f805b1e2e3a0429e8f0a827b09c43db813c9ef7246408f89849edf0f447af4ee784fe3b9a7b5c3ab22253da62c8817703713d862cb84469ebf033405e83489ea70f141d084029ea316443a14f4fa7324a7a7a1ceab04fe3b727a0c05d1d7a439c14590b09da70a1414090c29d2b26ec1378a349ce7017c02e867308b6443a712c69f0c41385e02f805d1c0717bc32d4ad780be3bb414090ce95a3017c776828522712b2600a802104c92aee3c6884508fa4c6a55ac6e30dce0912558c3a3073529a607081cf031e15ac9b0933714d12a9e2c881be9547102c23a8462953720ec4264a8f89de11c2541c64926cd29de25d8a6d882a1292534c0fb031e05a2532c57d24a9297e11f927294b302740508a51874a472a526c56b02d9292602a81d30f49291e077819d013928f621186e8945715fc8ea4a1f860e09c250dc10f027d27ee025861e93ef08842ed49ef875606ec74f810524a9278e2758423094d274e10b896293a323444598694939722cc43d49c782c24e424e1c21f02ad26fe46b88970c0526d61d08742934f1c2c3ab49a38ed6480a4c9c433131b1794301497d8d921b2c9ce49638b2a176a4afc73f0e624a724abc1db2419149636685250c11184635385e70d2903261d586a101360bda03cc7b512ae257c03c8611000a274c4b183a700de01cc34f82f712fa0c9c37988c280f3001403c83a700de01cc064898d0d3e0be44d38989848e25b63798f428c231c1c4b640c980f20d5c3da800512ae257c37a80c7004e49cc1d380c900de00a401280730e0609bc4c6869f0d6a262417c8363125a185c30884710dd2144c4c986a70bce38944634993947a3af4879847721e926363da895f12da2626383895e92db1a2c496495f92ae031c03c8005074e1ed4064806f00e6257c344869f0d6a0bdc17c8327048e25b24bcd0e321ee1a4c87f496d818e009c939896d15a2277456b826f0d4e43fa4b6cf6b0e22235c46e88010fca4a1c4be91a1134d257e4ab87b50192031c03a807312be44a48bb86b515921a4c8bf495f92ae031c3da80c90d6a031c013927312be258c8bf4967912223024b1c6a713ad257e13790fc92af255c341866f1471255e38586810f6a19844968079000a0e9c037807313ba0d5c33c8ac50d3e0be44d982470de6411a49dc709125b1da43934079936a01e484189fa86b71c1c3934005800a0d6c4fd90831369248637692ac86b7001403cc92113de14244f140058f6a00143b5835b00f124863da876b06b71c1c03e4079800a267c1ad80790f6a25e44a189210b2624b47df8aa6925b25e44cf894306ae05849be8ad69243297c040892105422b5a490c06f00e63dea002c079000a2aec2848a44923b1c0c2f391c292231be41aec3af0eb100161ae800512220ea45448a6512421bc40378071123a0ef428b81eb150616440dd49218ed21ed42a591de923b1bc40378071077a23b40f58865036a045c295491186ba24b4002835d0f6a247406480c500e22a0c2dd8910923b1ed40378029002e258c5328a1f12122924040842f088e3e22484c58f123900161ae807500e2166c00285871512) (q (ReplayFast.packedGroup 6 0x39922d6ca8b00b6394c0e980510b5a1e9a6f6cffb00be398c2488ff500be37b47314ffb952e05443c04ea1854246a272ec0cb003e49541d2818095af20241b64a9785ae2b5c54b87810b3611f472e814f1d32170c75087630bb53a8602d8ffb1ced397e3dd85ad911216b256bc05f15ae3bb254bc3bf0f020b5c02f8023002a1cf439984470b26163c25b8f431cbe11f47f1916d20de15ac0a78a970b86427272fc73d004600542238733077e163c7a184b70b2639747778e890ad6053c54b85c31d3123ee37e87128f030b5c2cd805f00423bc447d91cb029a3a843c08e671cb2123c2438e5f23153a862cd91cb029a3a828e5c14d0bad407e142901ea33337ec8a348fb80be23ec23e848f1fe523ee02f88fb1cc53bc602f8ef108fa472a32ec47d08f21972717c4871c5d3a8623e847900b63a8473f85c31ff7150c542478180be016c74e8f090b8a39ec29c8a848cbb017c4718f1885af197423e82d68a5b245430542d78f0214b416b865d1ff6123c02f916f090e46648c5521b850a441a901c327050a405a8efc281218d3fee23e805f1ff6472e247916e9ff71d9c3b5837c8cbb0b5c296878100be00844718ef11ff63c247338f0d09063bfc32e8eaf23321dac7af8fca9ff73bc402f88e3019a017401084791d8e3c642398f0322ee197475991cb0bbe476c7fd51cb80ba3b1c3b58f5f1ff546668bb814d0bbd45de01180150b26111a778c05f1dda11e477851399d1644de1d1817e9ff709fc7724fcb84fe3b82780c7070e493ae602e830105fe3ae21dfc023002a1bdc22542d79f961e0416b81511de50b5e3c0852d1f963fec23d8509019a02f402e85cf0b92173423981511d7a37c47758e991cd21d0c7808307061a0c047688ee91dba0b5c1df4f0188e63bac0118015088e12b422f805d1d7a3bd45648eab01d6016c73b81c509aa033405e80510f3a1f440ff83d104fe0d2476e4ead89aa014489b8ed500d60c1c3ce87910d22033c05e8023002a1a7434f86150142129c7568e471e020b142588086a26f033401082b70d3e1a42862c0cd017a0d127fdcfcb0f02017c0a88eec9f971e0402f815121c22b5e02f805d08fa2b5a734c023002a112c34e84468a5b3f04734850905262adc535855d1f9614b42398f028a5b14241498ab714d615747e5805b1cfe39a402f842511c61c5446b885f0a5a15045424fcb88fa39a62848293156e017c7348a6b0aba3f047a0cf09090e462a734c5090f020a4c55b805f004229ac2ae8f411cd2399a7a0c05f00ba05447768ad7a1ea12448b98ac915ad39b636583689cd33c2472c8e5f8cba0a0472f4e6780be01747fd910c9cbf123c86d4e59891e12448cc47818f02017c73184911fea39846f6c05d1fa62b241408fca959b008c00a84468f0311f43c04a8b80ba396406680bd061a0c0472f92e51cb529c6387877911a91e0672e87811cae054c47dc4791ccd1e0602e8e591cd2016c729805f004600540f581570a963f042b28e6111f611ec239844b0c1e29c4736862d0f021c2c32f4a719bda016c0f581570b92173473088fb218a1d0c01180150896183c075847308f613542b2854b1ca6397400f8a7108b61e047a085b10a4529c602e8e5900b6394c02888ff02761d5472f4781959a29c454585410a8a14b43c0870e9e8337b431f8f410dd12aa621285e10c1e180c554512b8bde186a773cee71d954106348868f0bde187a76cc0cd017a1a4434f834491e701a4479465d8c2e3b6232cc65d0dba1962564c61715913d8e30b82e504c509b60338033010a1e543c8927d0f3a09b409b4f559eaa41040c78f629eab06440c58f54a2531b443658546a24f0ba41a0413b86e20c3409d501d8d42026c2674fc18526159a7bfc40f09353da60e5935e9e87032c00f818114a249527a0c01f00420d8c1d0837c9e2f235c74ac80106cd395612a92869c732b4472b8e37031a3952568cad11c76063c7424ad18322062c71c48fd84b2182a22fc06700da23f472284bb1ddd0d6e47f91b085273dfc1ad82930e46117c06680bd00be017474a90f506922b4274ac0cd017a0174011801508fa11cc75e8eeb0896185c1a48f429ce71c8c50380cd017a017c1a483391dba11f489c48cda1c23bb222fcf7f06b60a4c4dd8a1d0e0a285c28a86f10a96289c39189fd08be1c6406680bd00be017402d83490672439c80e913f1f820dbc1b888cd0d1644dc2f087550cbd389602f8eed08f63bd247dc05f1cd611ec73148bb80be016c741847b1cf519f602f8ea508f63a72149c35b052619f42848a068cfb0a4c383835b019a02f401180150a1229ac542888d1c2e112c55483490cfa10cc19c914e911b2ab478b8e7285270a4c245c7072435117e02d8865111e435c2e3811703d60552149c35b1efe152c38e89fd144e285c4dd8a1d130a1bc41a7851508be22341b3880710ca223c29485c70ffe03ac4c2834f06ce20143f2870511f6017c02e8051101621a42a3854909aa04d41498a350cb617843bc429384de0dd41db83d30f3a46841498787091522361238255049e28bc712895488bf285c28a8705069e23ec2a5805100460054212844b0a52385c42e886710be28d440588691012222c13785470a920d9c1b485c706ea135422f81350266010412480eb076e49a2287c3a51ed10d6e1bd876906b63dfc2a5805d111a) (ReplayFast.packedGroup 6 0x1a8414f81550b1e0b8c1df83f685c7017c71783f6853f0a7c05e8015013e121c02f84bb050a452214fc2e30196007c0bf837f00be174427d829e8ba301b4142915085c7017c00f8301061a0c1c8a2933922410a7e05e8015013a0afc0e280f901c6017c02892e124f24a1414283c304d60dbc968912084db062c0c4805f017a017400a8e0f1eaa41548379077013e130426183f7050a41a2117c08b05ae017c05e80150e7e1cd439d8741045e176c136829f0312062c24385d11eaa0274176906f07ee0f0a14fc08b045e1d0439a85df0bb6166c17183a90756033405e829e8ba31cfc02f8023002a39741f8857f14d23e52136c7410e6a08bc2ed859b0bbe1cfc04582d7022e032c011801f002a01dc0c882e3074a06d492a857f23d2121c223819101c6017c02e805b00a2441c818918901f2071425884d304d90b8e2a58565124624a449f85150dfa151c4378aae845f13e411782d7022e017c17181b51eaa0f76284893285c71d0439d87350e7e022c70b83c307de0f72117c08b00be01741f8822f1ee60b8c2d4c2851f09167e06680cb071e0f3a171c05d00be3dcc3a0873b0e7e033405e83ef06820a041718f6c89f30b5c08b83f980b60552117c2d703220fc4117808b006a14240e280e3019a02f42cf8933057e0ea414fc341053e0f0a117c2d700be016c8128f450a1208ba1f8c0cb017a007c00a81a7226e0272117c73f019a017c02d8021032224cc1d283ab056a25a480c82c3058a1d0439d805f053e08bc86343dd819a02f489343c3a406017c8ef9016853f0054958422f819a02f41f783408117017c16b8eed045e022c784829f1d3a0f0c2de805f00b639ec0e280f9027249f43ea87bb111237d406580bd003e005407581f907ba06240c8818b1c923a2c04f809d030237dc35085690e86173478584d70b510f0e02f805b1cf60b5c776822f053e3a740e280f9027249f43ea80eb0a1207e40c481911c9203ac02f805b1cf6071407c813923fe017476180bd00a2005404e82bf07863b5c16c850909f63b8448083010f450f0e075805f00b639ec0e280f9027249f43ea87b3250a017476180cb003e01ac183822d23624b4427c837f03f205fc0c58e8a85bf064416f436f817a005416e809c85bf0374042429f80be022c0a98f088117017c06580bd0046005453085590a4e157477f8447053e0b7c045859304460dec55b42df80b6152c08b8156811739a402f8df501161d0c1fc91e10ece2a42045c05f00b639ec07c805d1d86032c00f83f1111a04e43dc882501163a2c0bf886b06fe3be418683710785022e02f805b1cf603e409c87b30f26008c00a8447095a017476180bd00d2022c724908f013a3c1c16f82e909a63b8473c80ed26bd022e01d9187031e022c1bf82bf07590a7e5308023002a017c2938eff088e156402d8e7b01f2165c14f836f00be392408b8e9d037e03741ee436f84263f8214fc023002a111c2cb8e6900ba017c761805b1cf637d4847809b1e0e01b426983f71dc20c0407691b1038a072c74e8a471d1508be16b805f00b639ec07c805d1d863bb46fa8117019602f4011801f002a1c741178f090a72153c2418f0b1dfe45dc2e885df06de1cfc46d8ef908a61ecc9318905053e3a2c72e817f0afe0e8c52c8a69a3d2111a14fc05f00b639ec07c805d1d86114c3d99263120a4a1418680bd002a29a4724829f013a0b7c75782bf1dae089c1534a698076063c092490580be016c73d80f9031206b4092803b1c91236e1f8805f019a032c4358e8b079e1cfc02f805b1cf603e46fa80bd002a0dfc1d18a591c9200ec0c7927f0f5b04943d687c090d7032c00f886a911b017c02d8e7b0196007c0e881cb1df23a2c435c19f071e05fa1b7d17700be37d41b745d180b617440ab436f9cd21d0a117c54b00be1c7477682d7019e032c05e8023003e00542b2815306de08bc2e4858d0b2616547858181088e129404f8e8b1dfe3c1c724804314d10dbe3b1871c845f0b5c02f8eed0e3a16f474e80eb07ba37d405e80150bb61d0c2cd888d1cd2198477f822f03120644724809f0d420272117c2d70086017c075805b1cf6071438e85bd01f201747618df300a207e43ea87ad24fa049446d8515084e0dbc1b9854710d621bc46488df045e1c54482877087bb017c02d8e7b038a03e402e8ec3019a032c85b81f90faa1f4c93e926d08a63be41ee83cf06fe0e3c40f8e8aa16f017c0c88e49019602f402f801f002a06240c59139013942760c890209c2f005401082ef04bd223602f90b68e3b017c776805b1cf6427478481531d3a008c00a91650b8645b4391871d1dbe112c70b888ca2db017c02d8e7b213a159c784516580be016c73d909d1f823c2284ec5390aa6155c1498ab69d37017c74d84731d393b7e02f8edf1dfe12147864edf88f6391e2398f04952f11cc723478188e63b7a16bca9705ae017c3c08eed1d9f11cc7754e7986023b3a730c05b08e639e23c0c2d70f0205447304ecf860e3b3a54bc487152d3fee16380869fdf17bc30c4a9785ae11f402f878122ca05447f742d7804600542238a970f02054416b4e6580ba03ac7494e5390660f526f6cf2715170a1479545ad9db20fde7af83ef87ee0fba16bc2d71bda138454b878100b611f472985430b5a170c0a98e568b5b2a2c28685ac9517019c0368e370976))))) (q (q (q (ReplayFast.packedGroup 6 0x19f456483f71d2209fc74b413b853e008c00a81a108be111c25682d7011610640658e6922ee132c2b285bd08f613541df854b01f204ec22a85430a8212dc1b9850b00da01a47888e8d0b9a0fc43a1450b81d6071407c805108ae13e619c81fe86e70b5c045835b08320a7c06580eb038a13541df80f900a213e4036837308ae49e442581ff03f20dc424d818b07aa496c2b744f987ee3b8a25bc08b05ae03e40d0854b053e135423d845f0aca04ec2a2842506020c3c045847b096e29ec35f88bf10be486225bd2bf0e1d04ee07581c50b7a014447f8a91027249f409d91b10faa0c040ff877d0e29117e04581a10a122a142a18fc081970a7c0118015088e0a7c1df835b096e12e41fb829f09761064045805d0196019c71f8e4308f63944564827f1c79032e14f84bb096e12b40d0841906b6054c04582d7022e032c00f845f1d2e38ec26a867d01da13e40e981cb1d463a142bf8e5d037e060227cc03b00ba3a4c180805111ea0b1c5648e9088bf0a7c25d84ad034210641ad815305ae03e404580cb00ba014400f81c509f238fc72184d501d61424180845f08ae150c0fc8e4f03122b44281c57f030113e60e282d700760374284909c88bf071407491b08787097c30f43738f660f0c970429f8116106414f83730f020c040d0835b02a63a6c0748edf0e46071416b80f900a2117c54b84f908e614240ff845700d6000476a8ead25c6410227cc41906e6022c19c878088bf022c20c829f06e61e0418081a106b6054c74d80e9038a0b5c07c805100ce064422b850903f1115e3ea87d124fa1e741e1c45702710dce20c81a106b6054c04582d71d363b7c0e287231db243147af9041057e0f441728a970076064406e8f46853f01742398ec08343022c23e81a084db150c72f822e8343022c23c82d7022e016c0ab835b01160b5c23984d51e06142c136829f06e607440d08efc86e703e4028927900ce01b47268f0f09762b3214fc0cd01da140a0d0c08b08e63c0c0d0917703963a3c435837284db022c2398f03034245dc02e8ec706e23bf43b185d50eaa0a7c1368ee4853f0a7c1ad426d8d763c6a0d0c35b0116142c16b80f909aa0f0c2398f03019e033406580bd00a2088c0c4845f09f23bf413683cf06fe06843d191b124e2150c740927f23ce05dc74741a1834204d42848a8483430d6c045865d08e63c0c16b80f909aa0f0c13684f9019602f4111845f0a1607ac6fd805d1d8e014493c81d3039614241498e8f140e2adc0d085ad133a3b9413f92fa8a17017476380cd0602140e8ed8ee484db37ec285850301c203b45278e4d1dca09b426183f689f3032c05e83c30446117c6fd805d1d8e0144186837103a239a493c850b0a0603b45278ee504da0fda22fc06700d239340ce8e8e87870174763805107ea0f947728efd060203b41b881d107850dce734919886b7022c16b805b002a008420c8e7701f211cc26a8e251dd60dcc0e9854306b63b7422f803b008239147b18eaa88bf1c74256845f08320b5c02d8e7701f2022c26a84731dd60dcc0e9854306b63b742e887b30f2613e4712805d1d7a37c406680bd00a239a45648eab044e1dbc2078eef096e12ec0048e4501c24bc4043471d8832022c2398acd1dd5117e20c808b08e63bac22f84ad15990d6e02d8e7700ba3af418080ed06b50dce27c8419011611cc7758e2508f63bc42a58ef30b9e14244e68293156e3bcc02d8e7700ba3af402f837106e63ba438788d70eaa1d4c44b8ef70c5a2ab4554865e8ba313e420c808b08e63bac712847b1de2152c16b805b1cee03e402e8ebd00be114c774822f1de6173c2848293156e1d543a98ef70c5a2ab432f8aa91136273446e83730e1d16a601180150982111a20cc47d011508be0e985430271022e02f808b045e4384045805f045e106424891728833017c117808b00ba43d400a80210502457c86743c391f249e2117c419011608bc14f85a915920f0a2d4c29f00be0174248910f050a455220cc08b045e0a7c02f805d02a638b420c82852219106602f805d0912486a1b7c4870922463214fc3f51ebd09b606580bd0b2e10620d6c1ad0e8508be045822f00be01748468281051242148538ac9090e428a117c22f0116017c02e848709220f0c1368285220e2b24887426d80be45245649154845f13e4284808b0922123c243826d05ae045c06680bd00be008c00a822f07c60d047b5844706fa462c8c685651ce508be16b808b045e121c248826d06de123c2d480f91ede0a7a1b7c05f00ba008c00a8e671c3e441c1b7910e8b53017c02d8023002a381c8189033206a0dbe3918f610b590a7e02f92cb06e20a048c0918515924352136c22f05ae045c02d81570a96022c243849107ba15944918929127e145437e870f20ae235a117c2d703220624045805f017a017402d8015090e123c248822f1c0e40948088f45206240cc81a809f09821c8c2d6901e845f007c0c480cb05ae022c243849104da06040c8822f00be02f402e8015053e399c70f90f51ee6441c887872305c6027c04e85ad098616a41b783c28b53017c02e82e31c3e1c8c2d6877505e50a7e16b80cb0312007c0458487092209b40c0848f0322017c14f8f8b1f2a3e747028f9b0e460b8c2d685a885c7008c00a858f088d0a7e065801f0302022c16b8117017a016c00a809f013a) (ReplayFast.packedGroup 6 0x1bec46d86109d63156c2a88dc29d5b19fc3874ea383be042c0c04e9b8e262b4646b880110be2b4274bd3990a553a4e12384250c3d3a468d3923921ad37be1e28dee9d1f19d414f4e6d9092233c46b922b1cda1c42746c6cd1fb93a0634285ef1d013a2e2f1866327193a1e3428fee9d0b17943fb4e818e12195273fc6bb1fd539e63ff83669ce715542af8d3a9ccf047c733471d9be2153c60c467d8cfa1c72734c5171f5248e42944e6783e639964f58e61a25a0f6a72fc01d04c9397636a87429bdf1d946f74e598dea42d23dfc7bf07b1394622d86309c9f08d430f4e4d823e435a724c4332431390e234865e9c7f03340184e3d90ce38ee40489ea9c5f110c12e861e9c4b48ac1b44e1f8dda1bc460a4e17a45627aa707c443099d383612a867923ed261602889849c0f15642ad8d6a9c0b0c4c1a4491980a224626fdc53127320db26fbc051142d37d63778acc9be719dc4c94df18ab215345f94def8eba1d6c38588b895cb1c1c3ad4adf820a04b256cc5590ab615346a94ad18a561b441b44acd8bca3f72564c6f1023e3cfa55dc5590ab62ffa557c55520012ab621989849557198c7d849ef8b2a27ba080c1cd02010b8e33282e29553039c55d4a9780ae4d1a3f6c1e30fd90fee27783fa8ef7039c3bd4a91807a3fea526c1cf14992a1610990d094d703849b04a6983ba47ea532c3172661296607f918294a700ec7584a4f874a41323cfc0e10f3d0a9e18482a691d70c2c47548e5806623924b9c59112e516a602785a888af134c22b43f1862a0fc2523c1e30a050d6e078835a85bf00ec16f4a3b8b2e407250fc31923b5281e331910094030c8c95148c581b623124f2c3a1242116b60f185ac939b1d8478045dd83c617724dfc76124750aee25484a7005e108470682ba9353006c00e82b701aa129a4cec73d0e621d5c3ae86df072a16124c5c6cd0ae525ce0bb858692df1cfc39e896982ee1614373839e92cf01a4035907892b313c418f80d6927f1b841cc47f58fea0b32417c25905a11fd641787f50a0228ea494c21912c520be3fa882f0de61cc4036806b125241c434c86110d361a9436286cd134e24fc2cd91c9153a14142d88aaa927f1cc44d3859b0d3e47244b285050b6225aa499c6850cae195419084ed26ae497430e49298de6282a417c6f300da01ac7fb806700d646dc35d82ce8feb1bcc398806d00ce01ac417869f0d3a295c4ac8a0b0d32184434d86a50d8a1b3c38587590fea248e8db82ce8feb0ebc19b8a0126d61fd2417c82f0de61cc4033806b14a61a844b78abf236e0b3c19b8a09141601a4036806b0d32184434d86a50d8a1b3c473870b25121d641c583c513e120be49489230d4220bc52b492980d6019c12c82d10ffa1bcc396492392e620be83885e5116222443fbc2551ff11fd61e289e4859b0b343fa89870d4214044c547f58666251a166c9a9124622d43fe87f5059a1b123fac923115e22fc3539108859b248c4588891059a251c34f86a11342262c2f28679105e180a166c7f51362019c03587f7059a122c12886851341248e3fa89b100da184483886c513421a1434f848b0fee251a417c43513211fd64d487f51162236485686fd13291fd6036806700d641c434d89a10d8e1a7c85687f5128d1fde036806700d620bc4d882cf0fee1fcc46c88ad215a1b1c34d47f591ae1fd41674905878a1d62417c73100da019c035837b13020b3c48287f30f8622b4417861107aa1b141d787090eb12416036806700d61a944828947059e1fcc45686991351241634f89a1135241c433c88af120322fc35f48ff8cd2094488048f9862a09ea471c02b00320992118c0ef04612376119827891b7402c38948bba4ca018a45cc4eb063e1ad2446c22d143d21ae3b1875a8f73012c0964781886a4bb23bec47d06dd19f633e88e28e770e7c16a92128e3b19f445c8f188e2b2fe46a0811f162519f623e8e588cbb1a0c3408d6a8ba3259c35f45ad822629922d4c2d50c2e098e11a82628b3f038426c88f48a171ba420b84b78bee00c222fc55b20fd115e20684af093511563208a8e883308ec90f43f7a00e0a148ef43f18c8609ea1eec3dd15b2095456f43dd849e094457243bf877e34042a88d22877f15342aa8d0886e708441d4876508010d6e16c804901390b8e37d85e3137e1c420d0c1a114d6155453041a18ab61544542408b869e470a028c1a100a2022c23e805b08f239fa0d0c08b08fa068216bc597037d0686028805b1bde06842a5835b011611ec45d85090e462adc14fd2ad0e290686028841906b6022c0d088bb22ee0efc02d8e69159239bc14f83f71ce90a7e02d805d04fe39c20d0c47d1cc104ee0ce809e8197145c294405183420b5c1ad8023002a054c20c829f077e014403b80cb0e7a1ccc8bb82e3088e3d0c2cb8ad107b9032e065829f00a201dc0118015088e39a4265405181160b5c1ad81a108320a7c065847b09aa0efc0a9805d027639947628e3f1d96142403685a90e4601442d68eba80a301740a98e93038a03e400f8051027246c493e83031d721f5475f81f90312062c99c8e8680a316a402e81531d26150c764805106060c1475f87551d9901460e283bf01f202f402e8051002a115c0ff81f907a20f4c0c4818b1d7e027c743859f09864d2a09dc35b0342106414f83bf02a6117c8bb8e690276)) (q (ReplayFast.packedGroup 6 0x1bfc800884911ae12343884ac7958e032a8b7c16724e21dca8b0c6f311da21948f08c6d18ba4804645513da38a4bba819c1b9037a03bc05050298a2e46ca7f3c01b005e111a7c7c72d10120d9c36590009ce71a3c30c4e0f8882187a4fdcd430abe36aa3a6d265175d1d262cb869d0132383a397c3330595142e37285f3228913ce6e985171b5d0f0e1e18bff270230ba1e1c3c31576157c5f843c397ee157460742b398f2157462e4243a462165c34e83a5048605dc159874d07360e7437386e506c201cc2c4872f0132110c4fd81bc85671a748198972848748c42cb869d0dee0f0c2208443056647ac727874926c24d9c279802b0486142c3474e4f80de01d4265474995b226140288a1d23122902159c2b324621d941be47458a2a407a279c3a526c24d9c1cc874925450ace1e185670566016c0ac42b3874a1104221859726be48c43b28ad90ace4d849b3802b25461c2c3a387490e8a11b49b98399270a05bc15984f305ae083c1a380d709a23f9c814913d22c245ec8b78f8f01f2074c07083030a864af2279c093211e13cc06b4ad99c9e2b64739938aa54700ac29192a2a04b4d841cc42458042091415980d69c9f4e4c8128e4ea72736646d785571a7d196623486589daf01c401391448787165c34e8ed70785393e6b2854f1b890f0e1e18e4ea70b453409f80d1245d393e91885970d3a0e94267938500de026437087491c9e0e629c2c5970d3a133c9c2806f01324a8c9b3538b9b3e154c6a34ed79dae1312727ce4f019a0acc9b35385874a1b8c37385230c3e05cc90943c3805e00742f883c2a70714142848beea703154c60e52398e0e0f1496589bf09e216ec0629238a6ff12a49bec4e909d6402a9b8c15f26e14dd62f386a70d2d2f2e37f86fd17950a7e376829ea6e70e6c1ce807326c14dc62cd8f6ea6db01c4039839ca6cf0e949b0803126cb05cc8a2536186be0d84018535f80e201bc0de534b8be6091298dc39d073601cc370931aa3e71bcc8f94f6f9ede4b2a9a3c3c508014cde19b8bc2a663324c6448c73194e16748e4523983c648e2627cb5f2592313a98dc765078a48bc1ce92fb863e1d6271fc6fd0dfe320a397c177074a48c425187470e9a1cbc71f922ea5cb03542dd52e38732489c37452cb8eca0f143ad52b191ce48dc8d952ad882a129a951c6f706be17cc374529d9b1a14046b2472b8d0a1caa945c215080549961278366a4b7196c32b923b89de11a291cc0d103d248ba918c6f70d3a2942557c6ff155d489611c825ea43f057c2b943d9875e07ac1ec5019a032035a90ec34f06d2486e1ed8117242307ac0dc52038ab2428a8fdc24f1ff147d62af91e18dfe3db28efc84910560f6a8e5c6a50d7d46662828d949b0714146c1450b8e16142a8c5cff9194d42164368878a0171d84805467f8cea19fc6b44def874237bc3b29084a3131bf47b651879a362ecc6ea8c91066e096481e5185a37a235c3678e94a3071b2c7c85181808a02728bbc2591fb925c63798970a2db093c8d05165976a3fec64951518bce379a8a4c5f70dd1199645888d90cc945161cf839b063a0ada712c6ed1c4944e695287129c4b3db446786cb1c49393e72782b6a26f14645cd512d903e0f5a808c3272021449e28c8d9e9b971bec37e8dca913b22744c649498866264c44ec9491139448628b91098a2a36f2883c6f1109143560d482f8a1a347d44c650cf886a10cc69b4e4f8be6393a2fec5fd2385431621a901ea16f15642198528a16b057c14d839ea147145c80f509d869e2324546508d8cc2267612c8f4292df03bc04e42bb8e7a25bc15d84eb13393f1e14d8fc6a10b0f1449f5081a73614c283dc17b079a161436f875a9d2f153c28a8e96a0ef09bc31b48d591422352837c34f0e061de2834c26f08b643a2567c6210c36110c56750579ff231f26cdcd9b1b51413648a836ca0670e942c784a102ee25a42c286e30dce484c1cd861f063a12ec15b81bb203200844ab503190664b3271ece3d21ad40962a8855d1a95407e3789372a03b01dc1694f179e2e46b27f0c3a502ee3f8280cc093041e06ea80bd12d06d940460f583daa0171c1c3ab50078d4a1a52332c6fb0cc9029602380a49ff709647fcc34f06cd3fbe21a86f111da233c5668851112212d4162878092d316441d28968947b108451e4ad795ae1cb27f5c5510ab636fa7f0c5850db21d0a7eed0810e593f0627580d69f63047c74d4f9d808e027a590c55516413e560f992dc9f170c9c1794e9b92fa3a6a7c2c56721f13dce290817d0b093dbe37089e48ccb19943884e3b823e38ea7b6c6f320013d8e83d85309dbf3b7c6f04f618836139c253493f927e1d6a7a3c15f0ae13d162a88b289e8717948fa86049e2f0d3c78b4f3f8bca274278dd23f21ad3c462e3921d0e1d3c3e01684aa9e1719d433b8d709cb30e9c72c4f078dda1bbc61a4f018ec22b9277ec051148127f602889fc9df31bf45574ef1805600b415e80d509553ae606880d31d713ba60af90789dcb14544524ed780463b5a771c6f50ece1d0a6cdc5551b353b7e2a68dc89db3045c7b54ed7819e12aa76ac42309553b263b189a69d8f1d943ab4ec5a4864d8a760c6f327093afe432889c931713ac18f8eb88d87262c36086c30d36272c2b9498b91ce3f7491b898a8487090c11a861a9d730af401784aa91b7) (q (ReplayFast.packedGroup 6 0x26f427f8c07145b31bc51f8b96937b2fe46998a31145a317c24a834f2392239c8f9859b115a26f480586c7200d2e4637a8761074a480c5c8935f1b052e469c28559172219dc9b84b9188661bc4467901f245614545c88c02a70b1bc4467922b11224e2c3c08435131a19844e6854b203e14545f9825917014d7e2c8935ea4071bc49c290cf24064e4e6318b8b22ee2ff29c2d3850a2e1bc4467922b271610d48e485bf21454e2e5be8c551ff62fba9c2c559216b10cc8514fc78dde12544738acd216a31a2734c495086a032c734886302be22cc7e3839ea70315644a453718de210d4868535f8d461d0a98dc4350e894af6377899ca54716742e35239a28a0e7c0159238a53b050c2385239805e148c9b4521d8dde3d0a634d237115a31a290dcebf0c1547d621a889c9be326fc18f82b68a170c8c52f4243809e097a0b3c50b02ce303c0b3850b04861d84918921a82cf142c0b38df10e3a2fda6f8c1670486142c3b08c1924621454602901f085e2fda0b3c24302ce1d8491841678486059c2858df1074a164437b87610e8647d42cd86f10b2205dc1d288ed077a21940f581b9022e435c2828c02a3eb16440bb82bb0b0d059e8fa92310ec2059a8fac50b074a090c9c18c2d183e301460785170de248e45a5876117ca0cdc8fa521b8a0a3002499c5ef1265484e352859b2015480627885baa3eb21248e4882b0b360f541d78ae494ff1d9453f51eb8e161d628bdc6a5075e26fa818c33916d540a6818872c9e8f0ccc35f4e8d866e230a67cd2370add294e06e879314a524b643c886101951d361bd892c8a17090c28583a5155d142e12183a50a1616440bb874d134b122c4d289cc9727166c149474d8e9a090c3b092310d0a19843798b9310921f8467c4b938e9a090c3b092310d0a19843798f471d19142e121876124621d34814850b172534062cd83af1e012e4e2828b928a171d849188e8d0de61d8491888e7115a23b443e850b02be31a437988ed10fa4b5439688091721142e379872d10120e942858d01069a47cc1b38117048e186c30e873d206601240de4b938de61cb44048b9323f631aa634c495236615c4366859b0d2a1a948054b91972247ec63450298cc21a1474686f310921f847a38cf98a0a2db46238cf9049e0ccc8d04f47909222fc2828f470a122df27a3c3370d7e14243538d349d1b14142848d369aeb10bc80f4d018a164514909801b005e111c30e4c4f86721afa5cac02b005e148a3a6c243074a1d34557ce2502ee48e23a6c243074a3a3424589cd23d645ec3798761246223b443e872d10123a344e6854b074a313c1a78367048e2abc5ca874d214640a4212815f0a1618725cac24f17292abe37988e7115a23b443e872d101221244158b9f1aea34046d08337092a474430883af1b563c042f7859b1e8e2aba627cc7918da322c6278517075e47242cd8f00a3d72eec8b68c98a2f716440bb89a4a2db1bcc51f49a582a62692746c76124621bcc33086851d1a21243f0916d10a2212445f86bf0a021a9c6b0516d972a31b48bd916d1b1146ae45088bca2f70ccc5ca4aaf869e3fe41ed8369048e07ac08b861b0e7a06e24d4c3310d7d2146199833916e9090e12189a910a230242828c2e90a3090c4d48e1f22f62abc2ad8850955f2f245578c0aa2f726a46078e1f178d26a60b38177074a26a4712c3c5263526a612189a922f638942828cfa9c4b090c1d2816702ee26a48bd85910a0a1bcc5cc8e2518e545ee4d486f302ce05dc2c883a5177a348c19b8849119e20ac915921d193545be27484a6a2c3045c0dc4e25869e0cdc42491f31056486a4d4c16704862b6471286f31352233c8f08861188e312c6228eb1885e4862712c9a923c231224d4c6f302ee16441d28e250e5a045c41990330372006c0f5914507ae1b9c1d7858913520e72746cd630a02362a3d7c3590f5e048a5e3cabd18312b1e1a791f2957b1bf455e4a438b361d6a4dec6f3119e48ac7fc8041069e23b443e808b0bda26f251fc34f119e28969159264937b472445291b3039e17ac21bc0fb22dd059e1218167086e26f44fdcc0909fe2ffa4dec167048610dc1e18e1f10a3214427f92df1789214696f8bc68b4315b49b88572896b46b45e44437878630145fb8bcf185e303c4fd8c1e82cf090c0b344298b3615b20b3c37f031212d4428843702ce357427f8d8482cf1bcc396880911da21f44328189137a2b6428b86f306fe14ac851811b024210bc2148c65148628fc5c68d71239246cc2d081670f821dc41258ff8937b467c69c44378de6156c51284371092235c8d6855b0de6316c476842f10ca14a43648f6c886f289428b855b0de60dfc42490a311da1cb48f088d7086e10bc214886510fa20244de89b918c62d5c29591b32392046c2d081670f8246ac1258770944b156c8f0850918a927ee21786ff158d214694e86f30e5a2024476887d22c2157475882b31a6235545c28a25145212541a786ff0a2e3ea48f983672392470c07d81210496073c2f5916e896b45ec25a8d4709fe35e225ad1eb096a31dc8fa8d3c896b1bcc42488d711ce22b4396880911da21f442892010abe315c5bf8d45069e1bfc24a83670e22091c33084b5084a18742f7861113f512d624a84b50b7e0b14746856ca403478427f8c56a3d7319c8fa8d2aa2f71bcc6d78c791a7e) (ReplayFast.packedGroup 6 0x3f61d2835f1c4a05dc00986ef03de36b46d78b9f1b32368463c85e51c7e14649358c0e80270d7c1d28e2502ee0efc22f855b002603f421691e1190d10b637785e5085a145c21d938b16b510ee37f909c885b478464040fd8ab64622009c55b074a38940bb815f078a1d943778bcb0026306c60b85e50a2e2a3443b88af119215bc1a6859b07321d7414d86a50d2d004e2ad8fd5184a2f342f285150ab60f1437783a5132e26648d688d710be22bc46490d70a520d341ac80fd086a10b421d839900260a6c42786970d36137c24d445f877e0d7c1d28e2502ee057c37781ef0312117c25a8bad22ee322225ac5150dde12d42f28b8f1bb512d646788ed1fde21f496a8c9288bf1bbc60e8c27136226b461d8bd5157614542ce92d50bca1c142b0854910f210b421d813310c222943d790d6877f0d7c1d28e2502ee057c37783bf08be1bbc77c86ef173645dc63a445f981a302c2aa92d510f2236425a43bf874a38940f793851b3d0d7e1af81ef077e117c2ff86ef119e2af49158ba91ff6320a2ffc35f03de0efc22f86ef178d117e37781ef1bca2ef4617867913390efe6d68daf173e303c8de8d9886bf0efc377835f0ab63a3a1afc3bf0dde07bc1d2835f08be233c91588910bfe15346e78bad04b24bb4293836c8bff1bbc0f783a508be233c91591650f02428c2f285ff23151e0637788cf245623b443291650a2e14ac08b87811ff23fbc12c8bac8f0332249b893310b3a057c2cb92110779117e3778b53183a309c55d8c3b11da16747b2886510fa0ef49778c0921ae07ac0af859722c10d7e22f83bf03de0e940bb8a7106be329c5e19337069e096481e91bb06cd0d7e0f783bf14e21bbc2f288cf245622441af8259175a3b945b1435f83de05dc2c883bf0f023fe463989dd13b22b34373835f0b1129c63778bd5183a2aec61d87050a2a179480f91c3086a0d345668c0888bf0efc6ce855b0dde400422f8b7116f22d5437e85150bca0d3c33a8a7088bf1bbc33a845f133a1bfc6285001979640026cec3bf0dde07bc6898d2917da14542f288cf1fde314a1dfc1ef077e36749c051bd84b2179433a86fd2379367637793890aaa302c6ce8b9b271719d44ce53898dde3a3a566c17715994e0637783a51b3e2e9460a8259270a0cdc9c0538582be05dc5c78da6a70331fc81e8ff923770ebc402839d0f860a6c16543bf9a1233f45ef8b6f1a0e0efc37e82590cea1c3c8dd90c0a0031bbc800537199122e3c6495365a73214ba9afccf90ffd4cfe94580d69a6310d469845498a9215ba698c4331a6113de27b89cca66b14548e55047913e1f9c8d0420fa67e22520f7c20f03de059c64a8da9041e07bc0b38bb70de2233c91591fb1851083e0f7820f185a32645dd8259069e1bbc8234df18dde37c479f45d18cf20ce42e890c0912f227c44b8833117e4c0e1ea917b0d7d49ae12c834f1f85480e1d2802b26c9472e38293351ff144b63bc88952181415e3b08ae516da16ea5a6cfef119d083e0f785e5041e415c37788d1113637cc5a68bf6a0af1bbc6d08c0f1b3231e482b8519211b1c141a79334a10b026416b5057973e3fec63c501980ea4c0a1afc59102ee0e94251835f26c1401e4488a06841f164437a8167074a1d843a1820f0d453fbe1a7870511493b961a787051dc93f1e0af81b89f230d341cd4f65892a3fba6f8c493066e1bbc39687fd05a601dc468889b25da10942634c078dde2122557c5e50d2d269612a8d8e91fb096447e82d10ffa227a1afc12b013206f20f7c3a5155e059c0f7820f06be301c6f889a50a122e1a4d2c5970de61d841d28c6f259219841d789a515ca2db40b785ba9be314246744c078a122d3637988cf27262244742435f86be14245fc435f980e19e41af8b4d168d0d7e33c86ef18dd083e3b086f514a2165c1d2817714b22b34373835f1eca38541ce8075097e166c2dc83cb03760a4c10780d69bab1a944df4d8f9ff224548604499892e12649344d839f2243025a6cb5116922d1428b9381169931be19b92c918d321241d788bf18cf472c4df435f86be0e446f84c47863e26fa603cbdd17d62f8c5f38bdf0ab2300e21986770a2e2272600c8d10bca4e225cbc5e70e061a9c5c8c26f0c652e3e8e292d496db1d844df84f115c92b362cb8a59074a3b5c8a2839f0736008418e83cd203129662db84a10b0d15268428548946313a42dd4a2d89d628f425549bd9f5226e64e58694925b14bc75f898c83df0e9455781ee90e309648234561925a4bba0f7c1ef137a059c2b08c1109fe1bcc516456197f22e1c8b68c5e89ef0d9c330895083df26f40f786ef1826233c9158ba306f3096482b41ef937a0de44de81ef0dde0e94467922b17e213dc0bb8591134a42345bf44f798b63fec5c141ef83de0de627f86ef119e48ac6008c671ff62e3a0f7ca310dde1c341d2818906fe239c42488cf246e202c456882b245641c49c584951f8e31a45668f3f234e0d340af829b0d4a0c2c1ce900b075e166c8e486c90a3a2fcc52c837903de1584438926d225a47ca0f7c3bd01d613dc0f7926a86f3015c1bc89b8946333845ef86ef119e48ac27f8b6d1ff6311a4dec1670dea1d841d28b91137a363c6b4842f0ab2428c9af8dd4937b2e4437886f50ec20e940c4837f137a28c49af84ff1b0128c65fc8b87147e317a4dec6f10a2e)))) (q (q (ReplayFast.packedGroup 6 0x2ecc6ad8259066e10cc33b88970c15126660d85150be90de66838d451746304c63e83370cee09641bc903d100a0ebc3bf8c668833004c370839f0bfe004c1a686e70c0213dc28b84990832182628b85e50dde428c467843317023fbc5ab441988322d1224cc4990a2e179437790b517e64c345e244f78bca1bbc27b8ba716ba18245c144f78e66179412c856509ed1cce2f286ef182e2f345fa86098a2a1c148f78df28c0316c470a45ff80261b841a686010bca1bbc3048b9d0bfe2e6c5a38b590e0a1de444a87f68d2f1a9c72846098bca1d9c37786970aca1c94330860918162f7c5e483370a321c143bc8829117a4c0a34bcc77181a09646c786771a79182612c84f68c03004c1d285951dc61b9c0bb8589097e4dea2fccd1d180633ba2fac6ef203e10cc9c945d184a21742279c4250866290427945a399f2239a2b0c5e50dde09641a7912c885b07ac8ef4419886619dc44e439f8ece159485041ef8bca07ba1afc3a5079a05bc1cd41ef8dde07ba168c4331a71026621a809885771bbc649908d22c9091610985de8047008c1d28245033a0aec5d28bc31cd22e6215dc2450046067434d86ef074a0b442f282bb0e5a233c404839f1cd20d7a1cfc69b1b3e3fbc63f42d19b6a43146ca42bb848a008c0ce83a5182a39a4604424580460aec0ce8da71b7a4c6c6c24235a132201a0cec3a5002616543518ee2813310cc69740238576004c3b183a51dae165412280230e0e168c34d8099043238941e28401080605bc1cc8313056e008449485df0b66035c049815105ad026638386f90dde02645e18b630bca022a04cc6ef05761c1c396880911ce48dc2d180130ec60e9476b82590132057c0b7856f0ae6166c249819d084a08d42798ffb13b108d61e58399063e1d720cec6ef11a2226c80f92ed1b690266383870b00261d8c1d2839b075e1d4c30040238576004c3b19203074a3b5c11a8245083202640118ba5214610cc5c640238dde239c91b88d10f86226c34d82bb00261d8c90183a51dae0964168815f0ade15cc2cd84930eb61d5c1e586a500461cdc2ca8963033a132a011c16f0b2a008c37485e10c1210942798ad31be2283a168c2bb00261d8c1d2839b228a0e7c9149239079a008414d920d0e6e0b442d980770eae13ac8f440998576004c90183a51dae1bbc37a923900461ba42f0842d0bfe02644b08b4d129502661d280130dea3b5c90182bb2472008c37485e102de1d8c2fa83cb085a17fc34b80990bf2006c2b045ff8a2e44da2b0c15f0dde239c91b85730926112c279442d8dde0964468889b07b2181220cc24505761bbc21682bb00261d8c90183a51dae1bbc37a9239004617d437483af0bc2461c20c8b5d173a2e9c1a78705264d1066377899d07b319842b289cc848b0aec009876324060e9476b856107b208d610c8e25078a4b2c201816f07321d642d984190626489c15b802f046a091429184ab012617d439b91e88ac31c1c3858c3b16a6158461c43d98bfe004c3b183a51dae1bbc2ca8733182a2d4c4d7869b17da23b4432887d1092428c295882b084a045c19b83d902be05bc7d4856f0926166c27983cb0eb50f661d2839b07b206e2399c2bb00261d8c90183a51dae1bd491c815f02de008c2fa86e9079617843998b51168e251428b869701322d3c33186a7113a1ebc4de4733874a004c3b186f51dae480c15d9239004617d41e583af0dd21e0439947af884a124c2794781931e2ab4851473382de0e9400986f505763b5c377869701324b245f5856117d10266009816f074a17dc9b380990e6616cc10b8ed505ae013427947338ec61d5c4b186b1042d1a6e28b91268c0318040f589628c031bbc96e86008d2f105c21184f28c0334a42b08d268bff0aec60b8c0d0a2a407c2198bf48beb4b8c3ac45a38e0e1c2c6ed8bb51bb2158633186a701f9008e0b78763074a1b7c2918023082e1084279854987964bec1cc44f38ec61654263819d0126258c2d980d68577004c3b183a51dae16540bb85b10736451483d89731fc20f2c01082bb2452296406b44b7939646ca25ac24f1e2d126e08b8ac689331bbc438445fa306181219ac5f5096d092e2aa855b173507be12c834f2395059e37e86ff1901004e0098167049607bc6d486ed157a36fa125c1ef0026059c12583350dda2af45d5433583de059c009824b0dda156c96f8bd1049e3e3a125cc1118f61bb451f8ba083df004c0f78167074a37846d886f1049638940af81771bae471496a8dc88497059c0f78c351bc22efc6f486f1066a375c28b845f109220ac467922b11da21f46928ac315822b14650834f1ff224748f982570496379c08b811b0e160cdc96483db076e0ee40f581f50936057c24c8fa889370e940dc922f073a1ccc97d445f88be349219ac6f1109220ac476888f10ca233c6928ac315820e940bb85911b9232842a6851521ae3fbc08b8121023617ac2f681b90ee207ac1eb85c707b60edc1dc85a3066a1e8222fc3af259110ee9608510885b200c8b243bf8a5614a408b8601203a0b5a1afcc091ff631ca160d23725dd03f6377884911ce3d0c45f88ad0d7e0b04557401381fa0e941af8e2502ee004c37783bf1c7e10b46e18c19190636dc2f2834f253110b61af8013074a38940bb80fd077e1bbc55e43bf8dde07bc6f28dc5185e13cc64d85e51699) (q (ReplayFast.packedGroup 6 0x4a6f8c1d702fd06b60d781ac9b971a841a14aa389aa14f45514dbf89b6103c2314da181f6070c0b44d9d8216291a3d5c0350f550fb61f683e10e8536660e993549b2b102c23a85270879363e94f8d49a732435a521c3af14852aae12a8aaa9a5f05dc373839a9a371b8436f81771c2a0e947f24cf982ee0e941cd4cc780a22872651c16125a9324608f89ea990f37bc2c14c7d86a20e1a633c35706e9310607181f72522018a605c55b2271300e1a88778956f14549bc870e94f70d5c1d88374905317bc02f805d1051033e06780cd0d69289e0288a268343068453d854d156d2e863b28ba08c9f026c32744198b221062494c76b12512a463508e2e81bf037c5484a858ece2a12534c0ef14d1237e3b088de969f1a7c5a74bc78de63c1a045c6f301152e8e37783bc9267015493c44c98e1224ca263c4c90e7a131a554c4870072018a469caa908fa47fc46980110006392a5cdce61253d2b963788f62951b0cfc19e80d693eb1d8c2c68ba293af0f14201833f1c49275641592a091bf1c1c3ab832515c921a638586b30eb1218e28c81610add1ca637892468a8f047c94f42e385c61d8c64389d70a8e176c2ef85b10aca324463e8ca718c6146437e89d48e270134223454797a616545798c870b1a324428c8c7d13ae047c295897d10c621744338865113621a440488df06d21b3c63185470e26329a2a3cc7d0b2631c42178729190e1634648851913ae1d8c383900b0aca1c942cd86610a8e493c301845119463a0464f49d7990e2a3463e472985c61d8c3948c8713ae329c78085650b3616c42ef8c910e82165428c8c7d15e62f4c08f89f50a562a362a78c6293eb21744339237101215bc94f836902be3e4462049d7990e0b8c3b189d70bbe175c2c685930b36324463e8b9b18e214644fa885f10ee032c257856c93eb1bf454649d7990e1bf42a58c7d18c614544eac9d511ae3ab24eac2e30ec6217c43b89d50bb6166c2d88c91019615b4212842f0866124c6388df9193d27562c98529085e31c2490c5b50bb51ca617187630eaa176c2eb859318c6152c2b28c7d18e2329c643842f0dfa486443288df1d590b8e3b18bc70e520b8c65385650ba90b8e171872910d6076c3b18757064a087c62883af178e07ac4eb89d5043a035c35885d50a9627d2394c729194e248464386fd17361c4a394c729043e31425f4d253179348b494f4b618eb20c7c2a4839d02220602394cc7d0de21d8c2e782e30e5216cc2da81eb04262d845e489be96c331f44eb89d517562d8410e80d696c32bcc0f58323029a2f4c08f83391cb63f3c1ed8281202d27d66e589f485c71c1c653821f18a21c2c65186f90daa2f1c0f587630cd61c4446b88e1100220cc9668b6105c61d0c1d58a3715e631045e992a9253d0b8e34f86a1193e31c45f482e2927324e43884be9886a31f25e3c21f18fa1bc40f58c51178e2f261d792dc978f172c63e876310d62b9464386f90e16329c2a88ca30cd641fa5d9c3ff17570c6498f4ba787920f1c06b495f8ec60f1c3ac831912bd2e8e2d885da97430e849a34b9d83e6171a5cdcc7d0aa2321a5c7c2fb05f20cf415e4b7980e201d42c44b5ba13e13125acc6df0dc204525aac6210c3617c422346518ca21ba25a8c3a904323a7a5a7c5f304b6186a5a6c03102e64dca5a3c2a1059513ce27985510aba338a569c29b26c52ab603a8aac959b07a41cd4ac185420e12535c03f14d52af60f09254957700ac7cf4aad882a00c22afc55f19721574663455f8ab6157a538c0f90271296618e82bc932f265c5a942a98d260aa2507c6f31c3d27be5f6824f16f52776190827693b3150c7b449cb8d3644246d3417182e216124dec03500c522f645e8eab1da642c24d7c35126d5267e12782948abf157c659499d849e4a1a4cbcbdb054230ea4c7c47b09223bb24b0cb8d177a15645d248bd92c222f24b9c32304ed2586145827f1d79252e77a9141050a43f24a2c09b1529247610985d6917b439c7698edc911f0d8c20b48718b2a3b8a427c10702121ba2414c6850e12196a399c73321ce0a2476e464f8b2e193a3d7c351069e30fa3c0c26f1bc5085e10b80d7012227ba399c28705223af2304d2ab234117fe28485051a5d17e619c88c28beb16543b5923489ef0c643ac44f399c2155c67e4499893215742a88d488933365c2ab8d3c848b10cc86840238046152c00987630b2a091220cc1770b110efe2ea85df0b66085a168c67717fd0aee2f2869483df13ac80c4023a712008a0cec43505a1008e011819d0db6004c2ca83a503de1a8c8a341ef8dc20d3437381ef05760efc009899f0ed608642ca83a50c0238941e292cb0b6a16cc20187590802166c352831908322b4c06b85df0126054474f441982be179420c869b137a15bc249887910c213cc06544198dde2ed46de8c9304b24cd21dfc013069a1b9c3778d9f174a36d463f82590bca1c143008da70d363f0a15dc6ef182a30ec60e8bd50bca14543828779112a37cc5ff41ef869a1b9c3778013074a180420c81ef178645dc65341ef883207bc37785e505761a6c10985f9119e1824396833710c226743fe83be857736f428a82ba83df367c5d28db518fe369c28c81ee88331bbc6138c3b183a2f5434d83798bca4c320cec19d0832004c37086e70c020e7c1bc849909ee145c2fa44f79a36) (ReplayFast.packedGroup 6 0x23bc79180eb26aa150c79c81e903c6481e7978f21240e0c341b8806912654d564778f2309aa03ac9a3c8d31c6d23be26a823b1e4e075c0ee81db1c6e3c8479c8f2f01ce150c47753418836115297fd3571e614bde9b482bca583039471b423b9c6e02fc068927304663c941458f2b069238dc796828b1e560fd41f1823b1e4545269398f26847708ec79d8e3701c63cbc0e080d100a6497418d827b1e4a3ca432486431e663cf427192df251e11f47b4423b847638da210c2d5068908ee97b828f04663c92098c23b1e5201ac1198f251e3e4b0419085431e7207a411286231c024bfc21081311e691086061823d0842452297fcf251e3e150c79c8225004e008406b84e91e6a38dc098c40f00b200dc982877b108204c43b752c184763ca41198f25005e009c010830b1e7a4b040db8f390a863ccc3298a8ea5830c2c79e82ff1e564bfc960533f83ca04fa99bc53d026e3cdc0e281531e454cd62748f38a6634a9c792502f81e640ba993c4d3081a127298dc00b026d4c3618a8f2b26070c8c948413d83a201541b8800d0f424a34949800f04e10036005800d02794bfe71b8643051e3cea960d2ff1c6e0a0479380c125823ccc9818276a58303cc7918e37038a01ac02980d908fa234c2a18f691e721e1c947879d25be0c2c9608f2ea60700bc0618470a5ff134c26a92fb9e6a427c79952f385aa0d0a976c1c706061e7296fc06b06121e82960c7551e790fc697981fe84e709cc11e823b04660bc41d183990f1608ec0158f23057e3ca41bf822509aa03ac1f88f3d06164b021f8c23b04660bc479283f11e760a3c71b52d987c63cb2960c05900d64b4494292e1038a4aa609f8f1ea5330fd479652918d763cf293cc4e9084149ae79491351e41494e2bf920ea47348bc796523585163c92917c1471e46070c8a68f209f9b3f3463e46398c7e18e2916c47308fa3c0a914cd091612047c5f641718b2205c2913c5191371484625984af1e6928062778a010ca600bc238510983563aea869d2ff11953ed606d92d89d7701140964eb7809a04b240ec1cb23fe49c43eb8139103a05a275ac5511a993aae02491088023004423142838506434c87e82811de90a0e75a828905063aaa75ad0b1051e3af24a5c5650e491cce399894a9d4f0a0c1448eb6851b04440bf42879d6a0a347da82871d6a0a347da8ea8851b3ad4146828f05063aea143c2871d4d480e6a6871521ad391e23e8e4684cf112c017826689eb006c27a51ef823e47ca8e6c595228d26e624a89b90ad93cfe3778f3ea06f1a848e64fbb805211c27d5c6e10dca1952409c2a1102500161d383a100090dbe330848106dd266e4cd8faa9eb73d6c81b818f1f753ed61448291051e42ba7aec5190add3d560c78f5c818f3d547da40c5818e031400283cea3d306340fc51e180e601c48e251cb80e601c49a051c587420e72567c69d159d46f6017802d06c546ee34e861891631bcc28c84951fde22c434a51498e16452222fc67b08bd44e61d59138a33b0e8c8ce82b120494676018817d26e5465e25085af0b050d5617c80f1013d04661aa811906d1462e21a898ca313462460a4c318cea19ac6185189886a30228c3c57f23cd3ece37f8fb31ff1461661a825116a5460e614825116951dde0278776a2ef09541278bb6a2cb09548fb51618d9e0d9a3c1c7831155451637b86f50d2144e6546933ea26f47bc301512d823e3022893c0e71551445e37a8d4717fe445608f8b1892731bfc49c510b9676047c6d751098dee4c2a862c12f02b136560218d94a16b0d44150838a97231c0c5c8502da1fa40b41b89162933f4aac4cf4bb3878a2db478089bf07421d945d950a191421ffa5d9cbb317413e2e1d891a907aa0a6c7c5509d8bca022a84cc3b123a115ee12890c0884310842bd84aaa11b0f141ff435d8d4a0d72226c01b0899117e12a845ea08b1a7c30d4ee7937e13248054bab89e22eaa566c1e31599319e1378c668d2f19b434b4eb5a08a3b9c75a5045a08a0a1414090cca08b42e414590ee9cf7014c02a80591cf507f62e181fca03b014c07282ff0f45406639e873f0375405e01780270042006c1d290249537103424e8a9b087d083e28b85e5086a180c24a820e9f4f14647d350018dfe42b2310c69d0c413d2e0c8818b1e953fee0e380eb0f4d3f9635a84f10eb53f8618f82bc94f71c0c1378a7a902746a41d888129fab1d945d3875a9f9f19d48684fc59f8a44548ca862d23393f167e2910b0c4a445a7e2c6290c4e465a7dacfb51e653eb67d68f269f6b3f140c68fb49f5b3eb40c68fbc9f9300b409f4fb99f923cec0c68fb89f231a047c84fc38322063c8224f9f849e094461a4f918cf219bc6f3494d929a035a7b4c03700c53d9601980829ec703fc0b44f43875206ea783d36905693be6274857f14d91f7618187dc9dcb103c26d84649dbb00cc0314ed78dfe1bf462c4ed586ae0e1a769c06b00d23d32447c02f005a223a41ec18d007a02123cdc83d0f353ab634f86189d3f1d9c2ef45a781d6169a577caef04de2cda734c5ef0d0a186a18dc23b063649ca730c41522dd396e27286ae9ca316342d885849c970c8c13d445f9c961b1c22f4e4ba30a1c42133c04f04cd38fe3988e8688471b8c2c28589084645ba717c4e90949095e12b928698031bbc6004e1f8c5a189c8b94df9855e))) (q (ReplayFast.packedGroup 6 0x18b49078f2b03323c7c2a180af055b04f47978f2d07c64b0a0bed20f1e56066478f81d303ca3ccc2a180af01ee0c649aa91b102db0454790802d005601ac0368f291e6a13ac15e817d095504560b68f3d022a3c9c0cc8f1f039601a40f28f33015e03dc9aa84d513b224cc79c83710eaa3cba0b6c8bb02da045479381991e3e0c5c797837126aa0ab20b6d3551176066478f81151e4e0ab479683711e5e079479984e3039602bc03480550f4e211c970926d0c5a03dc01681c107c60f3c1bf816d0ad238dc1a480c3095611ae9828f34855b079479984e308d5045608a802b04f1045601592750c463cbc08a8f3b0c860ab2235c1991e3e01a40e580f7015e24ca156c1e51e663cf427181991e3e072c0348055015e03dc016802b055a3cac960927306364b843d280d51e5249b4443838102da15a42558f3504eb1a4c3574115833207940af8661022a0c8c13a411596b23eac32a86e3022907960cc8f1f08d607947938f2d06e23cbc71b853f005a006400f802503823804317920f1e560f8c1e7870b26c20a241408f3b1e4a18ec374811306860e8c39d462f862e2a2a0f2c53f0056194c324929b03c914fe016846c88d741ac2768f3903323c7c26881d326aa03dc05784e71e6a01b4499438d8f6e2232156c31504e906660cc82ad1e7a0c6479583230707483c79342ad870606640858f2100d2043c08680af1c021aec79583151e4e0ab41c68e3705123cec23591fd1e6511ae793805709c64d54970438d855a066435d8f2b062a3c9c02b810b1e420e0c03480af0fde4b847968e3701c623ba156c10b1e42066435d8f2b062e3cbc1898f2907020c54793822d0706035405780f7005a4a1493682ad02da1a4c2b484ab1e690e0e0cc80d502163c8400f8025038607347918f2f14ca0d061908ded1c6d089e1bf8a4c8333066413a8f27021e04340168e0126363cec113846b1e65089e012801f0382066406b80d90ca23cbc13a8f2700ae042c7908069015e03dc01682271e7a18b435d84e31e56299471b8f2303863cb43d1877b0da649c479a837f02da15a42554227821a043c0cc8e0104ea3c9c98d8f3b0c721ad20ccc6511e5e09d4793805702163c84034810d015e03dc6ff80c309a24d541c68f2903323ccc1a08f3d09e213ac79c8f35039e089c20787a30f4249c44218a4d240e36fc1c1862b0c5e14fa1a0c6bb1e563cb436983e324160d020ccc2751e4e4d541c68f29045a1944797810b1e4202bc07b84ed09ce13bc79c8f351e7a073c2b5869303320dfc71b82851e5a1b4c795453f8a7e470a1c6d23909a2030c3288f2f04ea3c9c02b810b1e4201a405787a324e20e3479e86bb1e564b641a45207919638da1c6c0f7005613c42758f391e6a0e34526465182163c8408680f700560ebc32892fb24e24bfc27884eb240e3ce297fc65104ea3c9c087810d1c024bfc31c8f3b26370a2471b52ff8d6a1942903cf35149a0e0490352fb8ca24d540858f21039a09d4793805700d2043c08680af1c021e8c26a84d31e663cd41f9909ea4433cac907c2851c6d19469aa8650a40f193479447ef89c6137c97d46519e7a042c79081cd075e09d47938057021a00ac3268f29045a0e0432882a7057e38dc1408abb1e49194603480af01ee1fbc942927125c205b427184df0ad23ccc9078f348c9b0af455882b6871b0dfc15e40af85fa00ac93980ae844f11f471b40b38c9a1942057c02d0032007c0128f27061a0c041838f2f1e563ca471b80af26c20e541c6873b05023c92057cf2706023cac0e0802505fa02bc1868f2f003e035c1838f290056488419f83ce815f3c9c1878f3d09d63cd42778f33081e13c479c83071e520c04795830d1e5e02cc05782fd01ee00ac15b82bd05aa0dfc1ca8f251e42089c52687c10ee200dc71b4417a6aa38045548f31082e018c23e84911e663cec324846ca1a7136418887a0a027015c794806b0f0e1e747968e299e5e074478f81c711df051c79147dd87a61f7245dc6bb1e55208e0718062904320840ea81c91e5e3c8c96c90129043138c185806b104622ec3168820917701ac18584e300b24d543d388470f3a1e1c23e90d2904701649aa87a7108e1e743c3847d0c46434a154c30b05511ae631186b9104323e479346b98c4618b479e84f108a70c6435a423b861a016c78f81d106e23d7c1e883c11042208c93e931b0f4507967958f3b0d723cf20e0ce370382079479980d3090e4bfa0e0c1c109a63cd40f292771e65070671b935504763c9c0e080690002002c79081df03c23c7c79788bb08a5070611d8f2711de481c791935503ca3ccc11d8f2701a64d9c79e864123a63cc40e0830d060e3cbc79481e911723ce455492110b8638a29b8c85b0a21070606981e51e664d9c79e864123a63cc49aa823b1e4e015c0e087a1251e2aa29b3d35503ca3ccc11d8f2700ae0704069830f0f424a3c55492fea40f4d5411d8f27038207640eb81db240e3c7a9aac0e71c6d23be1448f3a8e97018c003846483cb08ec79388ef1e3e0794797830d0382077c790806903b23c8c07580571c6e11f426a87a110864d549b3846505020a242058f251e5a3cec3a58f30a6cf23bc78f823b1e4e07940f386230c523cec780868e817311cc05c535591de3c7c0ec8f2303ce3ce42e18f370bae11e429b8d4a91df135411d8f270382) (q (ReplayFast.packedGroup 6 0x2e1be872302ad000e0018e3700163c9c180830d060e0a047958f2f1e523c9479683e325e5002e00180b700163cbc18181c11e55002e00180b70019000e00184d51e6602bc06184d91e7a134c0058f351e4e106c98d933b1e75002e26a8f3309ae136479c8f3d0ca604f2001c00b00063c9c006c00d1e3e02bc06c80c11c6e49cc13d925f1e4a0a2c1478f2b1e7603cc3248f231e6604c446940038016003478f80af01b2030c71b8053050a3cac79680f307c63c8c0e2823b0f3a1e843c38843155207947988007000624cc13788cb02f908ee035806924d5079605780d9018638dc55480631e6211f40bed3571e65002e0068f1f015e03640618e3700a63cbc0e8817d1e560794793837105120a0479d800b1e4907960be8f2b1e5e070671b92a71e4a00dc05788f9001a3c7c0e880d900a60a3c94d831b1e7608f4794864725be4a3c20b417d9c6e0a2c142817d1e4a08cc793417d815e030471b82852291003e2e784e28017002c3ce87a112661e1c9498003001e2aa403182711e6211f431191d31e65002e057800d1e3e036471b806b00163ca409b85a923fe3cc43c68aa8801b00340e0813e815f05f41c1817d260605f40578e3682fb3cac29f8f3b02fa0794793864911f10796795817d00be07040f2823b09b2134c79e8f35063201d406b423b83ca3cb4795817d00be070411d8f3d06324c8c06b87b507c6478211dcf2b078208ec794830726aa38dc029826b00d61e84949888d03ca05f402f800d038209d479a807501ae0c5c1538f2e84eb3cac1e0823b1e520c1c9aa8e3700a609ac03587a7104e09d2135cf2d1e56455c71441e584763ca411683071c6e3cb49aa8f2b02fa014c06a84d109da139c2778f391e6a3cf40f2922f03a63c7a0f2c06b0f4a4ba40f2423b9c6e0a0415641998d42268a0bec17d1e660f040e081991e6a09ac7948073263a4c64793823b00b63c7c71b82e70ef60c3416a42e7838a07441a0426b9e660f0471b81991e6a0b9c18a8f27060e09ac3bd92391e3d0c560be81c100ba0c544a642e783323cd479982e725763c9a173c3c11c6e4c144209285045a0c1c3bd93231e5a3cf471482a9062e4bc20cccf3309aa38dc9aa817d00a600340e0807526323c9c0cc823b1e520d249918f2d062e3cf47978e2925be4a4c47582a786e24aa211dc1c11ebe4c720ccc17d038201d498c8f271e6613549aa83c11c6e014c0cc8f3d0632035c010805b1e3e09ac79482bd078a08ec797426b89aa38dc9aa80531e5a0f8c7978e2906e24b7c949888c8333135471b847d26aa0f04029830f05023c9479683f507c63c8c79781c704d63ca480992df10861d2a0becf3301aa05f41a4931309a20f0471b82a71e4e4a6479180e303323cf427884eb05ce3ce479a884300da2a5c16ad2d91e5d066671b830f05023c9479682d507c63ca471488210ef60662173ce3709d611aa153d3130e821cf4139c31b254e0be20becf3301aa0d1426880d51c6e014c00681c1057e18bc39f834905b60b9c7948f2500d608a41408f271e5a476c1f18f23037e3cbc07181c706121e9447c929b25d209cc153817c8c5f03541a48e0107de3cb21a0c3411e5d0f061e08e050a7e3cec1e093231e7a18bc793862d1e66188c84f8f351c6e3ca431c92591e6118e634984df0072121c9088a9b0bf61a2a1e0c6230a7e3cec1e08e21068a0c5c4df868e878314fc19e86231e761a3c1e08f330d724b6478043c18c4618bc79381c1213e18e427683c109de3cf21e0cf391e6a134c036935507a238dc029830f25b23cbc0ea87a5104a09bc1e0463980be3eec06b462f8c4623e229fce3705120a3c9988f26884308fc13b434187d23c8a156cf2b1e4a09ae189842083cb0d1415f82a883334cd479a417d82fe3c820b6c4d508e64a5209ec8f909da3cac238802f12e64a4209ac41308a904560e49352815f497491a400d805a079479981151e42003426884e109b618bc79c400d84d63cf40be8f27001a3ce400f8025015e3c8c5d59220815f04f41358f3d02da4d5409a81991e3e02bc07b81c5236109ae9aa813503ca3ccc0cc8f1f04d64d1c791426b827a1aec795813503323c7c0be8f2726aa02bc0f28f330c5a0ab209ec13502fa3c9c0f28f3303323c7c057935504d63cf4316813d1e5e0c5c45d426b826a05f479381991e3e02bc07b8325063e3cbc79481d106e24c8209ad35503ca3ccc0cc8f1f0a7a3cdc0be8f27001a3ce408a8f2101ee09ac0e281d1026a3c8c79785cf0eaa38dc2718f3d1e6a18b420788cb108a47fc99b8f2c84d71944797826b062e0d02135c53f03323c7c0be8f270c723cb43288f2f022a3c8402a80af03824b84942826b241e3cac1f19135079e3ca41bf92d1057e0d0a328c1991e3e05f479383710c73066478f80af01ee24cc29fc00d1e720454790802d00da3cd4274853e8c5f3cd429fc57f0955138e2749186871b44d43b289a6801b0034793817d80564c34939400d83323c7c0068371071a3cba006c1e51e6605f479e862d03323c7c0e98543015e03dc9aa800d25190e361c68f23241e3cac0f28f33022a3c840cc8f1f015e03dc79683e3226a3ca403584e301c638da271c1d30a8646c21c6d20f1e560794799817d1e7a18b427181e51e66066478f80f706260c5c7948f2f06e20e346cc44e3a6aa0794799817d1e7a) (ReplayFast.packedGroup 6 0x3f0a067c7610e0e4a0c06787570b3615941494fc384ca22f27e0c05d11793a2e3778e8a9f771ba41cb8f068f4f0e841e2936d0f4d3eae3828d529f1f2e9c32a450b8dca1b84373865b0a163eaa7c3cd6926d62e1a710c31d1c4137b61d786548efb1df46f68f0c9eff14242828cb08227044c8194f67908246ac35f461b8be608cc30d424b84962ea42a88b9e9eb712c446244cf931a425c15d42d785ae165c39f84ce9e9345dc8c1499b9e92266a785c693227519fe33f8f0b1bd13d267ad819103163d227b2c7fd168d197633c865c9ebf112c223869d22553d5e033806d1ead04562e181149eb30e8c1cc4f419e8216ea7a7c6e90a43148428f80309e831d8c3ac4f3d8076063c9594f3b8bce1a9c4dc4f398ec617523dcc7b91d6e187a79bc4c11df53cd602382649e67087407a4f3189d6129a4acc07312b10aae03492d6822b134c075811505550a360f0839305193cbe62e8c9708b6320a796d04b0e1d3cae1e28f2987420e62793d193225e1a4c8c74f2580aa015c80a4f2384b225b270fd17f1c3e43f22d7c58d0b5e161a553c75917561d6a0c3c1b5154e061a790c06b05fe1e8278fc765078a04c2739d2ab0531195e37086e50cad1cee1d58b2d0e761c1457a473b87560e9c58483a315fa1cec1d58b25165a2c642a785151ce6407c1d58b19074e2c245928ae707462bf41a8842508662cf42f782750672091c9ae4e7387562c9458c8b2d0a2a2b9c1d18afd06a21bcc39f8b3f124e2cf478f84251ce617848e14f1f8a9e1d1239dc3b115e9197e328865e8b8319e439d42c182c22f242a385c105821ffa76ed3991f4929ee1d88fed14f53b4e0f181828327205440c88610f9a21f47d281930b824bba736c9eb248638da376c6ed1cd93b367e18f6703163d6275fc5ef04e9390e0708e429d4f07ac96e4939876224e2408c06f05e104b63a087351021007e00a801f02592f260b0811f17913a560b0935f253d394e386837c82b3013c987412d825a0562723d2171d6d390e25884d311e939067a78fa492e325c40c94e3787623b52168c67505a138a61a88d8384aa360a712c11f1d81385e3a0873f0846187a5e4cbc903250c3670b87c886130c3418490e286d74e641b54e218dc2380636d86e725ed194e086933e8b13194c2c44dff8a1214046bf4659838619626f6c47b1c8d36861d4928a9b3301ac80e483d81ba20f2011c5fb0045319e14293509877136c7bf4a8b895e4c9a36bc6d7151506662c981988173135405c4c3785ba492a619c58d232d30b606d8edc984b062c6d049f78b2627da33dc7630cf5077e0338ed2830f077c0c34b6187962d8260dc6f11c812d361d28b4c971f0e9c5c74c138de63e3a603c6f110052ff63848e4297d71bcc7f74bd3874238925cbc5b920f527de3b589f696b349dc2654ab781de3bea09dc0ef02750b562bf82d49553012c926465981ba47a2238c2c31ec90fae32c847087bf0f7c1f5874295370c7c83a4a97952e11e49164a979e82120c2478efe95171b74372841a86430c8413d4a518bc61b243318ebf0681293600989e58d4229424ebc33923bd24ce1bd8bb291571b9c36f92cb0afa2792266c4cd185a14245fe48a98eca0e844eb46558eca1952437c70318cd203e95288fa8c6b1c247408e03265e44aa266cbfd17a6306c54b8a4d126630ec3b387050aca0e7c3928beb099a0ce435289bf075e0f54415882d101e226443786850c6a30da437cc071865133626685b1184a146454b8a4d126630ec3b3859b17d6252c19c886f186e1a149c78c3290df0ce41378a8b115622a43f3886f052e123c9274a8b8e0a2a2a54bc9330e0e30ea545c45b20ed29363418bfc940f1c1c1cf49d9842616542b28e9e92e712fc8b7494d8b26451a4a2c1610b4524ce60d89158dfa42fa388d2bf0e2123be28b8fa50ade23ae08b8fc691a71a8451b48bb8dee42ca266cc130de2133461d88cf11b240045e944cd98261bc43838f01075e491c1cf8bea84fb277413e83988327047c0c944a38b1e1a7425184410999223637786f11a8117de2fb82bc908319bc5cb4827a09a281a3fbc255209a1fda25bc495096e1a52412c6f1153d20860c583bc8cab19543ad47ef8de21efc68083bc8dff1bfc3dbc6ed255d1e9e1e2865525951e961d7875e8f070d3c74a87e105291cee12a86048e431d941d0908c8c0b1bcc468872d113620248b086048da7155447d46c98a9a08f235cc4d511a51abe0e281f88c87190c725467b8e1616cc35887568cab1d9420083ff17561d62329c17f030a078c2c14651828611a2323c321269118e6015802f1fce2b3c22540a381de028a317c0491f0d181e385875a8c074c5c3ad45a9837601140dc453f85424dd2273cc670f062e42271c105030111ae022809e8837050c23641998daa0662183c255060e0db220bc03f01ba063494b816887831bcc8e8428f851e447486f82811e390a3e7538ecd051e42ea1c1c7050cf6154455b4341886a180a18ac6c9153d0c1e48a8606860301d402e83231f810b9e03a84e926210b560f18a30855b0d4412c90b5054220bc0c7836a854f047c7a7853084eb1a7c30f42718672394a135c551047b145421a8528847745340da41e58de244f20e0c6a1128905f626b81d50f3904f6192932a82630ea420140b781d61c82057c0491559003607882d92601)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc743ac42938756026c32781bd0926487a0c9c59b238d026604c888d05261bd43b087070c0a064c69e8cb31a822fc41bd839f1a76122c69f85190b3a19844a28b0b206e2dfc95e8d44832718141498099111a064c4c183e71aae2fd47918b8287cf1c1c1cf90a90a960f9c477837b11f523be28b837b0916198438390a90a960e7c3b083a90b2e08444c28351131a26a44dd88e711da236491b88651aa2167447749bb9a96358c382856093532e041bc8b8a931b2d5c95e8c62930b2f141ab898487cf145c6a68d5f0b3a251454f81e5077a2c4c08b815f03d60f9a4c2cb4511b2133247dc707073e122c330851711f6263457548fb86ae1d8447d8adb11b22c5a4c1ccbb16ca2f5c65f837b0916198495e41938c0a0a4c3b086f501320e9c3509037129a260c0c989850ec21bd481b86a1074e25344468517131a2b8c58688cf15d62fac2f28b16832700543838d5714662fe438a8b131abe0d440b08193070e0dec6f6498d91f6251462e859d18b1260e37a8761206e2bdc5eb91ef069e30f2302c605123b35042e08bf08c0b0a4c04c8605130619e437a8761111a355c48e903719d22e1c62f83b12591260e33c8cba8c0b0a4c04c888d11b6260c4c689a916d62f7412c860493531cb44048c6f1caa2d124c6cce9170e2fe474683510d4a26fc1d78f8693071bd43b09037130626165fa8e25161d23ee0b088e7128a4a2447d49838dea1d8481b891d095a22344b481610a2e234447389450efe48dc944859b1f52402c78086a5075e1afc63e838905fe2f744c1811525b925a637a903712ab1704571491d99d21c545fc8b1302c239b462f46658cca4302488c3b11f2923ee6808ed491b732ec2e08bd6870b0d5c1c288151f56229246cc5e501fa4dac8e186a5122108c6024823085270a4c37dcd410d8f351c24cc45f17e10a4e14984991aad0a4e32e888d01320a4c10786fb1ae248748688425096e2ffc363852723e51b1e28b86c7153d1e96350809b05f11bee446820f0dda3a3c2a88bf28ddb234444d86ed14e61eda376c6ed0a4e3a3a107c65d1ad6083c14f4293911a0a4c65d44999aba19d40b3c167093241fa363cbff04b21bec51d8b8c852733041498e8e8ccb3d9444f44cf86a22fba25bc35718c910e63528f3e88571254267420f9d6a35aa04cc0991a6e34cc33c921d04aa2fba04cc88d096e083c69e80991ab619e4868420f896e10ac4468665041e12544738f3f246e1a9421c900a8cff141469f4665896e10ac6a290cf0a2e141e80f854b139a19848fb8255099912de21584b7111a35046b48d57092a145c47392b1239222b40b0859b0c222c4c48e8d66896f32fc65d8cb3196e083e33c8435092a083c90984ce885710ac69c8d2b1a6619d447d86fd1a5910ae44684b71a7a32cc50c8d45142a35046a384950cca350c385842a8873166c8d28d3a885712544738fcf1bea3cfc91b9289085610e415282a30d4a1aa4283867f256215c4368859b0f4a0e1a33fc16302ca49a2332c6650c2112de44684b711b6255421a867f1aba3f3c6ad467f911a12dc46d895511ce234446788ad11362364363867f092a1adc15d46c7886a26341a08d710d8e42b24aacd691aae145c95891c902c2166c589891d923a24ce2828d5e923b0054519870b0ec63b2433d886b064a274a46dccbf197632dc66085170cea0a4c8fa44b79f2224cc25b84351d1635b47e78d6e896f355c6b48d6b1ace145c24a86a711b6179c79d84b70a96381c2cd81611abe24745894933997e32ec65b8cbd092a10d435384ce923317045f748fba0fe15446964419874a34bc20c48e18aca3ce246bc3a51ea106766a3819d1ad520a61d29002901716c479c46fba22a351a369c5b122b91a5e00a83c523c224ca2abd2cb0dbe16346434293996a154465941a182e2180a02dc01512d23854158852080a31a748f1401f81e6381200ac01503420dec00a81a100b6007c51382930b36014478083c5130a37dc50e89df1b1e045c7fe821102a90e0e2f3869686eb102c21e43718a2a20920d0cefd0342155c0288df7143a23ec46b885f1002014400a821f0ed626144dd8fb123f624644aa83a90b2a22ec517826b07063b6450941a1802a016c5138cc70342159c02886d31bee235c28a885f0a56045c0ab82111ef5080608f8e3c83f73a642e18ef2819f080405481fa803f159400f40cd8af224fa05ec2812019017e35389a880bb19ac37d8fc280431a9c266401580a2238452089bb019a02f402e805f002a0d24143401580a226ec02f8985069e0054010824704ca3fe441487ff146a202c381826f06ea0ebc38387611e02252c5c9405f930a01444fe80150042198450e805f048e09947fc8829100a28d43f283392341017e067872300a227f406680bd00be017402d834906720dc412a8a2f1052298451a437180ba016c804903d06e242ba7e1c6a70e213f062aa880e9e2f0eac04d86a105f53a6e1d5869f10e1394e054806294c309bc80690e90a7a43b250bc76323d5238672980ce8bfb17f480f43f9839207e200fc05b003e056a067c8e107f2045c0678efd00b626146fb815b0a963a6a470c1eb019e3bf402889fd1376155c4c291ad11c220cc78b83db048e0c9c7e0401f8426007a2abca170aba155c5304a17943a154450b40cf8916033c34280cd017a0d2402e80150042) (ReplayFast.packedGroup 6 0x1ba248ec0c123b908563ae81db079d081610a820523ce00540bb91c48c97192c20049198eca0fa446d47f78bc61fda488c911096212bc7c44911a2ce12cc7c640c5818a1cba10bc5b5042d1e967fc89eb048e045c3afcf6b20223c5a37dc3ab0f491b8e1a3831706321d7a32fd33305e50c568de8650841f1b8c373865e8133026418a83c5041e47842eec37b11b1083e10786fa86c317740c0836125c5155e2d8855685af165416b4015802a2562484c0151f1d23ee00a8f4e8a43005429047a7802a1e9a477c0151551236e00a8aa691b300545d94655802a1952173c01505cd18e600a8638866b005419a40af802a02ba09ec0150279229600a9138912300548ce488d802a2952407c0151fa9202e00a90248fdf0054546472f802a2e9a38ac01517551bb600a8b4c8d9300545564217802a085a33fc01526e517f600a8ace8b8f00544ab45af802a4c7a2c2c0152419141e00a8a64893300547d04435802a3e620dbc015036d035e00a80d680630054018442d802a46ba1dfd24525450e1e45788a2862b24744468387077e339c18a8387077e33a410787610dea02645268cdf086a38345ee43bf870e33a41078bdd0aca27346228661134a33b21c3c387077e223421689550932133e0f989d6893317045fb442d870e0efc2c243c983e641221dfc20f111a212445f8565139a198492383af137e1a946274387841e1bd404c8761070e29341df888d123219e42828498877f1bd404c8761149a141a1c3c9d9041d0d06467922b1ff227ac12381171e2e3dac193842c85a31674407423d9a7214146b2420f911a083c11e82d10b822ffa168c6fd0aa23db4168907e85af00543b183be855b234c011423d9aa619d43768bf28343047c6c74099923a02640d0823d05ae0d041e4858f0c0a236c3b0888d099e122c33085af070e233c473872d2456218494487fd0b8e17f45868d51055a2fca2fec51521ae261408f92bd162d171e56d8b451c9a2e021c3c58f0c0a0e1a2d7c1a1013208f416b8341079216164468d5f119e218490144cf83420dec16b43c9802a068404c823d05ae0ea4383876111b6223442488e7117e4a241bd848b0cc2242432a83af07920f1c1088407064e1afc352900b0b6e3e640af8c7d1daa2f121c3cb851ac60a8439687fd04a21cba1a0c9f30b5d0c56476886515fe2f7408f90d719c50b5e16b88db111a0c5457f872d1012151c5ee4315870e0c5446d81a1111a16141a084ce8b0b08f446d81a1111a0c541c3872d10120b5c2c285c7161a151c5f945c7911a1d84476886521ae171c08f89688b8f2b8c4888bc48b0b2fdc2a38b10870f0c546af82d711b62fe438a8d8f1a990b5e0d08761047a0c5446d888d05ae0e1c37a903716d63c8c5ee4387911a236c1c384cfa48e0ec462c4387862a068444688db047a1d8437a903705ae0d061a0859b0cf2212444588bf248e0ebc4df86a51d1a1afc5c283d30a9a171a1a0cf01075e491a16bc7610dea40dc6748d5f170e0cdc39688ed0ffa21946a687610dea40dc5c3854d1f06435c3f78425022e07ac16b8d6900ee0a8416743158342026411e858f0aca202a11ec91d062a08f40d083410e0e236c44690a906f6152c2458661070e34b42678c550a2a1c148e185e51a6d0e1e1c3851523ea14146b14507926634ca1a0c23d140e0682135c41f0b0d08f604c826b0b6212dc0d08315013209ac2d8888d047a152c4e686611232233c4488435068243443668506847b233c4308919047a0e1e2828d4a84d7068404c826b070e12de33f8d2a870f0c544468099034209ac424882b1e020ebc1c3854b139a198424c85050b8a0f5c66f44999a6243446b1438781320684135838719be141467343878132236c0d08315111a09ac24c8d2d11ce4a2446788611e020ebc21a901f0a62144c368838702be16142c892dd0a0a062c5884499919e218411e8918870b4df4253431583420264699893304d7159436341a191b6026444688ef04d6163c24c8d4703421d9418a859b0b62359456c8d53077a14540f58a9f1ae20e145c682a118021adc25b88d8870b045c1bc8f6b222d0c562798c6506ae1d946a3858f062a0de45c68ad91aa6145438285fd11b235c21bcc6a124090c562c786d90daa160c76386c91ae106866a38cef0342359442488cf0e5a222c43087fd062a166c56c8d53077a2e7486b8f8303d62c6408b842505ae3dac03b8d71171a0a84481431598ca239c944858f06ae38dc0af85851aa6144c1bc8d708343351c2c781a11632229440583850a960c521c2c11f17fd06866a38cef18ca0ec40d08b8d1ae20e1428a8d52870b1794150838483431d8c2d89037239e1b540d048a599de233c473928918ca0d5c71b815f1ca2144c6b885e511491266477849915b24e22364c6a50d91126604c849909e7087c4fa449991de126404c88db04d61d8c2d888ef0cea163c47d854b0aa217640f584f31272316247dd38911dd1b262498f3e8d8f1634405426b91de1b1c477826b111a233c43088fb1a7235943648d5291f7223456c8e8e84d723bc446826b013216344468d39119e2184405854b047a354a135c6750dfe233c4308c5504d63162477c20f1a8118163508e588b5f00542c787070b623c044fb83c91faa4df42d78929083d0b061608e4087cf09542f1834f20de39e218ec2bd1fc2)) (q (ReplayFast.packedGroup 6 0xbde17b89de9e7b163c3024f358dea3cd24dcc59d13713cd63b090369e47022484f846d083a160a6b7cd6f1b9a36cc7588d929e3b179c81f4047808e25ba78cd3771e8d3c4e37886f317e11fc62cb87f0884309dc5ca842098231bc43798c109e1f32bc5a38d288f7f0c9c3df4f0b974a047c5704f0384aa2e9a4aad01f0d9a2552292c6ef0866149277ec161184d3bde0b08c7c9dbf1cc439f84069db7124c22e4ed98cc630e276ac54f1da93b5e222836e929314542a789489cbf0ea41088e5e9dab14543808c1a9867116c86e407380e201cc037901905f12de62c98b791866035a408c073102139fe06e9020914b3c3c92a45499cfe3f7a1afc76507520f141af8549259622943ac4ed189da13bc3ae4ce99da233a47ff4ed18396073c81549a78b6e1ac44d34e5f82564212475c02f1cbd19d694f88eb18f9117e33a845e86ef0d3c4f58377022e4312490c76312410816278820497971bbc89b4a1d817628721f3c6f307cd105e0e18416946b0ea42fa8a3516a1117e22f8bca9d9f0ccc1694ec7a37a28f25c9c3a91ea11b261d58b9282af035c10e81568a431b242904ec38ec6258a4d4c12b13513ad628a88f68daf1b5c92c861e95a3213c3dc497d8d1e4112387c11f12fa2b443874bcb97961eda759c11f26ca3242747c21f080539e6280938317ed39b62da80d69cab1d0417d4e4d9af202045d245818b02070211fcb95047d37be16a8dee9c930fdc7e58ec29c1b0ce47064e419b22375c24a8de8926724cc860434b808e0d2a64cc6a7193138f69b4831c9c431d941e3886892b70d5c4ad4e17892a1842706c33316f5381e33c8cd88c2318441c3884091ab400446a88409c0b3b7c6d84e039c0632243808ca49c071c0c3828dcc9bef378459e81f31a4937b613c82869b3716342d8876313ea054c2ea4d6b827e055a6b4cb3b164a15345964d6786ae249a6afc6a7207d328e6cf8da7194636ba6abd2372349352e890852e9a83401c467429d853a1d7269fc01b013932fe46f86b4886332fc04c419d8862067269dc73f1c2e187c038888c9a6737246d890d71bc12d8624a86c2963b14242808b1c93bb09dc4ee8b609a630ec45b44269a38209a43ac4d2f879e24e2696c1db0eb534ae0c181e103c61d6a0b8c5b902e1340645088e695cb2124396882b10363e2a44dc0d504ed04b6096846e8a4b2344572901f1136149247dc01d005e01d447d84a886ab0d541794431886236c421784331b2110c621884331af108f68cf823c99d3074c83942bb8576454434a4b21964225e265fc687131d321e4cd8e38891b32fc2468c86998f48449758ff0997f321c241848f1e0932ee016844a990f321c24284871e3129ce2778ec69337266c1408a72996732cc75e4627919a0262312c6250c4e18a48ba4625a1ea189487f4cb388fa43d2643d19109223c0a62fd29b24ea100a627cf7d1f7e3acc14290ca98073acc23e90da9803111446642678c2e099a162d0b11ee20b148714b2198020a145904c01a23e3c2c8a146458c8a19425fcc14323f21942001c0350066000a3bec0e303fd0dbe1b7877c8d273c4c76d86931e392eae8cd91950d2644c24c7c98f17f123365d588cc97f33bd423e917297a70224983900a97671a1449d4baba1c23b3a122c6ef04892e9e219921b1c912e4e2c888ba970f05d4018429fa1061a0485f86fd18ea3b5c2ae829e96ff1bdc34f83ab23992d861918758969b1b342974b438dee1a7c8e642939f4a032c08b829296470ec49504b219dde3bdc3498ed0962716c47644b0d8d3a41043104b0b84aa3fe2571c33316e1007e78b801f0df52b6e51d86c903812b3e12a8251168505e6012817891ef1bcc60140c5878a031202dc8f700b50ab62cb82ac944f038479e447181b611c231cc0270c7107f607581fc8d73038c35c45fd8be217f2414c591105117c62f88a26955f01a47ab4aad87223882273c70309cd252e3b3894a903b03fc40e49f781a22d8231ac6850c6918e600d863881d303a497640b7839202da4b0c6f320dd07f60e481fc8497092c4b04891a3962242405d36d10150e0e38083828ab727dc2ad8b20841f1b7c1074aa98eca2a9e1e28938953f08642ca8b51020a3d0a089c73d0dd2213c0894293884a0a4a39ac7310e6a0bca1a5c2e506952a3e3b592b6951b1d941e2860685670acc2ad855518e9057610f815c8cff0d3c2ab46578dce1b8452f865682f30e8c0168019101619fc157817901ad142e36d850a94e73eb47a58f55207129961ab939094c33fac6cd49df93be0bca2abc11f21010bde07782f686c30e843b5870b078a2f4c2ab92cb0eb2078c1b0436f86de11ec2428efe94ab1bdc34e894c9483223c2234a35829e05442004a3381a24b92517c3ab11750bd654782f50ead289e22091ba943b1fbc11083a7080528562f78e030826496a509c5950ed6488a290c5210b05260e398898293fb1a7c4d149f79e8a2c8a4efcf9d05ed275e08f882493a7121480f49bb8b1a1d0a4d4c049037d2636209923a930b0bcc79a82f68c5f131431784ca93071cf42ef4969843a04f2452c4f111491ace35986b101ad0dae28a811f06d614aa4acc5930bbd255e1d581bb8136165c0dd41318ed6086409842938b2e0a4a4aac6ef271923fe82388fe85a3155416849399fca1d62499c895115a2aba19ac70b066a) (q (ReplayFast.packedGroup 6 0x1e96829874ba29a403a30dc61b26591d2637788e68e2f1d84383900b26921d62072c7d101ca171427c466589aa039c288885710864a3c3a545fd8dea1d8452645f38dee1fc22c0c33304a223fa273c33304a219e433241bd837a0a6c774438ba53e1ffc944835107561bec78b829b064e0e2c5cd815f03d606ea251c72322a511067f385f2886f09841a190cc88331c24392428f851e139c14344119f7a0a0472b43358a9e444a189c5931db50976353860084b7161400a8f408407179c6af417587461cec5ff8d471c4a330200fc6f7206e007c7b583ab037604140ba86fb04ba096c56d417582ea007c7b583ab03760414038809b0dee080c6b484410946193c51e83971d7247b2101c01f1ed60eac0dd810500e2104478b82030e92223413a844100620ac419a42039e2e0c4c1d5801f037605d437b81770b024bda0bac01f1ed60eac0dd810500e21bdc36f86e10dba2a4410185fd0e2e05d219ad2d324a9080e00f8f6b075606ec08280711ad217c438b86dd15221b8436f86f702eb0cd4347401f8822026c2cb83ab0d3e080c3a48a3b152a393c2208437037a007c12d8d6902e605d420c8ef101aa4b0c06444378d3e28ec22085971c9e04a421b4601853e34a465383b119b910de2088d69003d106645284a3170d10462cb86f706f1010602088f7187107be1d7880a808301046638d4f119d01065128cdb0082004c66384191a4e30e4424872d105620243d28ca4808330e457286011bb20ebc6e685190ec61bcc2ca8a2519b60e946528e0300820e6c0af8411144a336c6f581ef2562364a208ca2f1bd642746f3404195ca10646938ca507720ebc70186011bb2373428c8763144a062456586c50dc21d6c2cd834f0de6022c39688e723e6471c2088809246e0d9c2b7822b008210da300c3af144a336c67c86e70c012b9620c8d27147f0ce41e04a25947e2cfc1d584191a4e329461c86f3144a1cf44b6824715c9289620c8d27187228fc59f8ca507620eac37988e725ba1cb494481eb14492cfe59f8ce3187128fe5e08f87187128964048674883330e420c88f7967e32941a78a248833084451f8419067a23dc78f8cda883310646a688f719b628fc3b289390daa346c4f28dd91b9a14642d088791a9f21846b744199a9a23dc66d8a3f092610646f58dd9092a07046c94d4d91ee0f1466d48f7987223dc59f8ce3994a0d5c51248f7947e23dc34f83a70dee47346f1872b0a0a364a47bcde71bd636cc61c8ce31c06179447b88951d09338e28a8dcc998f1bcc61c4b4d90ca2d3265ad1fb049e20143e18ece947f2f0461c86f3147e3292608c6f3119d28968f78db2943f289440a41efa462008c6f3414d81c6499a0a3c617088902f63b385d50b26175c4e683f70b2a3c0494183e5075e237c2c69283028e273450f8e7503d608740a68643196a2a5c789805d03de304405e4cb5939a190c9418a1f088a185c65a8c4f9806392423c8c4e996b02f402e4c119f1a4b7466f8bdd19c2304457f4b0f9a7a2fd408f8b0e98b339bc57a40bd817a313a608c11f198d2fce2bf8e2e97031bbc6084b479db230d24dcc5191371267e7858b528ddb1d2437648d591aa3e7c5df48d584aa4612375c6eb1c151cae1d486f70eca1fc203ec76700f91c9e384872a8ddb1a744468e0f0dd91c86762929e8cd71c2439345cb8bde1a14384925b24ba035419184691d0115d61bd87a689cf3db422942f7a3f60cc44cf405d97e6316402e8fb3170101765a38d4f00ba354c33586fe80bb2d1c6a78d510bce1c8402e83af196a1a9c33784e680bb3eac6718fa11a9a017478087070eca0e9c45d869f0dee100c73a85cb20ae1b2479e85751c7a0bda390cfab19c60f147d98b8100ba1c8446a837b1aa523566a88b4711aa353a02ecd511f56338c3b28b471a9e0c9c19e893900ba1c1c6a94fb3968e353c7d8c66f066609bc4cf91fa8fb70cc43ed4fad8cde3c627d5cd51168e353c35386f30cde17e27d0c5fb01312d1e5a38d4d0b822fca7cec6f310913e5619987da968f2d1c5c08c5922da2fca5a3cf950d0a2d1a7cac69f18b217bc7ca90450c322d3c1238bf31f32354c384932d14293e663408fb29f2b02647738b47853e354a3edc24f168e1f6c4ce4f8f9dce0262757c47d00052dde19c8b769807300c24784791d5d2dde1998b769d533aa4863847f219535a612e825b0061000e00180628ab7156c6b44f8d81de3e725f3c05900da136c3d04acf959e2f9c1278b769de71a148224eef8c863dea744ceef1de615ac7444f8b9bb209bc6494f898a2a153c6ba4f87849e25b27aad27724b213127a5c76b1ce13b6e76d8694862b0c542344e718dee3d52737c11f18fd2b5e3798ad6972b210485089ea89c312cc8ec816c87ef1904983428589a612bc478427f872647b2008c7b1107e150c2708011045d08e65ca8238817b02f414283f704fe392429e8e7087ef3abc29e8e6e850b0fdc1458285200939d60ed81dd1e0102f67a5853d201202f473a4f7da4f60c5c9634ae386722b8a7bdc9bf0c8e402a7b6c0d526113d9618d88f905e132ee00c8cba9eaf28f4252441b891a2a5c38d841a9eab1a748da4f4f862e26fa7a5ce49218d3d161908e4b137d3cfe04493070ead32fe2789328935f1bcc4d747278d0a1c9a58eccbf20152c4658e8b108be71a7c2f9825b0c3d) (ReplayFast.packedGroup 6 0x3c84871824101d201b403490f720a6044405740e980aa05ac84587f921ea03d407890e700a60b1c80781c509aa03640248417251e3c8487180e9155a43c220bc055117a07dc11b915e81d305ac84587f921ea03d407890e709aa014c54880e90f0e22f420b81f6858f015405f817d821a04fa0b5c2c721e602ec06180c10b5e439c05f84991ee23af40be84ad02d505f6548817c858f02ec06180c10b5e439c05f84991ee23af402a86e10dce2a4406c8e1d0966119c829879f1f6a063c15f82c71fa242c4083804b11de4d0c20485fb21c9119e05f80c1018612647b884b3017616bc8738ebd1522098c7da43f38ad20fca131c0550dca1b8437380c11c3a0afc161826287e7115c87b42639f76438a0fbcebd152230b47b880f10e65025675e90e700aa319c45e823722f1015602a80951ee1039602981c701d2039205ac78f10b60a14572405583ee02ec0618055018202d484585af21ce3af45488b871f6905f67da82bf058e0b0c85890e3009e098c30b817c85bf134c87b41f7895a0fca05acebd006602d487c80551522171441187890f1a1e3c3c987d710b61964829846721e60b7c25684b103ed0b7e54880d9017e0b7c04285111fa2134c54a44679d7a02d487c80331522208c3c7885b0f121e4c2e28055017e12cc535828505be2b2a231c5031fa10ff62719052816b02547b880b521ea015454880c3018202ec75e80f5211616bc87383fd02fa22f4231841721e5118e26a854b0b362a4406c840b185a00cc3c4878f1072216c21f8ba30a21105e30b809887fb12b404a8f7107e712cc879805502d712c473090f681eb3dc475e803309aa152c54880d903d60bfc07a87950f821f544268857064e30b43c3826721e605ac2888659095a12c4148d05303ef3be487b416b80ce135402c80d91c3616f49048569052212c487b857f20a606340e181f702d61e741d991d08523036405f82df010a30ec5654267985a1e2441c8787107e00cc25980b905be0dc41ba4095816a03c475e90e7026643cc02488bd052243f40a3809504cd0aae1d783d301d20ff44ff413381e2439c75e90f509aa036406180c11cfa188c35d86b521fd02d602a80c31c3a02d487e81331ee203c435e90e6826738740618055016a43f43fc82ab21ce03cc8458ebd08c61adc87f81330e9e4a72099d0f3096601dc87e80551522036405f8e1d07e649e487b84c709a614442de9209091615a42be868120a635f450d8c73082e04cc80742ab80aa3874061817d016b191404440558186387487d80550b86422c07990e7016a43d40be83f708de083c8fe417d8d7a43f205ad0fb0a0a02fc06080c30b86422c24c8f7101e6439c05a82bf058e0b0c85890e315360aaa05ac0bf0182030c2e1908b09323dc475e803300a603cc87384d71522036446287951086319c45e832d11ea169405c846721e6188c30b868a80ab43ec02a90f5016a05f47b844a58282403a0becebd02fa135c54880d905fe215c28884ad096212cc87b90f3082a3cc20bec4d71522036475e817d21ee12c4288846385fe215a0bed0ff0d76439c079805902fa1aec87380f32116072475e84d71522036406186ad09c243cc17f8857110614442d584ad0ad229b217fca91251e30b20bed08b00ce2a4405b8787101502d602a90f521f603c487380b502fa0aae35d90fe82fb43ec87b80ef2116072407890e71d7a030c060817d21c60bfc3bd86230d6905f607880c1117a0b7483a40b581de422c0e480f121ce016426b8a9101b2030c70e80b50a221af435d84ad21fa43fc23190e31e420aac421817c88c7278c79888b90c7e23ea155c0c308164ab4879417d952203c487386bb21fe135c06c8511095a03bc84581c91d7a030c05f84631196150c311900f1172438c6cc88850b5615a47e484a4816b03bc8458ebd1522036400080f121ce030c70e8303060a43c487f80b5094e278c3a888fa816b03c487382ff21c60c143f890fe80ab43ec02a82ab21ee02d47b880f102fa439a3f8c095153622f205ad0fb00aa3af415590f7016a135c54880d90fe21e1c3c7888110b6144425691d50ad216aa3f8ca9118590aae26b8a910556215c42a928f1076212c3f890e701e224ce4058f708fe30c1417f83271d7a1ccc87f8a910cc204d48798039095e1034545843f051624ca155ca9101b2144425884af1ee243cc07890e7060a2f0202ad0fb00aa3dc407880ef1d7a439c15586bb0d7a05f487f90fd21ee04d414290f285573af48458a9101b20006029885710a64a3c05b800100c505f635d86bd21fe4d0487e4055a1f6135c54880d90186019c0be900f00aa074c3ce88530a2212cc51e417d80ce43ec26b80d90186030405d8b3f211640bc75e90e700a630e4155817d20a61fc48784bc18d7a43fc09a90fc8fe3042c75e803321ce2a4406c8c67185a1e243c987f10d762f0261cca9101b2214c28886bb18ce2f0625990ff026a43ca59fc06721f6135c59f80b71737014c75e4b87857e0b1c16190b120ea438a59fca9101b2214c28884b115cb49dc87b4adba6ae43d2565cfd1152b140c87b4a919966030c5128a3da6ae43ca512c4871d7923fe35d90e691ef030c25684b1255a43da452c6170eed140e0c4818d20a6041428140df9f6a037c15f82c321622a6c871480b985a3af23f8c087010a0b0c0c4933921c5)))) (q (q (ReplayFast.packedGroup 6 0x127495c82dd12f2439c0db80e521e1051e0758033185a1e243c687930fae021495a8659095a0a42000c1c901d6215c42c8001251e1f5c6168f690efa3dc419590b12572439a084d0fd08a23af4421928f185a018c7b880070e660a0c465862506324b12038c04b095a12cc2358f70806f01c401b814f211500de0388147028a403c0e2810923ca012c75e803721e600e4029854b022e386c512912700ba1e1c3c487b1107207dc022846b1d762b7c25680f720a604dc034870503fa43dc93b90f506ea150441241fd906a10345458457087e10f43b685e50a2e3e941ac890c83ef43cc89387890f263dc413390f508da48ec7c741479d7a00dc879818901fe1e7c7b840ff944a06240d1905300d2070c075804b1d7a014c01c912718821e1c3c683d10fae07e427e879d05fa0cbc1a490e6806f00dc038d0f925062b6201bc037095a053c8458145201e071475e807121ea32cc35c854321f6026487a80e30ace122c30b86850e3e1c648588f690f0e1e24947883f0f2603fc87b908f05aa3dc441e905281ff2f9c77282fd0d5a43fc3aa8fe4806f3af40a7908b01c6051480785670a9601c487a8059009a109408b8e1d0e26102420a90f700da136c65986b90a8615142a084b70a62217491b848b028e1c6485880ab006e3da41a687870f12306c41f88350456232c3b785e701fe15bc24f4071809a387498580711d6e49642f7884f0e12042656c8f84815f042408384131c3a02ba038c04d0826111c9858597126204a4026930b0826111c0188071003e07dc45e90b121f2012c1a280d523a61c9c125824f078507de209804b02b21ccc1a280d506320faa038c04d2616104c223801f031201c482987f9028a053c87d8ce91d7a403c84580e3103a07540ac92590ace1c2450a41d581c6014c034804b216218e4145813521ce43fc1a284d905fa1e8a038c04d2616104c223869d00e2041444687b9009a4c2c20984470d3a165c0d18b58831b14e43f590fa816b02d489341018a7a0172004cebd01ce38740c683ed001243c408090e30e6622f430b8c36831b012402592db098644cc45e416b8d5a43fa074c617117902be8fe846c810f0524807405589b2135c87f871521f5012e0438f711d7a03c487380af21f6012c84580d9012a438c02a82dd117902560e485c309ae36643eb84f880ab021c7b88ebd00a603c487380af21f6012c84581c90b86135c02a86e50dc21b9c06c80c11c3a090415a8fbb0722414c87880690fb9021e05790fb0096422c0e485c309ae2a4406c80e90a2221643eb81f9010e3f44025908b012a02fc0c4818d07f903a625988f721e5021e05790fb0096422c2e184d71522036401d819103ee43cc47b843b0109012e05790fb00aa030c05f80c1093203cc7b890e700963f4407487c1010e0afc161826321c6414c0e78241056a063c07d90aa810f03a43ca80bf0182030c24c8f711d7a00cc04a80d908923d6c04390f321ee12b453640e9817e030406184991ee20bfc75e404b817e030406184991ee23af401980f300aa1b843738a9101763874083804b01d208dc47784090e66099412f85fb0c2e0afc87984b308921e6c21f40e981e622f2025c0f3009502562b4809501d2414c0b58f71031a063c8458fd101e60754025c04b1179075602a8569012a03a4829816b1ee2063c7e88107269d05ae02a856901d2414c04a818901de422c0c58fd1020e3aea074c095031202bc87d84d700aa02fc088828d02fe43c41cb81d521c603a47b880f101de3af4873908b1b32170c1e987d70ef903a602a809503120a348788111017e05fc1cb90e3015e43ec0ea84d701b23af402982ff25bd025605790fb09ae03640748f7102d6422c0798ebd21ce02542df90f903fa052480782c71ec60aac82942c78066014c03392710f2e1e8c1948082855703cc8738ebd1522098c47241fd815e43ec0e781d30f49025606c8a91015e43ec26b80e91ee205ac84580f303ee025487940f5911203d20fbc4b3087629aa0b5c0af21f607242e180d903f202bc87d81c90b86135c3e88133910216aa074c0af21f6135c02a8a9101e203bc75e90e72116014c074865321e20f4c0fe82ab0fa103d63ec81f881d302bc87d80ef2116170c07890e71d7a2a4406c80c3201e1abc3ea87d1251e004489381f721ea1aec87991d30c8243fa057c055152203640b5908b058e02bc8798ebd224e00e43c387890f1a1ef43c987d707e6414c07a8a6b188207e47b885bd01e24824873856907a605a487880ff01d103d607a8f7102d6422c1f9905303163f4402a810702663aea1f9c0af21e63af48938787106a04cc02a80bf0222060452383f281eb02bc879816b1d7a449c3c388350266422c02a80bf031a03d482990f7022206042b48456826704cc8298189015e43cc02a816b21160b1c54880d91d7a449c01c879f0f0e1e346208f710f7a1f5c07881f921ce16f41e9920921e215a4329816901fe403a099c189015e43cc02a816b21160b1c37286e10dce03640608e1d1d7a014c893879f251e3dc407881330122024c8738fbb1456438c87b84d31e4102be0578ebc858f071c0e290f101d3194c80740af82d6422c06182c7201e02bc87c80e915b503d60c8846281d314f435c40af82d6422c163900f038a014c02a80d90ff243d426a80f501e201248738417251e) (ReplayFast.packedGroup 6 0x1a40e1818b029901c601d908b01d6000c87980071fa243ec26b81c90b86021c0fc818b20a63af424391270f0e01c407290f480e3000c03890f2810f000c87987d5251e449c75e403b81fe013404384d5009a003c00190f31d7a449c3c387b1251e039c029804b045e43ec2e782d505ce414c17e806903961e82007c0071fa203e40434003809a001c7e8908f1ee249dc87a803b01c206440c7908b20a63af465980030f0e05248078011001e43ea026c0a9009a43ea054c0071fa2036c7b890f9015212b425d90f31d7a449c3c488391b2a03fa054c0a9003a45ba054ce6121e613a40038fd101da414c07d80db1ee243e4025809f031248543d487bd095215a40b480a90f563af2082c0fb03161eb440f40ed809a43ec0768189021103b687c80db1ee2013487d84e90afe29dc87980071fa203b480780f9242a1ea441f8aa324a643d2076c04d21f6042c45b404d89263af4073804c81b7001c7e880db01da422a06dc0071fa2036c829818f0075036e24980db21f615fc93b90f509d200ec0c48d9d23ce403c0038fd10b7a041487d81098afe291c01687de820b13540e980de8207001c7e880ed832200ea06dcebd01b6013687b90f90b7e3af424780071fa200d4031878d10e649dc87a829f0a6e158a01dc0071fa200ec07c900f01f6011201dc103000e3f4401d804d21f203b420a81051d7a07dc47284ad21d60afc03b804b117a4c04162410588f203fe93b90f481db01340038fd1007643e487b84b11d7a123c0fb404d8206001c7e8803b1d7a013487b84b103ee32cc24887f921fa04d401b900b0acd013675e854b020603840038fd1007601dc93b90f519663abc0fb87870f121ec43de9263024a03fc8458505009a43ec1178086809b001c070807724ee43d4757878f10b6135420a80750b9e013416a80ec81ff001c7e88103084a03fc0a390fb0b7a0b548518c2520a5040e11590f281db15a4076905281ff001c7e881910b86051a076c0071fa2063c07d87870f121ef43c98169000e3f440c7804b039e073487d90f109d2171c283825e81cb00443a540df81f209b201bc0370826496433d8468816b12b4258844700923dc2057c0071fa2079c0ee81e3201e422c829818b0d5d02562ca892080e3449c02a878f21ee216c47884ad1ec1015689392f9050900de87985bd016a3af2003c0ff000e43cc01b900f020601c475e8055012901168a69052806f3af4022803721ea001c8798e1d02b213641fd90fe808b04bc057804502b502be00390f301fe01c475e805522123dc204acebb1ee100e601c8822806f001c87984d502b23af2003c00721ea011487c80ff009611e401b8857251e02bc87b8933097611aa01bc00721ea025402290f908f2135401b85bd1d7a039c28884ad0e25025602290f908f2135420a90f7015e215c75e80370b7a039c04a814f0a2102be02290f908f203fc01b85bd10864a3c6df85370a7a43ec8078ebd028230b484580e51ee101362748e2f14ee12b47b880e10a21001e75e80071ee201342098055096247c487b4055808a43e42478c2d0f1e216c3c687d70f121e4c06d80ff006e16f428884d709b2134c87d90ff21ee291c03a80df20a6439c32c80552115001e02290f901fe012c8c0846b097612b487b84d31d7a039c247809510ae2154947884b1ed2018c858800725720b7424e8733026a2c82026c413008a43e407b8103020a403c82981cb009a3dc40c681390f76216c75e809581fe012c235804521f200dc2de80e7091e06ea026c4130206403c0829053039603dc02290f9031a04e48ff878d1d7a123c6164045806e0424022809521e60134209930b0e26164c34e8b58812b042475e815909a62b92022c037009603fc235859323020424022927708b9011604a80ff008a04242098eb724b202bc7af4095806e012c07f846b0b26460475e8e1d25720b740d182ef21ce438c87d85d301da02548454109809600dc07f8ebd0b7a43d465984d501ce0564879819b095a1994288862310ae4a3c0848c2d1ed23dc485891810986164c30b82ed1dc61a320d1c5c90b9a0bba0cdc15921e6039c07f80370b7a012c77d87131ee2105461690f70f1e12c49b8415981fe00dc2de8071224e4be447840ff82b243cc0cd8f71035603fc845415983363dc40d5908b0346414c0e18069031200dc2de80eb03f21f543ec928f10b6056487a805909aa499c75e8cb31ed206ec19690b10696439a0accebd03363dc40d5908b0346414c0e180370b7a062407581f90fb2216c3ea928f0362165402581591ed242c496d8ee303760d2c3ba8732837712b425d82df0a210566209819b1ee206ac84581a320a6070c01b85bd031203ac0fc87d703620114037849121fa1c4c0ac80af03760754018419b806e16540c485bd00ee08dc8798ebd0336422c0a3820719661cc42098b590e25051e06d8c2d028e1e3487d87d707f1097e871847121cd081e4b187f91965066e0c480370336081c10c9053094a3af406d805300ce097c12084d509a62b9487a425f9d7a036c3c88787256a30b487b824ba4ee32ca120c1cb0f621ef43ce926f24fe0bf41dd837f079e43c211bc18904571e7c75e41fd8426422a0fbcc2d01b61e620a7c4b11ee10396075804b00de460423584ad097643dc03684d30a22215c42a928f1096208c7b480072162)) (q (ReplayFast.packedGroup 6 0x3f4401a80530006422c4de801121e20c442809315001a0afc2cf8f70802303543c540099966004400090f7001243d46df88470f1e0132004d0f5008643e40048003211600dc0378ebd08fe001c7e8803500960764111853721f614cc29d800121ee103c26d805900da386c01d80e7008a43cc03185550a9a1e1c3c4883f0f26498c772813f229a006407b90530eda049c51385e906a63dc43bc88c9156e3cdc4b787ff101a18141bb8c7e80df43d402190f9006e000487b84db0b7a11e475e80458006422c00090f7000e3f4401a80e700aa018c879878f10b6144425684b1156e3dc2021c0032116052400440378006422c004814921ea00dc0c48003211600240ec813f01ee43e4299853b1d7a11fc0038fd1006a000487b840f00b201b470d92830786039c03187870f1220fc3b692631dca17a41a981250ef223242a685510ffe20341bb8c9a806f000c0fe4031872a2962004d00f21ea000487b80071fa23af401a8009196600c46df40099d7a002480790f50a8614f487d90f91966000c84585cf03ba001c7e88035000243dc87a840f09b6039c0318787107e20d47728c3b006e127201dc0032116077400090f709b6449c07387871cfa20d45458457006f1a9c2b4920121fd0026004900e8063211442391ff0f1e394c5384009895a000487b80032116012c25884af1ee243cc0248ab726de04ec0c481af20a60024008c0e71d7900260e580071fa203e487a80032116000487b80090f6649f49368be702d20bf42b590fb03ba126427890ff060a0c2c87382d921c500260038fd101f2000487b90f509b60164001908b00da08bc87d81dd1d7a32cc01a8063001209043c340038096000c0e4810301d6170c7b8801121e600c42568efb031207e43ea8071002243cc018800121ee104c05a40319736000c2e180eb000243dc26e81c900da001c7e88037022a02dc3d092e124ce1f4493e92850312062c0ff90531966040c7b8801121e6012c79b8049013a0004001859b1c36104c018900f007643fc9ab86bb01a6439c8e8841f06b60ba40f740318096040c7b8801121e6012404e82bf00de042c75187c5006222441bf8395044a4b448714037802243cc01b900f008a01c44c690ff060a010c873407199664a3c075804d800e3f444de8ebc808b040c7b8801121e6012403780030b8603ac0e4859b0002001c7e8804b0faa07e40ff818903160cbc04e8f3720a6439c16c82e502163a8c2908ab50b0500de17e80030b8603ac0e4804b006e439c02190ff007649f43ea83f08077001c7e880f9002243cc01d800280870bf40818f71002243cc024804b1c3a0c4418590f121c64d1416c84c309820f7c1a340378d7600dc87f403b845e263487a4037800e3f4407c801121e6000c2e180eb03921af419790fd03fe04d43ea90f524fa08ba008c0030b86000487b80551d79000e00090f709a6000c87d8011007643fc01b90f1038e000c87c90fb000243dc03680071fa2012c75e803501c6208c021878d06121f5c00a85c5015d00ee01d81031ee1010e02980428077000c87d80110075010e9308822807700ec879803721e20c4400190f921f61fe487a8059038e000487b806d009603ac2e28ffb24ce216c0c481bb1df500ee01b90f10622071c00190f9000243dc0368ebd0073014c24480e324c200e201bc00321f243ec00090f7000e3f44025810301d617147b8806f036e43fc75e803500aa123c41190f30f0e1e3c35d80490fd2216c87381bb01424d141a582bf21c642c411482a8802343e4241847921e61fe487a4003a1f6000c65980071fa243ec75e803501c6018c3c387bd0f62000487b800321ea136c02c806d02063dc401b900f01f2071409b879d0022078c0f4905321e20eec40f4037a1f6040c7b8800321ea001c7e88ebd006a038c031878703ce00440e18044802301bc00090f709b6103c41f846500b201b4025879d05fa035c278816a800700dc04487f921e6159c3b0866b1d7a121c04c400180023dc401d81032115000607f803b211601c425680071fa2000c8798e1b009a414c03480fb0386062c02180870002004403a804b05fa035c0f490f106120c0c87382d91a7e0ada043c0071fa200ec845804d20a6062c0e180fb00d200040088071097a12b400190f300ea012c70d8a3b03720e9402182fd01ae07a487883110612470487f404388e61354205805901d6010c3ce87a124d21ea441b8843024610fc0b6824d1a8101360008071097e12f40268e1d010e069c3a185cd05a9021e008804b00ea00040f180d70afe291c7698019013a0f2c0bc400180e2000c879847309aa00ec84580eb095a43ec04381c90b8607e4288818900023af2008c071000643cc23984d50076422c07584ad000e3f4427484a121f6021c0e485c303f214440c4818b10a6414c0088ea3201d01c601d908b000643cc0038fd1009603ac03880d309a213a487d80870392170c0fc81890316027c8298ebd0032449c0c087870ad204ca038c0ff1d7a135400190f30816016412580710b3600ec84580eb000e3f4402184931c36449c73e8787107e1ef405c8701015216f416a905300d203ec0e1818b11d205a440f876d234a14641a885e9246502a600190f3224e1e343eb84d500b201c401d908b01d601d40038fd1009602bc06b82fd0152414c2bf84a88153) (q (ReplayFast.packedGroup 6 0x30ba03fc12317ca0ce403f8bce82472fdc0918c29099a05644c9804a82b3133444a88a107063062091c1231cf23012091c62300be007c1d18be5053e30bc3838761024627dc49c804b075e1ca203fc07f17c905361a1915280bf0564617805f17ca05b4384814d0cc21d320a6c16916960ccc0a6416d985619bc0b484cd16962f3c0b5c841113223047a3405f82d22d2c266816b1856179c337805f118222645c88bce82d7056c2668b4b02d217446148159185e1a141e88343066638ac78c4169899a05646178b4b0d4a1a9c615870b0ec23b9c3ac8c29075e139c33c81250af60f1444f827117c905663408158824712b4091815b8d062fda091c761179e30140ad866b024630aa0adc69d0ec2056c0b489a7014105a60ad85f10ec21c1c5e78c2b1e8a09bc60c82f5221e116c5fb415b979e163c342872317ee30ac7a2826f18323c8c22d910d0e3a012a0acc7b70dfa30620a7c8411855053635f88bf220e012a0a4c5ef1dce1a1434f861b142a18620a3d18b009501fe53d812480f712540b08be91f9a4a7c0e388050ffe201c459923725121f348d9857120f2065c366851b0a3a0a8c152807f00f61a54272926882831bcc1a0413b8dee42f209cc69f05f104ce7399286825f0ccc1278e7324c90496099812519ae157c6098bd8824b04bc092833919a604e40998bd9187e18247fc41398d0632e2099cbd9027604cc1278b67003e04e2092c125195904e609c8cb882772f640258cb90276153c665413b80962be408f82470282091c57c813b19ae04cc025811f028e0524734814d0e46334c0998cb91996116c36b8ff2829b334c65c8ccb08b604947f183f708de3db42a4414982661a7c1278b66828f091c57c813b19ae04cc0a385ef0d0a44ac30e869d1c8d051e0258af9023e334c66a8b95187d0506025813319720504212842f0c42330a0a0c04b0f5e420209dc04b0abe1a043878bd882731404661413399a204cc22f8cd6826704cc66841378a5a2c2a099c12f19a62f643d78aaa825f04946568bd919720ce434186f30b82334477386a51185049e4008b0a824b332c65c837b00962f6409287690cd624ec66886611e05049661f837b19a6048e1378f450001042e08f804a802327cc008867b162616c43b1860712d227d2023cb631a622dea008c01113e9007669b8cb116fa3e545f7401180220074023810a822b14545d2410b8b623c043b1875d10d61b7c72881d7053e16342c18301229a124c35285d501323e44343810b02a640b2085c04105c632241c183870575011e00e85b110d61b7c3b1875d0b1a160c27580c10d69007610e801113e616c43b1858d003a04f427785d50aca366c218401d83b6004400e83cb0da61b7c728858d0b62160c84f900b0022084c6f880990d0e32ec1b7401d8b1a16c436986df0b06427c8058b7901321a1c76b401189e616c43b1858d002203cc02388bb07464bf43ae831901e613cc2d887630b1a084c1058fb70039011e78a829c803b161c2c1826b0dbe1d6c371838f1175004637b81eb09e616c43b1858d00221b1c2c3858302be075c36f86e70a3e1d6c30182f502ee0e3c4dd8e71053e15940a9810b1fce184c13e8732802313cc2d887630b1a004480586d30eba427c36f8e51053e007410a838f1b3622ec023410b919a351c5ff89711631011e0208e0d04f61a3c3129140803b084c14f80d5079637c401684a714aa00741d6401189d61ad427985b10ec6163446f829f213e004445d801d86fa05d4347898e802313ac00886df1ca216c436e86e106460c9445c8763008e129c956802d003a24fc1098df0803b007401692571a75011e27985b10b1a295434e819f075a3dcc0238d9b0215011e02382310c3d042e4f985b10b1a014422185212696185c3994109958e326a081c4ed14e503fe3b28f5281f7172c73440f98d0a106207bc72d10660f6c0f58e9e81db145449340eb8b26234a073ce4d010244b2072cd7108b6373a071c34f1da9038662c8bd481b7189470f40b995ce2d0459e89a515e902de1ee8f4903e62b3a05ac221041a388433d80d6815f1bdc4fe40a984de0002050c5ef0c324d5c31a409d823e2cd2007d315001d021e28b829280eb165c1d5809b037a1bea038cc31168d01be73486850be2172a02cc69f009b3a1c7348635009e4bd2025cc7900b236a40258b9f0d3e01346d68c0f0de6212446788a3245621047fc8dab048e39a202cc5c1181d014e1bd8000809b36bc8418c78809731e48b68c0e808b1a9c19c8f668087010c22f8b77008a0d0c1be86912281011634080438686383413088d506fa430a01dcd231bca2ef466b87db185d00de14f8e0c802316c4369832510d5003e3b283450e5e13da006c27b0e16297a004c7651209001e39f87310c963b7a001c351138d000600090f7000643cc2068ebd01ce121c2578fa121c9000e75e80090006422c20984692476035426884ed21fe43ec00390f9091e16fc02286bb04224b0c87340078012104c234923b24b2000c845800f0292002427690fb21fe1344311900f001a001c47f400d9d7a039c87f800121ee01b48718979061629244438e5a800f002427690fb201e074c75e80e721fe034c06a80530006422c00090f700da001c3c3928f0f7a434c87883e9071a0f3c1139052800f002427690fb201e074c75e80e7000e) (ReplayFast.packedGroup 6 0xc404b819b03be1d5483381e926fa1c1c03285bb0b22069c211809301ae0c5c35d905a834f49e437a86e900d601a483391bd0c8e41445fe86c5213e18b4830419b8ec21c1c134416f812e0b5478088df03c20f3a04bc0310ec21c1c034806d00d6025c1349062812f00c404b87610dea069c0d48230812f1d84383806d00ce01ac1348f80806301b4033806b012e089c018816f03363e045578f0111be2af401582bc83374df40b78227012e1bd412681df0e0e3cd4780819b1ead09360b78031044e262c805416f8062089c04b806900ce01ac0b781e303d22abc7a6898b137d05be1138031012e28c438386f5155e49548f685ad00561ba42dd806700da01ac7c080d509e213b42fb824d0d8900c62fe809700ce01b412f806b1f020ac4557803102de089c82b425f844e4dfa126ce2704ee3dd2113c3ab0dea1d84113409787561bd43b08227012e0934034806b04c6097c4f690871331097e034806d04be3ea2131c06900d6279c843899084bf21f437788ec849b025c034806d049a27c454e89a112ce206443e8fa914dd093604b824d013611043b0870700d201b4035937f063a418a04bc761049a026c37a806500d201b4035809726fe418c70882dd04be067c362820314ae1414559425f80ca1bd41268761012e01a4036806b04be2a743618abe812f024404b83ab0b222e5c46b805b05c216dc1ce83cb01ad097e377806900da01ac4738df5246e29d47d48aa0849b1d840d483ab0dea08c63fa8742825b08c4096424b80224dfa118c3ab046104b600a812d1302251c1228990825b15940968230846f019c0358902825b1d9c033806b074a092c11b89e713c227a42a7812d0e1203e439289f10cc210cc47e4237950a166c3b3806700d6259c40a881710da1f0c4178237140a28244ff8a03066a03e4362423780ce01ac11b424b80d201b44ae894f12ce206443e8fa900222592096c3a513c227a403480670d8a04b422d8f9b034e41f2122c6f10483019c03591b7120508de4b38817031b1f0c4814015802a281c0c642318fea21c20c6c18d128229f44d8806900ce2b22117cfa9247a382a115ce0b136106364d8801500d201b40088aa5031a27e44b3881910fa065e7d48a7c831b276c00a859507521dac0328067196a1fd44bb8e5d239a1b6c1af401580d201b40338015031a065c5528a7d1f5221e443f922b10c21f3c4d889db1c1625048fd89770456045c86b8a92845700540c6819704223dac114c50514b9065e032806900ce0dec0cb899915022884533851511b227b44b38815103221843e690b71d62382c54e8a4b0e5624ba0cbc37b0ed201940cb887f103608a44b388d9045508a60cb887910da21844ca8987132214642ce90b7066a08a44d0422b832e21e4436886113ce27a44f085170b3a42dc19a89f1045319ac362419780d201b47d491a714c5063600a8ab915322a1c28c806500d201b42b9806f10fe206c4b385dd0249005603480670456065c4d8801513f2259c40c87cd031a25047058a7c831b26c400a89f912ce205c459818d158641c456a418d87521d9437b8226802b1d941d083c511562a4c114894102ee346c70a8171073a1d6400a818d115108a64d8806900ce29f408f8f1b1c15065e0cb8509130d065e0cb822904621a5c117896706a2287a117c06900ce279c08f8e0b247e08ba118c067196a243a0cbc7f5212a152c37a87651726065c4838f3d123e2494495891b0a2a35d20cbc06900ce08dc0cb82310f9108de08f8509143108c6430922b212a152c4f583690da214ac4e0422f8e0e0dec3d389e113ce08344f4422b80d2019c55c806f045224d4025811f1c162a1c51487c910c20832114c6f50eca0ea4113c7f51ea108962c783788447004c10c8ba08213042403742219dfa2f6a10ed2e705f50856706821523a227ba10ace0d11a247443e18f0f16f5084e9b687b4841f226442084cc841b153c928402f88da11bc017889a8417129c2c4410b82162cda103c32111f20ffa102c50711b507fe48a868103fe1bfc63a41ff8aba01720fec7630b6a34b449041f986722c1a0fbc64103df1fac80541e786323d3a0eed27324ea21a20edc3332061075e1378c6c83ab2f4c46641cfa50e04920e6c3ab0e7a43520e5c34f250227aa0e4c5e316160954334895083871a9c2f38d010c6501163378044837b047c12a836d060e2d34403405980b239a20ddc6f3078225b43968327048e206c56982f2836f165451741b19dba27aa0d7c597037245340aa41ab8db2083a0d1c8dd1ec905e63b58178833f17bc7794073875601ca0cdc1e104fd044e39f8112831b086410241818ed628d20bcc0bf143905d608f851702c23a545218fcc82db15942fa40598d0a172c2f8805924ad05a667783371719056e1d2839882471e0464d407f8bce406a037c4cd024601fc037814786f6122a03fc07f180a012c0a38bf7114610bc42f9219183101fe02f807f1852012c0378f3d183e145c3788bcf17ee1a0c0a78c2b0bce1a9c381895b0d2e04920a7c76902930dec335414780fe30a45e78685029d01fe60c804b17ee19dc4a4406f80fe30ac02f870b024605246148123099a01bc6028be5067219e444b814682b3217c43b808680df056c0378c29099a012c1228bf680df017c350807f18560a7c0378c2e80ff19bc03f4123853e))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c19e8e8f1465003608a87650e161b5436f88f9001a392c20180d50eba087c8f341df8e161c1c020866f0dc20df405483210636392c7ac868f22c609748bf406d8e0e1c2c03641d995ea3ec457041cf99123ec45d641ad99263ec45da41a98de623b443e92d502be0e6c0d3cb691f62310a06dc7070e1601044e580db15ea2bf41f38b3d131204e206dc707139616f43858041034e31fc66483e7194636c443c81392456091c06d41a7834e047c66682c11b79069e08f8d8f21ae310c71d88668337363458f8d7d1af206846624115853e1b5408a82250022065e383823c832b1c1c56c418d839e01ba08ac29f022905ae2848098822b1c2c38380410df206343378123022a2f540b58b52822b179c33786f3032a2eb45b1826f069e045446341958de63eb20c6c04102b71a9c091cca7099a3ec45e140db9ff203841b6405f81b6017c00887650e16081c00087070daa056c3a1869d00020a7c020826f024505be92b8abb0415056e00887070e16163c0ad829f0247048c2828c7282b71c1c385826f027b0a7c020412d823e05ba06dc0db0eca1c2c10384010e0e1a247c8902d03b204fc471828281b71d94200821100be00443b2870b040e0004200870701b6048c6508bd5191209540c640db80221c2c22f812d190a32745e88af10aaa19c43878c7a80bf1d94200821f0eca1c2c103800107fe0c9c38386f900be166c3ae86a501b61a04388412d9bba09bc64a40db80823e2c091859d0259017e38587070eca081c000815b024610040f580db0df204f402f826f17aa2d8c127818d97aa31fc0b7821101c105be6a4836c82b71d9420081eb0e16081c06d86f90e0e04f402f800104de056c60582d118ed056e3b2840103d61c2c10380db0df21c1c09e805f0ce20004137806f16be093c037870b0df2012c159870f1e5a2bbc111812480bf1c1c385804102de056c02f82d1184505be64b82d1191d056e385870700821be40ad89ab1771056e1688555096a2ec209ec207027a05bc020413d800204b41378c83181631d2096c0a91911036e3b2870b02b6117c06d813d025a371a09ec1eb0e161be409e816f9b821a040ff8f10827b1a7c3b287070e1604f206dc15b03d61c2c06d8fc1191602a46e840db82b6117c0f587650e160b4406d812d1bb9036e0f5815b05a201bc3b287070e161b7434f868f208a036c1238f99192d056e383870b0eca0104096869f027b1a3c06dc0010e161b7430c815b1da2036c3a7813c82b7479c8e9813da2fa18a48b8412d8e0e1c2c7c88689025a45f476891e682731c1c38586dd12f904b6383870b1f221a248be874f01b503d68f0807881633034056c5c11b45029e0088de0812f0e9c09c406d9f620102035c34d02b501a608b807480cf1bc43964065924612c47fb403188b2118402e4015853e00c400a8981136e025c4a98067196900c604b8065128e00c404b806500d225ac0ca87cd10620f22034c0650062025c00880a712b901960328069048e093c4bd825100da0b344d08e690d8a18442664069815a00c4198806700d60b243fd87cd032a1fcc91b806900da01bc00889991f522642056c6f3048100c604b8031002a241c48b82451249029e03480671c16029c3e489c924563242053c06900da019c117409780d201b405387c90f8e48ac91b80ad012e00c4497899914ce047c4f589c8814f025c018806900ce029c49789991c16299a053c06900da029c056cfa90ae6146453140a780ca1fd403588792456029c4c889c10de63fe4585824714de39a453a82030d89029e91b86f111cd025e04b806500620054008890b130201bc0ca81f30f9a264441887cb0161025e00a806900ce02b407a80971406382c08f830c812f02b404b87f500ca1d8407a80a70dea0054034806d032a07cc3e487cd245620c47fc8c9107b60f5c1238327075e3c044f383a3146e0bec2bc857714d2410a04bc01101ea02b40348067025a201c3e68096825b0044648804a81eb00444e780ad002a26dc4e08195023e1f2443090d7138902b60188011126a01943b080a712261bd43fa8a370b1e247c27f891a814f00c4053890b0de64d644b340a7814e01a4033801100de02b402540a7814e0194034806b032a1f1c944896707120ebc4c880b1832a1f3c4498f010b3626542a68b9c814f00c400a806900ce029c48b40ad8dd6259a053c98112ce20643e68e0b1405025e705804a80cb019400a8a110062250404b88ed0f9a06540088ab8812f1bcc4d84065954a29f4018894100d2019c115806900da1f1c91b8196806300c40368069012e1fcc91b8065032e2a92032c01100c9025e018809712ee005411b8a10812f01940088031154a025c43d88b315aa00c40c4873b00ca41c45a18ac2812f00c4034806d032d019601889db006226c40188ab900ca25dc018806d00d62b546fa8ac3003e08a2032c031002a2844033806b23f606344024031802a04b4018801300621bd40c480a7016202b4032806900d61c1c3b0809726fa05bc0cd8f01201609a4832934d1d8e04f481d84ab0ad2170c07a85aa833705bc04b937d00621d8438386f500d201ac0cd81a7137e417c76386a500d201ac70481df00ca06a42dc897322de06b4049903b01ae1acc18083190d8a427c828905b20c20f4c315903f141906a651691bd0fbd069e034806b02de) (ReplayFast.packedGroup 6 0x764009872b042a2124023825d117e04e206dc16f00be065438386d5003e065c0ef8225028e036a0cbcc8915ea14544eb416f8e0e1c2c0208a0f0df21b540258c7f0cde0d3c1378fb1174a36d435385e7008a141446381271af208944e540a3967608a46e9405f8e0e283c2e0805f032e1c1c3858041194209bc6e48de10daa19bc7d88689177e028c6eb859d028e293404d87470346446a0a3c1df001b0f1400640a38daa027e11281de80f3385c6f4405f8e0e1c2c0208ca10df23364137866f0386017c4b64027847e2772012c017053e087c11e40178e0e15d4108821b028e005c03c8707049a035448483a7014624641e3933d212a00942e78a330916022404f81d50c2e05bc4669279004d093600b8079212a00942e7821b0422051c245809f1cea1c1c37a87651272035c1f085b70b321d0c30a81d58e0e3d1403c89191179051e84a8723028d04be097836e813f0264012801701120dec6004025802e009404f8f0107ca075404c409fa016005c58e84ef26fa030c78083e5004a122c46f827b25fa0f8437a8765013e1d0c30a88bc813f1cf4108809f01462334013c9110039009678083e50916005c46f827b25fa03a434540178eca005c8058f0107ca122c335864104a1005e71087070eca005c93980250eb23b9c1f2848b0c923e3c22688cc804b388400b9273004e39d401240179cea09344df8017004b086c35940178e0e1bd43b28027002e00943da8363091619ac05586410c4d09367108e750e0e0f8497e83e50436093465f848b0c761d94335825198020262126c0d712fe0312122c68f1d5909063ad84f10eb1025610c809482f319ec71083c5151a47840bc8e6c82f716e40bd8f6e846f1c0475a422b99822c645ff82a71a8d03361468397019908761378bd4813f277c7f0801b013e0872114c11f0361049e1158d090452340c11b8d0519c231240938bde84533384114850119e108a611b8d0504522dbc6248fb117bd08a600f8b010d3a08ac68486f5046e34146708c490ec21c1c114804b1e8a00444a6859304de33fc1d18f5519fa32a4695845b02c24152115c70d045508de11582371a06341c5ef8ce10cee2694624423799c208bc118c509009508be3428709129508ae14f8d08824f178c3398703024e2034451924122f62e42114c50919c1089e8f986d11049088e6308b1517f6350c6b08e6719d508362c980ae80f71bdc5684015802a01ea01cc0150071082e00a9266841300548694207802a1dca102c0150ed907fe00a92e083d300543b841d39efe04920e8c5b304b5061e1ca8186805f237401782790c720dba0a6c66b0e6239a2097c723119903d63838e750b6a175c391894a80fb159403e8167140e02b46108d1706721bcc07b85930a02360203eca070ec21c1c2b2894b01f22f4c7a281d103fe01f407a814d02ce41a45d88c230cc20d3c127812f1c5a185c754414d940e01f407a87610aca03e40b38c8f08b608140a6407d8e0e252c33087610aca03e403e816703d23134647833908b6074c102c54f18ed07a60b385650ec203e47a281e91a3209bc22d910d0a9e33fa0f4c761036e159407c8f4502ce07a422d826f067243a20ffcd0b190236e40228dba83a31d842b280f917a6281c1a18f6d036e4e1c0e88d97182e32045938c07192107463b08707040a15944ac816703a2153c2808d7283a31c1c4a5866100fa15947a2816703d2116c886816708b609bc5e68c7715da047c106886710120744140836c83d3059c6118c8f166236940f0cc91023e3a5a0e9c4a322a9074678487231e19064613780b180021c8c88740ad8bf602c42e080ad067202b40b38677099a225c6f940ad815a1c1c0b38be30a120e7c03740ad82ce19dc2fd80ad04aa10cc305889f10122c2c626870702ce14241cf8c8a82cf0404340816680eb01d43c2875e820304046ae41398cde3d1a082c045099904060808bf50132316c0828d590d0a3b9c35880a122da1a7c5c14105808a356a080c70719ca0e7c672805d1aaa026469e8bf51446053c6ac837b11b232dc6c78b0f06e60c840548c5a81eb0ccc19c8b7281cb0e9443840df83e640a202fc4cd04aa37a2006c70b0e0e0104337826f074e003408a805f0dc22ac479480df0e9e2b3407280f509c60fd416c8ae70042424c7bc81911fb5037e3708f29055e2ac48a68707074e017c00681150eca1c2c3ae86b501a6134476884e301be100c0a9868f0cfa446480a8101221d037e383870b07ea1a3c88d90152122443c7ec81d30b86037a07ac1df074e0034383805f022a1c2c07a8765008209bc33782bf0dc21d740f080e507ea0cfc0f481ff05b204145588acd229a1fb46f787ef02723b443449103202a42e47e2911d1e4a3ddc0e882530d5a390a082c1df074e1d943858707008209bc072811500be00341fa833f0cde07a40ff82db05b20c9c3ae859b069e1be436e8ed3155604143f088a3052e21045c78b411bd200ac3dc899a83ff1d943ae859b069e1c2c38380410df21b743708f291da62aac08288a3108237a409d82751e6e025a082c26f069e1bcc4008877115e3fe44f5825303fe179c353937511924414849905922420e0408241ff9bb62d0466e88631b9d07a619382470f0503963b283a7022a1c1c006870b008219bc201821f041229fc768868f223a443c35380e483c3)) (q (ReplayFast.packedGroup 6 0x19c5e2826f00a5019e00786970c46003c7a2837b005e01740548aeb18ba068461e401d80e21334038873f0e7a1cc4007809911761a7400e86a50d4e3b9c5fd401d80e200745ee8b45066e2fbc0078067075e3c042cd806b001e1c34008810100ba146491386c12391019e038801d17ba0f54419806717e101c600e807101321cfc398873d1176311403fd16d16d501c604c869d00e201fc06dcc5d0a0a315203fc00f00fe0cdc37988d10efe4b241d789bf0d4a0f6435f407f8e7e1cc439e80991176007400781db17161a745be86f30e1a23b48e8850510fa0ebc5c28f010022166c02e8fa7020101c68b6873d0e7e003c04c869d0e6222ec5be8b8b008a2e2411785051709007603f801d0e62003c038809918c62e2c7d881491ad901c6266801d80e20dfc39e800f013204ec34e801d01b62f1473c8011029e059c70b8bfa81b7003c04c8f9516ae036c0a78b8881b7141470b8b850022059a040c6791c5101fe34f809880e31cfc39e8731001e026445d869d00e21a5c61e8bd716ca32c457b8081196901c639f87310e7a22ec0388013187a2f5c8b68b6480e31a7400780170e0e1cc4008895f00ba053c0b38aa71d8614646588cbd0b363cea035d38300dd003e14f8bff013201fc11e807116322dfc0078169171a093c0388b19001e33bc379872d12da4b248dc880919820ebc14d806b06cd01fe0388b19001e33bc3798a4500fe330439688330ffa026400f8b8d02d24b2496683af03d6036c08b824f15ad036e1d28597037e06e403b817312060b4c14d8247202e1bb203fc0711632026400f807e81170a6c10140719a8e047c038400f97fe1bcc396880918ca2ffc0078b191922351a007c099011633040078013003e08f2045c00f1aca2ffc03f8099003e141469c407f9f0e2e32007cd71001e33042ca8bff013204ec7ca8b8c801f0f142ca8a450262026409d8003001e03c40c04071958e319202fc09900be0a7c6d88071024e0ce45c0807f0a0203dc2c98d7680ff017c14f85651b6101c602f829f140e36c2036c70325424924920402f8462315c1bd805f029e00ba02fc16b009500be7a2800104de012c2848d42804300842fd8099086613342848677037a2ce2010c04b0bf605aa006c3a3204d000e006802100be06642c9870b053e000c3838f9123ae026401780410ec601b404488d504c230cc0e7406d843e176a02fc29f0006026401787070e16010402f800d0022272c06d86f9033a01c4036866717960d3c1b28ba7191101c665080e31b9100be383829f099a000c61a870b008200340088c2717aa008433186a7011606642c08b5280430a7c001800d00221c1c4e5870b00821d8c50786f90daa01fc5ea8c35184e13345f6802100e23a345a9808b0b261a8451b802e811746242158c0880ff0a7c020805f00fe022c650407f853e010402f807f069e249a03fc66300220a7c1718c9318a61a9c74680ed1d161d245b18c73084a22b4189406d80220a7c21986671a9624b442e896105c5000e00687070e160104001806d00fe048c5ea8b53033201145f64123801a2954383801113961c2c020876302462d8c0db83a318b23b0462141238bce283c37c81a280ff1c1c1718bc30332077a036c003001a1c1c06d876300da0b8c2668bc3069e06dc8f78b4080db1c1c006801113961c2c0208a0f0df201b45ea8c271c2e3022036c5e70346004464980ed18e5000e00680110e0e1c2c0208a0f00062f546138021099a01b403f8c0880db179c0088a55008a2fb439583a115ce08845328bda8007003400887070e160104507806d05c6324c35380ed18e629540018c531d1a19b463240038e0e1c2c02085e70e560e8457a8003188503b6353807f941601fa06dc7070e16036c14f8041182a31fc7d88ba481b70a7c00680db00221c2c38380411b4e31fc076820d1af2385c6da40ed8e0e077c63f40db8e0e1c2c14f8041182a31fc0e48db0801b0a7c00640a3804a03fa04fc0251741017e2f185e71bd1011e2ce81e510420dc2017cd6717b50036383870b0082011c5ea866f001a2d4c199802f1182056c35f402f841e0102006c707008e01bc4fd8707008e1be40ca870b008201bc5ea8c1d182a19bc006805f186a087400f809f084a159c347822b005e446204fc7070e161b74122405f97b60d5c076400d8e0e3074385804100be30d45288c09099a1c1c38580410cde307428a8bd5113a1844022842509262fb4327800c80bf1c1c5ea870b008227ec00f84cd008a00345f640478e0e1c2c020819500be05bc0238dc519363ec45de809f1b1a036c09281471bca346c35385e71162374a04fc70719361b5400f809f0145036e3838dc50e16010464d8fb1177a1a7c28a86dd12da3a4c80f404782de1c1c3858041032a283c02381cf0a2a275c0ec80db034e239c11b85e70245036e383870b0082073c370837f1a360e940d6859d01b60df4706834303521d4c89f40db86fe1c1c3858041039e1b841e281a8808f011c0b78707032a036c0cd8147032d066e282819a81b7011c0b787070e16010450786f901b6070c35385e70a0a31cc6be8cc50cde14544ad41c38e0e466206dc0470e0e1c2c0208a0f0df2346c4e591990d4e179c06d81a3869e2324451884081b7322464989b918e5011e0b7805f0e0e1c2c0208195141e036c0e7851513ae) (q (ReplayFast.packedGroup 6 0x3ccc005c12f2506076c39e874105e6204407a800b034616cc05e400b825e4a0c0ed80f50e7a164c3a082f30b2a067c00880c101de023c08381ab00163a8c09f802b021a1932005c1db0e7a1d042c9859505e604bc0cf909525062734077808f020e002a0d5c9cd250642540d6800a820f4a0c3838ebb020e06aa0d6d2830e0e194c0d5c00f015606b20d1c0d70b0a311a0cfc76701f211140c8c00f0cf627343838a970c8218ec32489bf03562ab4072412f83b6164c39e85c911be064400780110e0e1d9c79f81a3025e012422281df16a906460ed85950b2600443b3867b033e11140c841db8aca076a0efc723117906460078707025e06440f081a68323003c0978bd30e0e053c0ef81910e46192445e41df8d6a1904500828683b7276400887071e7216d42d981df0ece07840ed800e83c30e8c4fb41df89323a7a0edcf390b66273484a87071dde069c62741d98e7a395205ec0bd2015073e5e991e503ed00e65f080390b82343a01cc03919e6073c2828d0c83ab1a0c00741cf824e00e46798be103aa34441258011039e009c581800f092a3a6c341842f16e20d0c571824f2296456c30b90c880732f8401c81d9160500e634e8d1103aa007c01c8b711f2a32aa0ecc127039f047c0e74069a50e4a7c123806883ab0a7c68941cf958e312a0e4c011004d014e02992248387014c52041bd80a63b1a0d7c053044906b6029841a8353014c11c41a780a60c520d1c053084106860298b928337014c317419980a647f20cbc05317f1065602991cc8323014c32b411380a6044a0c0c05306c105ce0298a1282df014c4a6416b80a60de20b4c0531499059e02988d282b7014c4f2414f80a61942059c053016505260299146828f014c447414380a63c1a09dc053206d02ae02980aa8273014c427413180a60fba096c0531345048e02989b4820b014c52f410180a6050a07bc05305dd03b6029874281cb014c37440ad8b1e009a03ec0530ed640da033d17305123bb2013c067004e01fc03e8d1480ff14240074067815201fc033816d00ce0394395807f00ce0ea40568c21191a08441bd849b035d03ae466800e81cb17fc6bf402781d601fc3b080e5182e003c611845b004e01fc5e687071e7e01f47a2826f00de154c886402780a6039460b800f00fe2f3438387610d0603ac61180271e7e116c0c840eb81ca01fc0568c21001e303434186f10d0a3b9c3588c6f01421a7c5a440ad815a01fa072c0e500fa059c03f806701d63cd46ff40eb82ce01f4284916d175d039637981670d0603945ae8c6f00fd039603f80671e6a140463540e38cda003a03ec07d00fd036e3c981fe80ff0a7c0b3807f1b0a369c7c48dbc80b301641c5407f80fe272c6de8c9300a61d8c06d8ccf00ce40dc5da8c2702ce1c140718d1d0e56375c6ed86770ac1038e19b88131bb5036e0298067055a48c46eb40a98a02003a033c167053e02a46de8b3300ce369c4e5854f13ad019e14f806700fa309a06cc525001d033640089d4815301f403340998866003a03fcdd30a12059a03ac05301d501c600187a680cf003c284800f00de2cbc645804b03c236da031c483001d0156248800e80a7451402986f70dea19746fe405380c649dc39c873700aa014c5ac4055a28a018c93b800f0dee1bd4222848d0ace16f432e8e3500aa38c2031c00f0dee1bd402e84910d2238ca02ec47d001d014e75584c480632984702402f92da049200ec29f11a9003e00e802f0062003c029870700ba33ac4a583390cc2003c379803480bb00bc503800e803b003c0178031003a2fec04c867b0d0a028202cc11700e900be00780990e0e00740178e870c6a3b9c3428a01142900be018802f19d6318419c8223006235840188bfb001e45b42828b891e6a34d2017c00f013200c402e805317f628e46b0837b005e236465e8d8f023e2c5439585051a69014e0078099003a016201cc0e5002500d663491d08063014c0078f13006200d46228b57259221241d788bf137e1a9409c403580a600c4789800f006a19bc01c8c6f168900e602980350cde09bc02282f7171500d603f8bdc8063014c00780990ec200c400f81b70d92059c06d8035008a358c2828d36806b337c70b8cec8063188c0078f4500a600d4031826f00021c8c0188bdd024e2bfc08f8b9519d900c600787610e0e188c00e86f50672011453d810500da00c41d789bf1a8a00e457b8e67024900e651b83a31272003418f89f7019a0e72018c01102ce003c04c8339008a09bc381866f1e261c1c311801d069e01b41d783b9076e26fc352805d17a6146446385e100f6351458b826f19223acc08f88051fa63f5c73287e5006200e414b40639e26003c3b08707178a311462b8aeb0672018c62e801102ce05d461e83a313ee47441d7893880c72bac6228f13099d00d6029800f0cde188c7a282bf0e0e2734245894b02a2054c02e80710672019c01a826f178a315c62e8aeb01c6047c0f98410806b03647658fd9212243bc01a806301e21e245298f7680cf003c02987071296017403883390cde188c7a28067048e02a41d789bf01c609bc99190ee81c72f1462b8c5d025a2baa054c3391e264742038cbdd188a049c673820115fd019e143828f06920c5c6ea4053801e42542b28053001e026439586231e8a0dec000826f01b5014e00786231e8a) (ReplayFast.packedGroup 6 0x3a138c47b001d09b627d800e84d711e400742678a1a003a132c477001d098e243800e80c30184007425f8902003a12ec485001d096e213800e84b311d4007425388b6003a128c559001d09362b48522842f15a425441838ad2060a109c56924a906162b48184804f162c01341f38b72009a0e0c5b7004d05de0bb8026835f164401341818b1a009a0b7c17903010016002821281431c8c05040e7857e039a089c019022505661d181f502de01bc0ac81af034606740e080db03e6441c82e41c1874607d40b78159033a293c08b81ef07860dc20acc027033a283c1d181f502de01bc0f783c3008e036c0ac888b254607ac0e08f6b0926045c74841f58152076203ec1d903de0674758800e80cb206c71b819e807b068403c80650d4a1a9c09e870b007a1d943ac819f075e0d5c5609289141e239a01ec06500f21aac35482bf0456068403784ad042e068c19b8a0f0e5a46e44918833007a4b2406f92cd076a07d403e4065857e08ac03c81a1141e0ccc27380650022076434e91b91e323c741238661225604f2125c109047201ba111c6f3109220ac1e48222848b2b1c0ef423f823e078211ec677001d042e085806e837b1c1c0de838482df1a840b74239853e442a008c29f0021087614f821c81c30a7c0704109853e0422073c29f01cd00ee14f803a84630a7c4cf40b9853e02e2117c29f18b108ae14f899684530a7c7034225853e08f2111c29f2451088614f869a84370a7c4d94217853e26b210ac29f1279083e14f8942841b0a7c4ba4201853e367a0ffc29f191107de14f8ccc83df0a7c60e41e5853e32ba0f0c29f1af1077e14f8c7283b70a7c5cc41d9853e30220e8c29f19f5073e14f8d8c83770a7c52d41ad853e2c7a0d5c29f167506a614f8ae083470a7c5f641a1853e2f6a0cfc29f17a9067614f8c1483230a7c629417b853e31fa0b8c29f174905b614f8bbc82b70a7c5bd4157853e326a09ac29f198904be14f8b68825b0a7c6214115853e332207cc29f16c503d614f8b0881e70a7c57e40ef853e2eb206ec29f16a5036e14f8ae681af0a7c59640cf853e2bd2053c29f1649024614f8a7880470a7c0119231002101e614f84cd00f22d043798ca71b6a200c6484079853e024469484cd014e180403c4091853e02446f29199053e1d940538cdd099a1cac09d8bc300220964943922b18221332053c0a701231d8c06781b70121033e14f8bc3099a45b465340a7853e37940098091003e4662048c29f002217042664079853e337437992c925ba01e43968bc303d64a2440483ab03761cf433a40838eca24e203ec0db0109016e64a806f22da2eda02cc1a1004d0106217800e806705b4020807d0066010e14f819c8067010403e84450ed605b410c85950b7a0afc0c483d10cba1a4485280cf025a1f4c3c980431f2e037404180331e09010e07b82eb1e0a4364145914e8083165405740318a9e003a008cdc9002236446d88f89001d004601880110ec6009c6e48519008604ec0078db10a9e000c5df80411a4a2f1c964835d0229010e0188011004e1d8c0208b3d01ae336403a804280630164018805b167a30d46d88087823e089a02cc041186a349402c8087002605046504087804e01046f08c35167a37dc6d8811f1b9200c41df8d3280b3009c0208c3519b2016459e8df7179236c202cccd9004e010461a8d2501f2016412392870ffe201c91b88651b6200c4043404181f22b1402083c5012206bc0bd802501ea03fa048c7650082009c61a8bc7119e239c91592371b62145c2d08e4102b632846488b3c80831d9466c80911bc2029c0208027167a035e06b8c34812330d466c83510122016c59e91ef1b61024661a8cd90eca009c0488b3d01af36c4001817481231d9409d80f280b703e402d8cd901de34940538c3512da091c02c80f280b703bc6928011178e16440bb83a50026035c1d7809100b63a9c2d4409181ae0f341e58ac50022004c65080911869035e56283a50022004c6508177186a33e41ce86e71bf238540b880918b6e035c048849b105103be07c812f008204d41088f6b186a33646f080ef1b9104d60bb821112ad04be02080f31bc101063b580410b7a2b1405383a900060654494895f0b66085a08acbbf178e36c44e98e8c820f143c01340798de6239a020c01102f201d40138ca1008201e46c840f9986a2efc8b68ca081eb1d943f78115048103ce2828d9081df045c6c78db0817b1a842c9812c809f45a48b3856b20d900a60a3844a80171594014800b212a003c4e68643068602f40278c4e817f183c072402993b2002c02780bd137e003c0148f45017e402c2da80bd01dd02fe7098c4e805300a43b380f9088a003c2c987670016425407c89bf017a013c2ef81eb18062b3c1d78b8125b902f601489cd026a104c0f740bb8de617e2014c9cd25061c1c07a80bd13b2023c2d987eb034e0fdc014802d137e073c09f83cb02ad013e4e6800b04c2185c05d808e8017013c2b2800b139a02ec47587eb08aa402a05dc76701f22f4a027c565011e002c0278565139a185c13280110e0e06a2047ca97001d002e2b2800b011e03c407980c3017e02ec0f382d71d3e260c3a082f901de2f4c9ab819081df003c3b38959152e485c7238d6a811f002c0f38565212a0d22005c70700160bc40ec808f11c200442da81d0811f)))) (q (q (ReplayFast.packedGroup 6 0x7243b18079000a0a84379844f1f3a421c4d7872d0f8622cc41583af101200948df86990376074424b83b312064b3412b88f2806f068c0e4807903b21254002837f045603743b18a0f1fee4b241d78024802b01e4002801500de3e540b640258d4a1a9c05a8758802b001403c81c9002a0a8401b81d9004a036c0b08b60804b01e400282a103920dfc2ca8219012a0ccc04188b50ffa0b3c03b80248107072403c803703b2125400282a10eca0dfc29f91bf027a1a94385867b142e09a410b912507c6448a01bc005054201040e4837f253e1c8440283af116614fc09e8a170d4a46fc05e40158082072400280dd03b6083401b929f092a20143ff8015116648dc0d486950d9a15b42cd8928800b001405481d903b645b40ef4051a2da033a012cf43153e084a002c005015204d2002c07902b21bcc04680a3067a0094002813d15521b840458f2a800b0564028809f01460cfc1e280050e1602bc004844f0d4a1acc45981e303e6471414d91bf018500960468159004a1bcc4768ac710ca05ec0ff808321ae0422046c05102b202340898051039204c2046c08d00a20564089805102631414125408d80a205643798079011a1a7c008811301271254049411381860912049c4390ec6000c3ab8221032502361d180790292024c24a81590de60e8c476887d02261a9404641138ec6000c3ab82210851024e04981de822302b40b540ff84821012027c04f04c63a22079c98504661cd2078d277098903be138805d1de9039e00782631dd9038e35080ad0995024e2c980928187078408f81ac818301fc03740af8eca1d5c358880e806f07243528037008202bc09e8ec9142e166c1d78079092a0d44390836905421ffc6ab80ee806f072425686a50ec61bcc1bf8079092a1a9c09e870b1d92285c1348265075e0d0c01b91d122460a840ad40b58e1604f201ec19d0bf603741bf821b007a000c2c981c90ec603040d18041003a19ec71080b503fa256413b81ef0a96166c7d2885d246e3d740af8161086a036a060c0dd0dde1cb440d819f1d4201e2052c0dd06fe00f4052813d0e161d8c5078079045609a406081a30e5a067c40d8ea0818317bc385869d0392164c1bf872b008207f406d807b030605847d740a586fe283c03c822b0405024e50780c30302024c0ec81a304ea08842cd80c08127030c507872d101227ac052811f01250386079811f0229031643a857102c2029a061c5950b2e0892060d1c900f102f60ed81d91f2a04d2011c73100a2008a05cc051074a0654009405182b201442e08010811b125437988cf11da239c915887d115a1a548df86cd0d9e0a6c8d9836702be091c1ce92cf0cbd014600f83a50d3e0654112401d80a202f409e801100821fdc7c88011027a007406e91010666227c3f3821d05290146008808d027a01043fb8050815f1a9c03c408d8082004409e801d104e07d2042c03106e101460198a0f00f9010e0678ef7025901060468a07141e01040548043017a08fc03e4043811a281c1188051010a281c054804100a2047c0f085930086080404682310666152c0ea821f0ed6063c2ed859b015e21e47ae81c8815f093c91587e310da499414c805d22510146503819d008607bc28a80a903b2023411883330a96407c212809904c6003c0088f4b161a01447c992b924ee3b82042ccb501c101060e4808d140e036c053812102360854021854b03aa01040d680bd04620ccc12780af01e626740998805100e01843f287c310ca0a5416982cb019608b4042825b040a1e42057ca0707423d2c05c4041814e035c28a8041203d010e0468a0700862a3c2c98093815206b2041c00302f203fc1e2833d0105010e08b815d00860234503821f022e1dac07080930d1e030c06280e3074e02bc75f869f03023f9c62f816f242e3f9c1d38185190e3bec02480c1057a0d52071c08d140e08c40738cb503e9031610f80c48187087c08b876b0186164c05e85d9157622dc4e140c3940e029408f81f4814b02a40f04093811a281c0708a0f0186024c7ee807c8127030c049808d140e03840ea821f0462495c06280e7014a43ac7cb8cb51f46149c0ce40c58ed62562061c08d140e03840218247018608c412781f50b261a745868131225618e46f640c380f2283c04680bd015e01f48228181023e17bc0f08e170279010e0468a07141e0044021801d04aa01f2021c08d140e004434881d5141e03840498261017a01f402181368127075410f81172112062c13e904e811b24a4005811716a20314049876b01e2368404680c3018208642ca83a90372078c01981730392000c07f87550426070c0d385ad028600b4088811317e6038a062c0c504fd09962748216818b00cc06240e381c60992062c5b3018909fe01982190ed60ea4201834504fe05ca0b8c19d049e05c2132c6a300f218345d5869304ca3c9a13fc00312bd09f68a689c2800f101c07680f105d6001a071c0e30cba17bc09e425f84be01741388ea484bf3a7402a90a6818f38e412f80c684ef164c2ed427580fa03749648275075e000c435427580fa037406d80df00dd01f603288cf10c201f2032c1590342036c473923700ca1d940b580ad033a000c0b092ef0b361d6c0cf83af26b5019603280db109220ac03783c9034501960ac81a101b6072405e816103460194396400f88e6) (q (ReplayFast.packedGroup 6 0x1f60038d2080f3001c6284077800e049a03ac00719e901ce0038cf680e3001c5834069800e347a033c007079d0196342800480c3001c1a140598e46001202bc00716e9011e38f8004807f273400240399e8a001201bc007007100ce94180048047001438c860f0271002e005800480430014005807f0095001e002837b000d005e04e804a80273b347dc400780fe001400580070026005c59c4013800a004c1d3800b00e20494383800700ce020400b8b35126e2ecc32a83210045005e0028013074e002c038812500ce012c38390950a961da408f81750a8e0444403801710ca1004203852b075e0cfc28985151f9a06f40af802703822a244844013800a002c038812500ce001c025848b002600845d9803315ba2eec5dc85e70a8e1ffc11b8ba880670014003800b00e204940338351009642542a580331672093c1b58dc2806700140058071024a3e54033402180ce2edc7ca8dde8027001403383510cc2002c6c18020800f08440028065000e004c22286170915004e00283a90ed2101c03280070696100418b8189212a0064009814504750066245800480270014075927715060fdc000801301121fac26488ea8027015c488801300c2098c84d9167204645ac8b484df038a0c3c2e1820a80273a647758e451cee07ec01f81c51cfd001e002806500260ea43b48407067e01cc20083170032001c0d981550a6a00cc383810301d500ce90b933e80330014032801307521da42038401008e045c094801900660b6c72c81a5006e3f9c5c74037800a0ea43b4840700260b6c02c8401062e4254075848b00d21c64700803680670014032801300660ea43b48401075e019c17c901902be3f340e94019800a0ea43b484010026011c094806500320be404b9019088a05dc1c980eb091600dc3454019800a004c84a83a90ed2100402381290032019418d8aad05620a0c38c80ab032e03aa023c1bf036a05540c381cc8027001403287690752101c98a8013088a011c3848071034e03aa023c065088a011a009c075000a01945038019088e004c0028707028d01d60028bb3000a0ea43b48407262a011a034c0eb00d2427c0274019800a00643b483a9080204ac99f815480cb00143b483a900ca101c2f99315140e05a472f8707034e00a40754069811203aa02cc0050ed20162033c005140e0302032c0050ed204ea028c05100aa09741388efe80a30144782800f1e190146131805d2319011e23780ea808703bc77680ef00aa45ca020c0050e121a143358a151c7d00f613d827901a24c9201dc00524ba49cc0a684f4806f00143848101049a0662011caef0001007602e9034802b000407780668023180c07f8e23080900260548d86800b010401b819d01ba283c0028015000600f40d0800900461a940f780db003a01bc1e18047015a00ec34e80790022444407e403d814a00f40084041806e001400a816b141e165c0324037806e01a4379872d101201fc02581ab1922055a01bc005008200dc034801d022a02140fb40378de60d4401b872d10120da40348005008208e201bc0690de6239c91b80430b36001400a803702220314396880911da21942de837f07a208844a2856f014e085406b855b02c6059486b8f83077a0ae4090840d0faa07a41248076806f01a401b80690de61cb4404835106fe01dc8f781708087001403486f31092203447392890006010c396880906a20dfc03b817123de01440d440438eca1d6c1d79363053631f400a837f022245640b08043041e21bc057813c80d3001400a872b002201e40408005002a1cac0118765027604bc03c801104524af2002c069033a07bc0428083000a01a406d819d141e01f40f7851501ba09d42cd88491056037c966806f0316168c0e44069800a283c03c80830e5a2024424882b002a02342f086cd0d9e17942f585ed00221a74034808b042a47cc1b381210236091c103861f0fae109480f90492542071c2d34069802a01e404685e500221a742f3813d0bda17ac3678005141e020c3968809109220ac04880a700ea04640348367023a07a4123912b0cc202ec923904903da0822046c005011a029c03a80930446012a049c08d141e233c0e4822104022fac0bd4075800a029c5078083109220ac00a8ad71d8204540b883c900ea012a046c08d0da214548f98005023e035a012c09900490236002808d023e283c46780d717d608ba046ca0f0e5a20244f5808503fd020e00281a301ea049c041808b8d9e47ba041ca0f119e049c01c81a30a2a2fac0c84069867607c41ed4023804602e2002c06906fe0012034c083002a022c37988e70e5a4a24404808d012601a40ad409381163e1c041408d81061bcc04588d10f8621244158079011a2c8c07c82a1049e468a046c015003e00442e080828117020c0f2812d011645b4097408b82820052041c0830342020c002c0b900460012041c1a3033e0ec450788e726b64a240af91a90536020c00a8957019207ac3df40838346067c50783b12592037203ac76300e901de94380e106d900ee3b28122803b00542c98763024605bc34e801c806f3e1c0d44015802a16f41124025847a255200ac015004a01e401b8011178e00ec04981c88077001404081d8806f1d8c00281b7015207640618ec0804b02a40e74015800a0dfc00a803b004a02a40ed4025806e) (ReplayFast.packedGroup 6 0x1b4436792a1105620b442f88990a5609ac318400d811a002c000803b0042047c00c8369069a003403f87ae8033002c010811f100220ac00c85150792320a00cc80710ca14ac031852e802f008408f870304de32440e58805100e0ebc4538865012a1a9431986370d9a3acc12c852a802b00c401b4003800e00547d8800700020ccc33086f30006002403c40158016005403f8b5e802b188c01c800b00c2000400a807f00ad005613786610672003a008c5c1000d003e70c803480131a9c461400584a243b2001c66101e900060008003007e001c2a580050b82017c0d8807f00161704046800900b604ec00b400780160302002c00b0182000c00285c100bd0016001803f0016152c03f800680070084001807f000a02bc000803f0a96002c00a84250196219c419803d04be00b40ea801d038a39ec03780330056099c021804704da047c95083b704150016005800300fe01bc0ea80a50d4a02ec021400383aa0084000803f00661a74001802700fe00e4057803f001601bc002811f02162ca4577825301610016005806f015e00fc2a581b11e5e3fd2001c001011a002c001869d2462009c020801101a21ad406e4001804200640568001084a003c0008099003603ec00c80ad007e02342a5800b000a2bc403881d501c200940b3909915f500961ee80da800b021c06040018036000401280290002006405686a1000900a60ea8261007e00f400590a5016e4362012c001003202b4007c69d000b03c400a4001803202b401f808d0a96000c000816700c20014221869d0be2037c01c828700a6144c80f4005811a0064056800102ce01843bb800500720a1a002c77709ea023400c80ad0002059c0308287011a0772000c01b003202b401f808d00060104007869d000203b401c80a7012607cc5a780bd063a001401284cb01ee0a1a012c00b211e0bc4123807f0049003e001808d0082069c00d80fb003202b401f803d0066152c65d84f50eee00a418e804d0092013c24984b901da024c17880c90186001404a817f017a1a94007865b009617844e8404f800600a402484f519760d8c0468041034e0064056805101da038c051804e80a3000c39f819a80370144010842500a200fc01e8033020e023400c813b00350146001803f007a00cc0838041034e005200dc0030082069c030803f0a96002c027801b0c72091c02985130a52219c404807f0319013e0268243050d013601c80b90a1610b40594019807e00f4019808d0006006400a84451fce01340d78107145e01040a381c300c243ac4d4873f00022774143404d807e0054212854b00420134368901e809b002c01f8015084a152c02685570181013601f8015084a152c005901f0a2a2ca42828b1a80971d145954019807e00f40198003015e00640d3814f020e0d340058021009647bc035404b801603f2023c0a918d9010e03f80a900e9010606a80d300ce027a000c0a1000100f60a980008077022c000403382a20002017c059000100b60a58000805700ac13880551cc500ae735805d1fe9009e02685f101bd0096017806e80470ce401a401d803a3a0a00cc6b109da027200ac001011e0164028401381ae114a007c0c7002500060008023004a005400c868b001e03a40754025803200048a68025116e04fc069802b01d649dc234841d009e009a015c001004a04fc0618023114a22f2012c02300820004086810f1976066407540238002008c04280190c7a19240128a1b01a200ec0754025820a0394068817c804700f4000401588da11bc01680d3027d003e01980010186035c09f8a1b08de043402180eb011202fa003c0251929000603f8001001e024400380b50bde019401180410e62186406a832326ae025a003c033009601bc2a58007002a02a46bd8c6d0056361a00ac59700660eac350809b01da2d64023801506360312003c06104c23d2400390c28057026411a8b0a804703bc92e804080030244015802300720002015c00f0b2e006407f8039019e03e403088bd0c2e2d6c0754023815201fc0eb8d88801f024406c81d5015601ec00791e508da075403d80330a9601fc07380eb00de012c6fd8eb7048e00ac01182790505003e06c809103aa02ac03d80330a9603cc000807f00de012c57780af1fc6003c33f8f2e80f7021405a85ef00ca1cc403d8fe88157024406c8117020202d42f7806500821cc430c80ab0075040608b809101e6000403f806f0096047c57740ff8d160062079c09104f602ae055815481b30244019854b01b20304113802081b30244060809101b201fc00b40d981220954019854b00fe03640254091812200ca062c27301e5029e05380d3018903f603f8b1081f71bc401040f98d3a1a2a003c00710a100460038010816f001c05b400583ce001207acc6f000900d601a800481df053400240b181620012070c00703f1037e07d800481430284002404d809a001206ec0070e2e001206dc007086d035e0038f6c819f3cd400240c9800e3df2062cb1d0009030e00392d2817b001c69740b9800e3dec00240b58cd60012057cbd3000902ae003891c814f001c30140a59dce0012051c0071b95027e5b68004813b402c00240979d02001204ac9bf0009024e00383ac81231594002408d8ec20012045c71b0009022638c8004810b1c240024083800e2ba2040c0071609))) (q (ReplayFast.packedGroup 3 0x5c03f80808013001c004800500ee005404380768013020c002c0070de600340008661001200640058623000e00340048039000200bc1378623067201b402283af012a2ce4010801300090026001800f003e00245bf8045015201fc6c54009800e000c00786f30672007c0008661001202a4638401986720024579400f8022001c31186f30002198401c800f0672002464f400f84de00043308623067201b400783af00260252006c007000600043308021023e002c00b800d0d4a02541d792a11056200442f83690da214ac1288c98801b000433080170042047c311800d075e006406683688033000433080210d96) (q (ReplayFast.packedGroup 2 0xc03f807d067200241d780950d4a24047ce800680130014001800100ca001c51f807c800b00043308007000a1bcc0114005800a00043308077013245940034005801601fc0344003801602340068011000a000c004813b00e61414034400d800a000c004801f16fe010a004c009001600043308005000e) (ReplayFast.packedGroup 0 0x16001400080650cc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36512 : (runProg 6 (evenMask 217) (s36512,get4 s36512 0) p36512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h54 h56 h61 h64 h68 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z7182,(R u1 Z4 1)⟩,⟨(R Z784 u12 12),Z4427,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1655,(R (R Z5363 u90 90) u106 106),Z1655,Z1655⟩,⟨Z2576,Z6030,Z2576,Z2576⟩⟩,⟨⟨Z267,Z3750,Z7386,Z267⟩,⟨(R u20 Z973 20),(R Z4591 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1828,(R (R Z5473 u91 91) u107 107),Z1828,Z1828⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6761 u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u1 Z405 1),Z3947,Z7599,(R u1 Z405 1)⟩,⟨(R u7 Z1135 7),(R Z4981 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5610 u106 106),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u57 Z3032 57),(R Z6857 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z647,(R Z4263 u90 90),Z7769,Z647⟩,⟨Z1461,(R (R Z5249 u100 100) u107 107),Z1461,Z1461⟩,⟨Z2339,Z5726,Z2339,Z2339⟩,⟨Z3337,Z6976,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3609,Z7242,(R u65 Z26 65)⟩,⟨Z804,(R Z4483 u100 100),Z804,Z804⟩,⟨(R u65 Z1703 65),(R Z5391 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2612,Z6425,Z2612,Z2612⟩⟩,⟨⟨Z296,Z3784,Z7455,Z296⟩,⟨Z1032,(R Z4635 u117 117),Z1032,Z1032⟩,⟨Z1899,(R Z5497 u91 91),Z1899,Z1899⟩,⟨(R u126 Z2818 126),(R Z6789 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z460,Z4080,Z7636,Z460⟩,⟨(R u71 Z1172 71),(R (R Z5012 u106 106) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5633,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3115,Z6885,Z3115,Z3115⟩⟩,⟨⟨Z682,(R Z4291 u90 90),Z682,Z682⟩,⟨(R u126 Z1530 126),(R Z5271 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2405,(R Z5761 u106 106),Z2405,Z2405⟩,⟨Z3385,Z7026,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7300,(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z4506 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R (R Z5427 u91 91) u117 117),Z1744,Z1744⟩,⟨Z2645,(R Z6719 u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z321 71),Z3828,Z7506,(R u71 Z321 71)⟩,⟨Z1077,Z4685,Z1077,Z1077⟩,⟨Z1968,(R Z5530 u100 100),Z1968,Z1968⟩,⟨(R u57 Z2935 57),(R Z6810 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4115,(R Z7695 u28 28),(R u76 Z573 76)⟩,⟨(R Z1229 u84 84),(R Z5052 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2204,(R (R Z5666 u100 100) u106 106),Z2204,Z2204⟩,⟨(R u126 Z3209 126),Z6902,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z705,(R (R Z4331 u91 91) u106 106),Z705,Z705⟩,⟨(R Z1578 u63 63),Z5305,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2461,(R Z5797 u107 107),Z2461,Z2461⟩,⟨Z3445,(R Z7072 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3710,Z7336,(R u20 Z160 20)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4554 u106 106) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1782,(R (R Z5449 u91 91) u100 100),Z1782,Z1782⟩,⟨Z2666,(R Z6740 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3864,Z7567,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1112,Z4935,Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R (R Z5588 u100 100) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z6832 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,(R Z4218 u107 107),(R Z7737 u28 28),Z609⟩,⟨(R u121 Z1280 121),(R (R Z5218 u91 91) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u12 12),(R Z5688 u100 100),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6937,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4375 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1635,(R (R Z5343 u90 90) u107 107),Z1635,Z1635⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,⟨Z3509,Z7122,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,Z7204,(R u1 Z10 1)⟩,⟨(R u76 Z790 76),Z4447,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1659,(R Z5371 u90 90),Z1659,Z1659⟩,⟨(R Z2585 u54 54),Z6245,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z271,Z3757,Z7409,Z271⟩,⟨(R u20 Z980 20),(R Z4596 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1833,(R (R Z5479 u91 91) u107 107),Z1833,Z1833⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6769 u28 28) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4056,Z7606,(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5615 u106 106),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u121 Z3046 121),(R Z6865 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R (R Z4268 u90 90) u100 100),Z7797,Z652⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5253 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),Z5733,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3352,(R Z6993 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R Z7253 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4487 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,(R Z5397 u90 90),Z1717,Z1717⟩,⟨Z2623,Z6509,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z304 7),Z3791,Z7476,(R u7 Z304 7)⟩,⟨Z1046,Z4650,Z1046,Z1046⟩,⟨(R Z1921 u117 117),(R Z5511 u106 106),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2828 56),(R Z6795 u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4086 u107 107),(R Z7650 u28 28),(R u76 Z467 76)⟩,⟨(R u20 Z1183 20),(R Z5022 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2157 u46 46),(R Z5648 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3120,Z6889,Z3120,Z3120⟩⟩,⟨⟨Z687,(R (R Z4299 u90 90) u117 117),Z687,Z687⟩,⟨(R u126 Z1542 126),(R Z5278 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2423,(R Z5768 u106 106),Z2423,Z2423⟩,⟨Z3412,Z7047,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,Z7308,(R u65 Z68 65)⟩,⟨(R u20 Z866 20),(R Z4520 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1761 u100 100),(R (R Z5433 u91 91) u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2649,(R Z6724 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z326 71),Z3835,Z7516,(R u71 Z326 71)⟩,⟨(R Z1097 u30 30),(R Z4696 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1973 u104 104),(R Z5549 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2940 57),(R Z6815 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4192 u90 90),Z7705,(R u76 Z579 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5200 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2212,(R (R Z5672 u100 100) u107 107),Z2212,Z2212⟩,⟨(R u127 Z3244 127),Z6918,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4339 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1589 127),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2481,(R Z5805 u107 107),Z2481,Z2481⟩,⟨Z3454,Z7080,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3716,Z7346,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4560 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5455 u91 91) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u20 Z2670 20),(R Z6745 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z342 7),Z3874,Z7581,(R u7 Z342 7)⟩,⟨Z1116,(R Z4953 u91 91),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z5592 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6839 u28 28) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z621,Z4226,(R Z7745 u28 28),Z621⟩,⟨(R (R Z1311 u28 28) u30 30),Z5233,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,(R (R Z5694 u100 100) u117 117),Z2295,Z2295⟩,⟨(R u126 Z3303 126),Z6947,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4387 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,(R Z5347 u90 90),Z1640,Z1640⟩,⟨(R u57 Z2522 57),(R Z5858 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3517,(R Z7135 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,Z7220,(R u1 Z16 1)⟩,⟨(R u76 Z796 76),Z4463,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1678 1),(R (R Z5376 u90 90) u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2590,Z6269,Z2590,Z2590⟩⟩,⟨⟨Z287,Z3763,Z7421,Z287⟩,⟨(R u20 Z989 20),(R Z4614 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u40 Z1837 40),(R (R Z5484 u91 91) u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6779 u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4064 u91 91),Z7619,(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),(R Z4995 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2052 40),(R (R Z5621 u107 107) u117 117),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6871 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4275 u90 90) u106 106),Z7813,Z663⟩,⟨Z1484,(R Z5259 u107 107),Z1484,Z1484⟩,⟨(R u126 Z2384 126),Z5741,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,(R Z6998 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z7265,(R u65 Z34 65)⟩,⟨(R u1 Z830 1),(R Z4491 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1724,(R Z5403 u90 90),Z1724,Z1724⟩,⟨Z2634,Z6622,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z310 7),Z3805,(R Z7491 u28 28),(R u7 Z310 7)⟩,⟨Z1054,Z4656,Z1054,Z1054⟩,⟨(R u40 Z1928 40),(R Z5521 u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2868 127),(R Z6800 u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z506,Z4092,Z7671,Z506⟩,⟨(R u20 Z1193 20),Z5031,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2162 u46 46),(R Z5656 u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3201 126),Z6893,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z695,(R Z4307 u90 90),Z695,Z695⟩,⟨Z1554,Z5287,Z1554,Z1554⟩,⟨(R u127 Z2430 127),(R Z5777 u106 106),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3422,(R Z7058 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3677,Z7320,Z88⟩,⟨(R u20 Z877 20),Z4528,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1765,(R (R Z5439 u91 91) u117 117),Z1765,Z1765⟩,⟨Z2657,(R Z6729 u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z330 71),Z3841,(R Z7525 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4704,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,Z5566,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R (R Z6819 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4200,Z7712,(R u76 Z588 76)⟩,⟨(R u57 Z1242 57),(R (R Z5204 u90 90) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R (R (R Z5676 u100 100) u107 107) u117 117),Z2245,Z2245⟩,⟨(R u127 Z3255 127),(R Z6922 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4344 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R (R Z5321 u90 90) u91 91),Z1606,Z1606⟩,⟨Z2490,Z5818,Z2490,Z2490⟩,⟨Z3469,(R Z7097 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3726,(R Z7356 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R Z4570 u106 106),Z943,Z943⟩,⟨(R Z1817 u107 107),(R (R Z5460 u91 91) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u20 Z2675 20),(R Z6751 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z363 71),Z3878,(R Z7588 u28 28),(R u71 Z363 71)⟩,⟨Z1123,(R Z4960 u91 91),Z1123,Z1123⟩,⟨(R u71 Z2023 71),(R Z5598 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6844 u28 28) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z629,Z4235,(R Z7751 u28 28),Z629⟩,⟨Z1358,(R Z5238 u107 107),Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5703 u100 100) u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3321,(R Z6961 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z772,Z4399,Z772,Z772⟩,⟨Z1644,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1644,Z1644⟩,⟨(R u121 Z2541 121),(R (R Z5990 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,Z7146,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7231,(R u65 Z21 65)⟩,⟨Z800,(R (R Z4475 u100 100) u106 106),Z800,Z800⟩,⟨(R u65 Z1695 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2607,Z6405,Z2607,Z2607⟩⟩,⟨⟨Z291,Z3778,Z7438,Z291⟩,⟨(R (R u20 Z996 20) u28 28),Z4623,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1888,(R (R Z5490 u91 91) u117 117),Z1888,Z1888⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6783 u28 28) u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z446,(R Z4074 u100 100),Z7628,Z446⟩,⟨(R u71 Z1165 71),(R Z5000 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z5627,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3105,(R Z6879 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4283 u90 90),Z7828,(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1495 u125 125),Z5266,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2396 u106 106),(R (R Z5754 u106 106) u107 107),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3378,Z7016,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7294,(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z4496 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1731,(R Z5410 u90 90),Z1731,Z1731⟩,⟨Z2640,(R Z6715 u68 68),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z317 7),Z3824,Z7499,(R u7 Z317 7)⟩,⟨(R Z1073 u117 117),Z4667,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1956,(R Z5525 u100 100),Z1956,Z1956⟩,⟨(R u56 Z2885 56),(R Z6806 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z515 u12 12),Z4103,(R Z7690 u28 28),(R Z515 u12 12)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5038 u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2196,(R Z5661 u100 100),Z2196,Z2196⟩,⟨(R u126 Z3205 126),Z6898,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z701,(R (R Z4321 u91 91) u100 100),Z701,Z701⟩,⟨Z1559,Z5293,Z1559,Z1559⟩,⟨(R u127 Z2443 127),(R Z5791 u107 107),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3428,Z7066,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3692,Z7331,(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,(R Z4540 u117 117),Z882,Z882⟩,⟨Z1771,(R (R (R Z5445 u91 91) u100 100) u107 107),Z1771,Z1771⟩,⟨Z2662,(R Z6735 u68 68),Z2662,Z2662⟩⟩,⟨⟨Z334,Z3860,Z7544,Z334⟩,⟨Z1105,(R Z4921 u90 90),Z1105,Z1105⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5575,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2952 121),(R Z6823 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4211,Z7720,(R u76 (R Z596 u68 68) 76)⟩,⟨(R u57 Z1250 57),(R (R Z5212 u91 91) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2253,(R Z5682 u100 100),Z2253,Z2253⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6930,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4362 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5333 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2503,Z5830,Z2503,Z2503⟩,⟨Z3475,Z7105,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z261,Z3737,Z7371,Z261⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4581 u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u40 Z1823 40),(R (R Z5466 u91 91) u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6756 u68 68),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3915 u91 91),(R Z7593 u28 28),(R u1 Z389 1)⟩,⟨Z1127,Z4972,Z1127,Z1127⟩,⟨(R u40 Z2035 40),Z5603,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3018,(R Z6849 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z637,Z4248,(R Z7758 u28 28),Z637⟩,⟨Z1367,(R Z5243 u117 117),Z1367,Z1367⟩,⟨Z2325,(R Z5715 u106 106),Z2325,Z2325⟩,⟨Z3327,Z6970,Z3327,Z3327⟩⟩,⟨⟨(R Z780 u12 12),Z4415,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1651,(R (R Z5357 u90 90) u100 100),Z1651,Z1651⟩,⟨(R Z2556 u117 117),(R Z6006 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3531,Z7173,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,Z7196,(R u1 Z5 1)⟩,⟨(R u76 Z785 76),(R Z4431 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1656,(R (R Z5364 u90 90) u107 107),Z1656,Z1656⟩,⟨(R Z2581 u54 54),Z6038,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z268,Z3753,Z7399,Z268⟩,⟨(R u20 Z974 20),(R Z4592 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u40 Z1829 40),(R (R Z5474 u91 91) u107 107),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6762 u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u65 Z415 65),Z3955,Z7603,(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R Z4982 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2043 40),(R Z5611 u106 106),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u57 Z3033 57),(R Z6859 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z649,(R (R Z4265 u90 90) u100 100),Z7770,Z649⟩,⟨Z1464,(R Z5250 u100 100),Z1464,Z1464⟩,⟨(R Z2342 u125 125),(R Z5728 u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3339,Z6983,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3610,(R Z7249 u28 28),(R u65 Z27 65)⟩,⟨Z808,(R Z4484 u100 100),Z808,Z808⟩,⟨(R u65 Z1704 65),(R Z5392 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6426,Z2613,Z2613⟩⟩,⟨⟨Z297,Z3786,Z7461,Z297⟩,⟨Z1038,(R Z4636 u117 117),Z1038,Z1038⟩,⟨Z1902,(R (R Z5499 u91 91) u117 117),Z1902,Z1902⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6790 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4082 u106 106),Z7637,(R Z461 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5014 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5636,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3117,Z6886,Z3117,Z3117⟩⟩,⟨⟨Z683,(R Z4292 u90 90),Z683,Z683⟩,⟨(R u126 Z1535 126),(R (R Z5273 u106 106) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2406,(R Z5762 u106 106),Z2406,Z2406⟩,⟨Z3386,Z7032,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7301,(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z4507 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R Z5429 u91 91),Z1757,Z1757⟩,⟨Z2646,(R Z6720 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z322 71),Z3829,(R Z7512 u28 28),(R u71 Z322 71)⟩,⟨Z1079,Z4687,Z1079,Z1079⟩,⟨Z1969,Z5535,Z1969,Z1969⟩,⟨(R u57 Z2936 57),(R Z6811 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4116,(R Z7696 u28 28),(R u76 Z575 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5195 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2207,(R (R Z5667 u100 100) u106 106),Z2207,Z2207⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6905,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4332 u91 91) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1579 u63 63),(R Z5308 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u40 Z2463 40),(R (R Z5798 u107 107) u117 117),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3446,Z7073,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3712,Z7337,(R Z163 u12 12)⟩,⟨(R Z913 u84 84),(R (R Z4555 u106 106) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1787,(R (R (R Z5450 u91 91) u100 100) u117 117),Z1787,Z1787⟩,⟨(R u56 Z2667 56),(R Z6741 u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z339 7),Z3866,(R Z7568 u28 28),(R u7 Z339 7)⟩,⟨Z1113,(R (R Z4940 u90 90) u100 100),Z1113,Z1113⟩,⟨(R u7 Z1996 7),(R (R Z5589 u100 100) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R Z6833 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z615,(R Z4220 u107 107),(R Z7739 u28 28),Z615⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5220 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2267 u12 12),(R (R Z5689 u100 100) u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6939,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4376 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,(R Z5344 u90 90),Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z5845,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3510,(R Z7130 u28 28),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z7209,(R u1 Z12 1)⟩,⟨(R u76 Z791 76),Z4451,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2586 u54 54),Z6246,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z272,Z3759,(R Z7413 u28 28),Z272⟩,⟨(R u20 Z982 20),(R Z4602 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1834,(R Z5481 u91 91),Z1834,Z1834⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6772 u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4059 u90 90),Z7612,(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),(R (R Z4992 u100 100) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2048 40),(R Z5617 u107 107),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6866 u68 68),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z653,(R Z4271 u90 90),Z7799,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5254 u100 100) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),(R Z5734 u117 117),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3353,(R Z6994 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R Z7254 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z821 1),(R Z4488 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1718,(R Z5398 u90 90),Z1718,Z1718⟩,⟨Z2629,Z6525,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),Z3792,Z7478,(R u7 Z305 7)⟩,⟨Z1047,Z4651,Z1047,Z1047⟩,⟨(R Z1923 u117 117),(R Z5512 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2829 56),(R (R Z6796 u28 28) u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4087 u107 107),Z7654,(R u76 Z477 76)⟩,⟨(R u20 Z1187 20),(R (R Z5025 u107 107) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2159 u46 46),(R (R Z5653 u100 100) u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3121,Z6890,Z3121,Z3121⟩⟩,⟨⟨Z689,(R (R Z4300 u90 90) u117 117),Z689,Z689⟩,⟨(R u126 Z1546 126),(R Z5279 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2425 u63 63),(R Z5769 u106 106),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3413,Z7054,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,Z7309,(R u65 Z69 65)⟩,⟨Z869,Z4523,Z869,Z869⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5434 u91 91) u107 107),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2651,(R Z6725 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z327 71),Z3837,Z7518,(R u71 Z327 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4701,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1974 u104 104),(R Z5552 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2941 57),(R Z6816 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4194 u91 91),Z7706,(R u76 Z582 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5201 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2242,(R (R Z5673 u100 100) u107 107),Z2242,Z2242⟩,⟨(R u127 Z3246 127),Z6919,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4340 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1594 127),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2484,(R (R Z5807 u107 107) u117 117),Z2484,Z2484⟩,⟨Z3455,Z7088,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3718,Z7347,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z919 20),(R Z4562 u106 106),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1814 u100 100),(R Z5456 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u56 Z2671 56),(R Z6746 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3875,Z7582,(R u40 (R u7 Z343 7) 40)⟩,⟨Z1118,(R (R Z4954 u91 91) u100 100),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R Z5593 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2965,(R (R Z6840 u28 28) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z623,Z4227,(R Z7747 u28 28),Z623⟩,⟨(R Z1312 u28 28),(R Z5235 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,(R Z5696 u100 100),Z2310,Z2310⟩,⟨(R u126 Z3306 126),Z6950,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z758,(R Z4388 u107 107),Z758,Z758⟩,⟨Z1641,(R (R Z5348 u90 90) u117 117),Z1641,Z1641⟩,⟨(R u57 Z2524 57),(R Z5864 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,(R Z7136 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7221,(R u1 Z18 1)⟩,⟨(R u76 Z797 76),(R Z4470 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1689 65),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z6270,Z2598,Z2598⟩⟩,⟨⟨Z288,Z3764,Z7422,Z288⟩,⟨(R (R u20 Z991 20) u28 28),(R Z4615 u107 107),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1871,(R Z5486 u91 91),Z1871,Z1871⟩,⟨Z2735,(R Z6780 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z431 65),Z4067,Z7620,(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),(R Z4996 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z5623 u107 107),Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6872 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4276 u90 90) u106 106),Z7817,(R (R Z675 u30 30) u46 46)⟩,⟨Z1485,Z5260,Z1485,Z1485⟩,⟨(R u126 Z2388 126),Z5745,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z7003,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,Z7274,(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z4492 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R (R Z5404 u90 90) u117 117),Z1726,Z1726⟩,⟨Z2635,Z6646,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z312 7),Z3806,Z7494,(R u7 Z312 7)⟩,⟨Z1060,(R Z4659 u117 117),Z1060,Z1060⟩,⟨(R u40 Z1937 40),(R (R Z5522 u100 100) u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z2869 127),(R Z6802 u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z509,Z4094,Z7674,Z509⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5034,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2191,(R Z5657 u100 100),Z2191,Z2191⟩,⟨(R u126 Z3202 126),Z6894,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z696,(R Z4308 u90 90),Z696,Z696⟩,⟨Z1555,(R Z5288 u117 117),Z1555,Z1555⟩,⟨(R u127 Z2435 127),(R Z5781 u106 106),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3424,Z7059,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R Z7322 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z878 20),Z4531,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1766,(R Z5441 u91 91),Z1766,Z1766⟩,⟨Z2658,(R Z6731 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),Z3854,(R Z7529 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4714 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5567,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6820 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z591 76),Z4203,Z7714,(R u76 Z591 76)⟩,⟨(R u57 Z1244 57),(R Z5206 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2247,(R (R Z5678 u100 100) u107 107),Z2247,Z2247⟩,⟨(R u127 Z3256 127),Z6923,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4352 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1614,Z1614⟩,⟨Z2499,Z5821,Z2499,Z2499⟩,⟨Z3470,Z7100,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3729,(R Z7359 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z956,(R Z4571 u106 106),Z956,Z956⟩,⟨(R u40 Z1819 40),(R Z5462 u91 91),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u20 Z2676 20),(R Z6752 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z368 71),Z3879,(R Z7589 u28 28),(R u71 Z368 71)⟩,⟨Z1124,(R (R Z4962 u91 91) u117 117),Z1124,Z1124⟩,⟨(R Z2024 u104 104),(R Z5599 u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6845 u28 28) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z631,(R Z4239 u117 117),(R Z7752 u28 28),Z631⟩,⟨Z1361,Z5239,Z1361,Z1361⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5709 u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,Z6964,Z3323,Z3323⟩⟩,⟨⟨Z774,Z4400,Z774,Z774⟩,⟨Z1646,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1646,Z1646⟩,⟨(R u121 Z2542 121),(R Z6001 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3527,Z7154,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7232,(R u65 Z22 65)⟩,⟨(R u76 Z801 76),(R (R Z4476 u100 100) u106 106),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1698 65),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z6409 u28 28),Z2608,Z2608⟩⟩,⟨⟨Z293,Z3780,(R Z7445 u28 28),Z293⟩,⟨Z1023,Z4624,Z1023,Z1023⟩,⟨Z1893,(R Z5492 u91 91),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6785 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z450,(R Z4075 u100 100),Z7630,Z450⟩,⟨(R u71 Z1167 71),(R Z5003 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),(R Z5628 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3106,(R Z6880 u68 68),Z3106,Z3106⟩⟩,⟨⟨Z679,(R Z4284 u90 90),Z7832,Z679⟩,⟨(R Z1496 u125 125),(R (R Z5268 u106 106) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,(R (R Z5755 u106 106) u107 107),Z2401,Z2401⟩,⟨Z3380,Z7018,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z7295,(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R (R Z4499 u100 100) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,(R (R Z5413 u90 90) u117 117),Z1732,Z1732⟩,⟨Z2642,(R Z6716 u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z318 71),Z3825,Z7500,(R u71 Z318 71)⟩,⟨(R Z1074 u117 117),Z4668,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1957,(R Z5526 u100 100),Z1957,Z1957⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6807 u68 68),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4108 u117 117),(R Z7691 u28 28),(R Z518 u12 12)⟩,⟨(R u56 Z1202 56),Z5040,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2197,(R (R (R Z5663 u100 100) u106 106) u107 107),Z2197,Z2197⟩,⟨(R u126 Z3206 126),Z6899,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z702,(R (R Z4322 u91 91) u100 100),Z702,Z702⟩,⟨Z1564,(R Z5294 u117 117),Z1564,Z1564⟩,⟨(R Z2449 u107 107),(R (R Z5792 u107 107) u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3430,Z7068,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,Z7332,(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z4545,Z897,Z897⟩,⟨Z1773,(R (R Z5446 u91 91) u100 100),Z1773,Z1773⟩,⟨Z2663,(R Z6737 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z335 7),Z3861,Z7548,(R u7 Z335 7)⟩,⟨Z1106,(R Z4925 u100 100),Z1106,Z1106⟩,⟨(R u7 Z1990 7),Z5579,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z6827 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4212,Z7721,(R u76 (R Z597 u68 68) 76)⟩,⟨(R u57 Z1253 57),(R (R Z5213 u91 91) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2254,(R (R Z5683 u100 100) u117 117),Z2254,Z2254⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6932,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4363 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5338 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u104 104),(R Z5833 u117 117),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3501,Z7106,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z262,Z3738,Z7377,Z262⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4582 u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u40 Z1824 40),(R (R Z5467 u91 91) u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u20 Z2681 20),(R Z6757 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3927 u100 100),(R Z7594 u28 28),(R u1 Z392 1)⟩,⟨Z1128,Z4973,Z1128,Z1128⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5606,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u57 Z3020 57),(R Z6850 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z641,(R (R Z4255 u90 90) u91 91),(R Z7763 u28 28),Z641⟩,⟨(R u76 Z1439 76),Z5245,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2332,(R Z5718 u107 107),Z2332,Z2332⟩,⟨Z3328,(R Z6972 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z781 u12 12),Z4416,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1652,(R (R Z5358 u90 90) u100 100),Z1652,Z1652⟩,⟨Z2560,(R Z6014 u68 68),Z2560,Z2560⟩,⟨Z3533,Z7174,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,Z7202,(R u1 Z6 1)⟩,⟨Z787,(R Z4435 u107 107),Z787,Z787⟩,⟨Z1657,(R Z5366 u90 90),Z1657,Z1657⟩,⟨(R Z2582 u54 54),Z6074,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z269,Z3754,Z7404,Z269⟩,⟨(R u20 Z976 20),(R Z4594 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u40 Z1830 40),(R (R Z5475 u91 91) u107 107),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2694,(R Z6764 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z418 65),Z3967,Z7604,(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z4984,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5612 u106 106),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u57 Z3034 57),(R Z6861 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z650,(R (R Z4266 u90 90) u100 100),Z7780,Z650⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5251 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),Z5730,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3341,Z6985,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,(R Z7250 u28 28),(R u65 Z28 65)⟩,⟨Z811,(R Z4485 u100 100),Z811,Z811⟩,⟨Z1712,(R (R Z5393 u90 90) u117 117),Z1712,Z1712⟩,⟨Z2619,Z6445,Z2619,Z2619⟩⟩,⟨⟨Z298,Z3787,Z7466,Z298⟩,⟨Z1041,Z4643,Z1041,Z1041⟩,⟨Z1919,(R Z5501 u91 91),Z1919,Z1919⟩,⟨Z2825,(R Z6791 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R Z462 u12 12),(R Z4083 u106 106),(R Z7646 u28 28),(R Z462 u12 12)⟩,⟨(R u71 Z1175 71),(R Z5019 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z5641,Z2145,Z2145⟩,⟨Z3118,Z6887,Z3118,Z3118⟩⟩,⟨⟨Z685,(R Z4295 u90 90),Z685,Z685⟩,⟨(R u126 Z1536 126),(R Z5275 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2408,(R Z5763 u106 106),Z2408,Z2408⟩,⟨Z3388,Z7037,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,Z7305,(R u65 Z66 65)⟩,⟨Z859,(R Z4508 u100 100),Z859,Z859⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5431 u91 91) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2647,(R (R Z6721 u28 28) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z324 71),Z3830,Z7513,(R u71 Z324 71)⟩,⟨Z1082,Z4688,Z1082,Z1082⟩,⟨(R Z1971 u104 104),Z5540,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2937 57),(R Z6812 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4190 u90 90),Z7698,(R u76 Z576 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5196 u90 90) u100 100),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2209,(R (R (R Z5668 u100 100) u106 106) u117 117),Z2209,Z2209⟩,⟨(R u127 Z3242 127),Z6910,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4335 u91 91) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1583 127),(R (R (R Z5315 u90 90) u91 91) u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u40 Z2472 40),(R Z5800 u107 107),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3447,Z7075,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z194,Z3713,Z7340,Z194⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4556 u106 106) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,(R (R Z5452 u91 91) u100 100),Z1788,Z1788⟩,⟨Z2668,(R Z6742 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),Z3868,Z7572,(R u7 Z340 7)⟩,⟨Z1114,(R Z4946 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5590 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6835 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z618,Z4223,(R Z7741 u28 28),Z618⟩,⟨Z1296,(R Z5223 u100 100),Z1296,Z1296⟩,⟨(R u76 Z2287 76),(R Z5691 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6940,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4379,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,(R Z5345 u90 90),Z1638,Z1638⟩,⟨(R u57 Z2512 57),(R Z5848 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,(R Z7131 u28 28),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,Z7216,(R u1 Z13 1)⟩,⟨Z794,(R Z4455 u117 117),Z794,Z794⟩,⟨(R u1 Z1666 1),(R (R Z5374 u90 90) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2587,(R Z6254 u28 28),Z2587,Z2587⟩⟩,⟨⟨Z284,Z3760,Z7416,Z284⟩,⟨(R u20 Z983 20),(R Z4603 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u40 Z1835 40),(R Z5482 u91 91),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6773 u68 68),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4060 u90 90),Z7614,(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),(R (R Z4993 u100 100) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5618 u107 107),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3071,(R Z6867 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z654,(R Z4272 u90 90),Z7801,Z654⟩,⟨Z1475,(R Z5256 u100 100),Z1475,Z1475⟩,⟨(R u126 Z2377 126),Z5736,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,(R Z6995 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R Z7255 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R Z4489 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,(R (R Z5399 u90 90) u117 117),Z1720,Z1720⟩,⟨Z2632,Z6578,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),Z3801,Z7489,(R u7 Z308 7)⟩,⟨Z1049,Z4654,Z1049,Z1049⟩,⟨Z1924,Z5514,Z1924,Z1924⟩,⟨(R u56 Z2832 56),(R Z6798 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4088 u107 107),Z7661,(R (R Z491 u90 90) u106 106)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5027 u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2160,(R (R Z5654 u100 100) u107 107),Z2160,Z2160⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6891 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z692,(R Z4305 u90 90),Z692,Z692⟩,⟨(R Z1547 u90 90),(R Z5283 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2426 u63 63),(R (R Z5770 u106 106) u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3415,Z7055,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,Z7314,(R u65 Z70 65)⟩,⟨Z873,Z4524,Z873,Z873⟩,⟨(R Z1763 u106 106),(R Z5435 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2652,(R Z6727 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z328 71),Z3839,Z7520,(R u71 Z328 71)⟩,⟨(R Z1099 u54 54),Z4702,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1975,(R Z5557 u107 107),Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z6817 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4196 u91 91),Z7708,(R u76 Z584 76)⟩,⟨Z1235,(R Z5202 u90 90),Z1235,Z1235⟩,⟨Z2243,(R (R Z5674 u100 100) u107 107),Z2243,Z2243⟩,⟨(R u127 Z3247 127),Z6920,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4342 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1595 127),(R (R Z5319 u90 90) u91 91),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2486,(R Z5809 u107 107),Z2486,Z2486⟩,⟨Z3456,Z7089,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3719,(R Z7354 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z922 20),(R Z4564 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5457 u91 91),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u56 Z2672 56),(R Z6747 u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3876,Z7584,(R u40 (R u7 Z344 7) 40)⟩,⟨Z1119,(R Z4958 u91 91),Z1119,Z1119⟩,⟨(R u71 Z2021 71),(R (R Z5594 u100 100) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6841 u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z625,Z4228,(R Z7748 u28 28),Z625⟩,⟨(R (R Z1314 u28 28) u30 30),Z5236,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5698 u100 100) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3317,Z6952,Z3317,Z3317⟩⟩,⟨⟨Z761,Z4391,Z761,Z761⟩,⟨Z1642,(R Z5350 u90 90),Z1642,Z1642⟩,⟨(R u57 Z2525 57),(R Z5958 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3521,Z7139,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z7225,(R u65 Z19 65)⟩,⟨Z798,(R (R Z4473 u100 100) u106 106),Z798,Z798⟩,⟨(R u65 Z1692 65),(R (R Z5380 u90 90) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,Z6278,Z2599,Z2599⟩⟩,⟨⟨Z289,Z3775,(R Z7424 u28 28),Z289⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4616 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1879,(R Z5488 u91 91),Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6781 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z4068,Z7621,Z436⟩,⟨(R u71 Z1161 71),(R Z4997 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z5625,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6873 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4279 u90 90) u107 107),Z7821,(R (R Z676 u30 30) u46 46)⟩,⟨Z1487,Z5261,Z1487,Z1487⟩,⟨(R u126 Z2390 126),(R Z5748 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z7009,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z7276,(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z4494 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z5406 u90 90),Z1729,Z1729⟩,⟨Z2637,Z6666,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z314 7),Z3809,Z7495,(R u7 Z314 7)⟩,⟨Z1070,(R Z4660 u117 117),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5523 u100 100) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6804 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z512,Z4095,Z7676,Z512⟩,⟨Z1196,Z5036,Z1196,Z1196⟩,⟨Z2193,(R Z5658 u100 100),Z2193,Z2193⟩,⟨(R u126 Z3203 126),Z6895,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z699,(R Z4316 u91 91),Z699,Z699⟩,⟨Z1556,Z5290,Z1556,Z1556⟩,⟨(R u127 Z2437 127),(R (R Z5784 u106 106) u117 117),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3425,Z7061,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,Z7325,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z879 20),Z4535,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1767,(R (R Z5443 u91 91) u100 100),Z1767,Z1767⟩,⟨Z2660,(R Z6732 u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z332 71),Z3858,Z7532,(R u71 Z332 71)⟩,⟨Z1103,(R Z4715 u117 117),Z1103,Z1103⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5568 u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2949 121),(R Z6821 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4206 u100 100),Z7716,(R u76 (R Z593 u68 68) 76)⟩,⟨(R u57 Z1245 57),(R Z5209 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2248,(R Z5680 u100 100),Z2248,Z2248⟩,⟨(R u127 Z3257 127),Z6925,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4354 u91 91) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5325 u90 90) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u104 104),(R Z5824 u117 117),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3471,Z7101,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3733,Z7364,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4575 u106 106) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1820,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1820,Z1820⟩,⟨(R u56 Z2677 56),(R Z6753 u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z3881,(R Z7590 u28 28),(R (R Z386 u68 68) u104 104)⟩,⟨Z1125,(R Z4964 u91 91),Z1125,Z1125⟩,⟨(R u40 Z2031 40),Z5601,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6846 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z632,Z4245,(R Z7753 u28 28),Z632⟩,⟨(R Z1363 u28 28),Z5240,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2322,(R Z5710 u106 106),Z2322,Z2322⟩,⟨Z3325,Z6965,Z3325,Z3325⟩⟩,⟨⟨Z778,Z4403,Z778,Z778⟩,⟨Z1649,(R (R Z5355 u90 90) u100 100),Z1649,Z1649⟩,⟨(R u121 Z2547 121),(R Z6002 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z7156,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,(R Z7238 u28 28),(R u65 Z23 65)⟩,⟨(R u76 Z802 76),(R (R Z4478 u100 100) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1700 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,(R Z6410 u28 28),Z2610,Z2610⟩⟩,⟨⟨Z294,Z3782,(R Z7446 u28 28),Z294⟩,⟨Z1025,Z4627,Z1025,Z1025⟩,⟨Z1894,(R Z5494 u91 91),Z1894,Z1894⟩,⟨(R u126 Z2815 126),(R Z6786 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z457,(R Z4076 u100 100),Z7632,Z457⟩,⟨(R u71 Z1169 71),Z5005,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),Z5630,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3107,(R Z6883 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z680,(R Z4286 u90 90),Z7842,Z680⟩,⟨(R Z1497 u125 125),(R Z5269 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2402,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2402,Z2402⟩,⟨Z3382,Z7020,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z7297 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R (R Z4500 u100 100) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R (R Z5419 u91 91) u100 100),Z1734,Z1734⟩,⟨Z2643,(R Z6717 u68 68),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z319 71),Z3826,Z7501,(R u71 Z319 71)⟩,⟨(R Z1075 u117 117),Z4675,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1959,(R Z5527 u100 100),Z1959,Z1959⟩,⟨(R u56 (R u40 Z2897 40) 56),(R (R Z6808 u28 28) u68 68),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨Z519,Z4113,(R Z7693 u28 28),Z519⟩,⟨Z1210,Z5045,Z1210,Z1210⟩,⟨Z2198,(R (R Z5664 u100 100) u106 106),Z2198,Z2198⟩,⟨(R u126 Z3207 126),Z6900,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z703,(R (R Z4323 u91 91) u100 100),Z703,Z703⟩,⟨Z1565,Z5296,Z1565,Z1565⟩,⟨Z2454,(R Z5794 u107 107),Z2454,Z2454⟩,⟨Z3441,Z7069,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R Z7333 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z4547,Z909,Z909⟩,⟨Z1777,(R (R Z5447 u91 91) u100 100),Z1777,Z1777⟩,⟨Z2664,(R (R Z6738 u28 28) u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z336 7),Z3862,Z7550,(R u7 Z336 7)⟩,⟨Z1108,Z4930,Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z5582 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4215 u106 106),Z7722,(R u76 (R Z598 u68 68) 76)⟩,⟨(R u57 Z1254 57),(R Z5214 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2256,(R Z5685 u100 100),Z2256,Z2256⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6933,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4364 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1633,(R (R Z5340 u90 90) u100 100),Z1633,Z1633⟩,⟨(R Z2505 u104 104),Z5838,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3503,Z7112,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z264,Z3739,Z7379,Z264⟩,⟨(R Z969 u91 91),(R Z4583 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 Z1825 40),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u20 Z2682 20),(R Z6758 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u1 Z395 1),Z3931,(R Z7595 u28 28),(R u1 Z395 1)⟩,⟨Z1129,Z4977,Z1129,Z1129⟩,⟨(R u56 (R u40 Z2038 40) 56),(R (R Z5608 u106 106) u107 107),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u57 Z3021 57),(R Z6852 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z644,(R (R Z4256 u90 90) u91 91),(R Z7766 u28 28),Z644⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5247 u100 100),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2334,(R Z5723 u107 107),Z2334,Z2334⟩,⟨Z3333,Z6973,Z3333,Z3333⟩⟩,⟨⟨Z782,(R Z4422 u100 100),Z782,Z782⟩,⟨Z1653,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1653,Z1653⟩,⟨Z2563,(R Z6022 u68 68),Z2563,Z2563⟩,⟨Z3534,Z7176,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,Z7203,(R u1 Z7 1)⟩,⟨Z788,Z4442,Z788,Z788⟩,⟨Z1658,(R Z5367 u90 90),Z1658,Z1658⟩,⟨Z2584,Z6206,Z2584,Z2584⟩⟩,⟨⟨Z270,Z3756,Z7405,Z270⟩,⟨(R u20 Z977 20),(R Z4595 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u40 Z1831 40),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6766 u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4055,Z7605,(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z4985,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R (R Z5613 u106 106) u117 117),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6863 u68 68),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z651,(R (R Z4267 u90 90) u100 100),Z7785,Z651⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5252 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z5732,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3351,Z6986,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7251 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4486 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,(R Z5395 u90 90),Z1714,Z1714⟩,⟨Z2620,Z6470,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z302 7),Z3789,Z7472,(R u7 Z302 7)⟩,⟨Z1044,Z4644,Z1044,Z1044⟩,⟨(R Z1920 u117 117),(R (R Z5504 u91 91) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2826 56),(R Z6793 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4084 u106 106),(R Z7649 u28 28),(R Z464 u12 12)⟩,⟨Z1182,(R Z5021 u107 107),Z1182,Z1182⟩,⟨Z2151,Z5645,Z2151,Z2151⟩,⟨Z3119,Z6888,Z3119,Z3119⟩⟩,⟨⟨Z686,(R Z4296 u90 90),Z686,Z686⟩,⟨(R u126 Z1541 126),(R Z5277 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2412,(R Z5766 u106 106),Z2412,Z2412⟩,⟨Z3390,Z7038,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7307,(R u65 Z67 65)⟩,⟨Z864,(R Z4516 u106 106),Z864,Z864⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5432 u91 91),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2648,(R Z6723 u68 68),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z325 71),Z3833,Z7515,(R u71 Z325 71)⟩,⟨Z1088,(R Z4695 u117 117),Z1088,Z1088⟩,⟨(R Z1972 u104 104),(R Z5544 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2939 57),(R Z6814 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4191 u90 90),Z7699,(R u76 Z578 76)⟩,⟨(R Z1232 u120 120),(R (R Z5198 u90 90) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2210,(R (R Z5670 u100 100) u106 106),Z2210,Z2210⟩,⟨(R u127 Z3243 127),Z6911,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4336 u91 91) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1588 127),(R (R Z5316 u90 90) u91 91),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5802 u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3451,Z7076,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3715,Z7342,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z915 u90 90),(R Z4559 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1790,(R (R Z5454 u91 91) u106 106),Z1790,Z1790⟩,⟨Z2669,(R Z6744 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3873,(R Z7578 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1115,(R Z4950 u90 90),Z1115,Z1115⟩,⟨(R u71 Z2016 71),(R Z5591 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R Z6837 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z620,Z4224,(R Z7742 u28 28),Z620⟩,⟨(R (R Z1310 u28 28) u30 30),Z5228,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z5693 u100 100),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨(R u126 Z3302 126),Z6944,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4383 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1639,(R Z5346 u90 90),Z1639,Z1639⟩,⟨(R u57 Z2518 57),Z5855,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,(R Z7133 u28 28),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R Z7217 u28 28),(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z4462,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1672 1),(R (R Z5375 u90 90) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,Z6266,Z2589,Z2589⟩⟩,⟨⟨Z285,Z3762,Z7417,Z285⟩,⟨(R u20 Z986 20),(R (R Z4608 u107 107) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u40 Z1836 40),(R Z5483 u91 91),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6775 u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4063 u91 91),Z7616,(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),(R Z4994 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z5619 u107 107),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R Z3092 u64 64),(R Z6870 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z657,(R (R Z4274 u90 90) u106 106),Z7806,Z657⟩,⟨Z1476,(R Z5258 u106 106),Z1476,Z1476⟩,⟨(R u126 Z2382 126),(R Z5739 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,(R Z6997 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3617,Z7259,(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R Z4490 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1723,(R Z5401 u90 90),Z1723,Z1723⟩,⟨Z2633,Z6602,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z309 7),Z3803,Z7490,(R u7 Z309 7)⟩,⟨Z1051,Z4655,Z1051,Z1051⟩,⟨(R u40 Z1925 40),Z5519,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2851 u63 63),(R Z6799 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z493,Z4091,Z7665,Z493⟩,⟨(R u56 Z1191 56),Z5029,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2161 u46 46),(R Z5655 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3200 126),Z6892,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z693,(R Z4306 u90 90),Z693,Z693⟩,⟨Z1553,Z5285,Z1553,Z1553⟩,⟨Z2429,(R Z5772 u106 106),Z2429,Z2429⟩,⟨Z3417,Z7056,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,Z7318,(R u65 Z71 65)⟩,⟨(R u20 Z875 20),Z4526,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5436 u91 91),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2656,(R Z6728 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z3840,(R Z7524 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4703,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1976 u104 104),Z5564,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2946 57),(R Z6818 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4199,Z7710,(R u76 Z585 76)⟩,⟨(R u57 Z1239 57),(R Z5203 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2244,(R (R Z5675 u100 100) u107 107),Z2244,Z2244⟩,⟨(R u127 Z3254 127),Z6921,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4343 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u91 91),(R (R Z5320 u90 90) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2487,(R (R Z5812 u107 107) u117 117),Z2487,Z2487⟩,⟨Z3458,Z7096,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3722,(R Z7355 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z926 20),(R Z4567 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5458 u91 91),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6750 u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u71 Z362 71),Z3877,Z7586,(R u71 Z362 71)⟩,⟨Z1121,(R Z4959 u91 91),Z1121,Z1121⟩,⟨(R u71 Z2022 71),(R Z5596 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6842 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z628,Z4231,(R Z7750 u28 28),Z628⟩,⟨Z1355,(R Z5237 u106 106),Z1355,Z1355⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5700 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,Z6959,Z3319,Z3319⟩⟩,⟨⟨Z768,Z4396,Z768,Z768⟩,⟨Z1643,(R (R Z5352 u90 90) u100 100),Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z5961 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,Z7145,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R Z7228 u28 28),(R u65 Z20 65)⟩,⟨Z799,(R (R Z4474 u100 100) u106 106),Z799,Z799⟩,⟨(R u65 Z1694 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6281,Z2602,Z2602⟩⟩,⟨⟨Z290,Z3776,Z7428,Z290⟩,⟨(R (R u20 Z995 20) u28 28),Z4622,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1885,(R Z5489 u91 91),Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6782 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z440,Z4071,Z7622,Z440⟩,⟨(R u71 Z1163 71),(R (R Z4998 u100 100) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z5626,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3102,(R Z6878 u68 68),Z3102,Z3102⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4281 u90 90),Z7822,(R (R Z677 u30 30) u46 46)⟩,⟨Z1490,Z5262,Z1490,Z1490⟩,⟨(R u126 Z2394 126),(R (R Z5753 u106 106) u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3376,Z7014,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,Z7293,(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z4495 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1730,(R (R Z5408 u90 90) u117 117),Z1730,Z1730⟩,⟨Z2638,(R Z6713 u68 68),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z316 7),Z3823,Z7497,(R u7 Z316 7)⟩,⟨(R Z1072 u117 117),Z4666,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1955,(R Z5524 u100 100),Z1955,Z1955⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6805 u68 68),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R Z514 u12 12),Z4096,(R Z7688 u28 28),(R Z514 u12 12)⟩,⟨(R u56 Z1197 56),Z5037,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2194,(R (R Z5659 u100 100) u117 117),Z2194,Z2194⟩,⟨(R u126 Z3204 126),Z6897,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z700,(R Z4319 u91 91),Z700,Z700⟩,⟨Z1558,Z5292,Z1558,Z1558⟩,⟨(R u127 Z2441 127),(R Z5789 u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3427,Z7062,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,Z7326,(R u7 (R u1 Z100 1) 7)⟩,⟨Z881,(R Z4539 u117 117),Z881,Z881⟩,⟨Z1770,(R (R (R Z5444 u91 91) u100 100) u106 106),Z1770,Z1770⟩,⟨Z2661,(R Z6733 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z333 71),Z3859,Z7533,(R u71 Z333 71)⟩,⟨Z1104,(R Z4716 u117 117),Z1104,Z1104⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5570,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2951 121),(R Z6822 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4208 u100 100),Z7719,(R u76 (R Z594 u68 68) 76)⟩,⟨(R u57 Z1248 57),(R (R Z5210 u91 91) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R Z5681 u100 100),Z2250,Z2250⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6926,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4356 u91 91) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5328 u90 90) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u104 104),Z5826,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3472,Z7103,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z247,Z3735,Z7370,Z247⟩,⟨(R Z966 u84 84),(R (R Z4576 u106 106) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,(R (R Z5465 u91 91) u106 106),Z1822,Z1822⟩,⟨(R u56 Z2678 56),(R (R Z6754 u28 28) u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z387,(R Z3914 u91 91),(R Z7591 u28 28),Z387⟩,⟨Z1126,(R Z4967 u100 100),Z1126,Z1126⟩,⟨(R u40 Z2032 40),Z5602,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6847 u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z635,Z4247,(R Z7757 u28 28),Z635⟩,⟨(R Z1365 u28 28),Z5241,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2323,(R Z5711 u106 106),Z2323,Z2323⟩,⟨Z3326,Z6969,Z3326,Z3326⟩⟩,⟨⟨(R Z779 u12 12),(R Z4408 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1650,(R (R Z5356 u90 90) u100 100),Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R Z6005 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z7162,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3608,Z7241,(R u65 Z25 65)⟩,⟨(R u76 Z803 76),(R (R Z4480 u100 100) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1701 65),(R Z5390 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z6422,Z2611,Z2611⟩⟩,⟨⟨Z295,Z3783,(R Z7447 u28 28),Z295⟩,⟨Z1028,Z4631,Z1028,Z1028⟩,⟨Z1897,(R (R Z5495 u91 91) u117 117),Z1897,Z1897⟩,⟨(R u126 Z2816 126),(R Z6787 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z459,Z4079,(R Z7633 u28 28),Z459⟩,⟨(R u71 Z1171 71),Z5010,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5632,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3114,Z6884,Z3114,Z3114⟩⟩,⟨⟨Z681,(R Z4288 u90 90),Z681,Z681⟩,⟨(R Z1498 u125 125),(R Z5270 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2403,(R (R Z5759 u106 106) u107 107),Z2403,Z2403⟩,⟨Z3384,Z7024,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7298,(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R Z4505 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,(R Z5424 u91 91),Z1735,Z1735⟩,⟨Z2644,(R Z6718 u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z320 71),Z3827,Z7503,(R u71 Z320 71)⟩,⟨Z1076,(R Z4679 u117 117),Z1076,Z1076⟩,⟨Z1960,(R (R Z5528 u100 100) u117 117),Z1960,Z1960⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6809 u68 68),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4114,(R Z7694 u28 28),(R (R Z545 u91 91) u107 107)⟩,⟨Z1222,Z5049,Z1222,Z1222⟩,⟨Z2200,(R (R Z5665 u100 100) u106 106),Z2200,Z2200⟩,⟨(R u126 Z3208 126),Z6901,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z704,(R Z4328 u91 91),Z704,Z704⟩,⟨(R Z1577 u63 63),Z5301,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u40 Z2459 40),(R Z5796 u107 107),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3443,Z7070,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,Z7334,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z4548,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1779,(R (R Z5448 u91 91) u100 100),Z1779,Z1779⟩,⟨Z2665,(R Z6739 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),Z3863,Z7566,(R u7 Z337 7)⟩,⟨Z1110,Z4931,Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z5587 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z6831 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R Z4216 u106 106),(R Z7735 u28 28),Z599⟩,⟨(R u121 Z1279 121),(R Z5215 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,(R Z5687 u100 100),Z2259,Z2259⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6934,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4374 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1634,(R (R Z5342 u90 90) u106 106),Z1634,Z1634⟩,⟨(R Z2506 u104 104),(R Z5839 u117 117),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3505,(R Z7118 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z265,Z3741,Z7384,Z265⟩,⟨(R u20 Z971 20),(R Z4584 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1827,(R (R Z5471 u91 91) u106 106),Z1827,Z1827⟩,⟨(R u56 Z2683 56),(R Z6760 u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3939 u107 107),(R Z7596 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R Z4979 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2041 40),(R Z5609 u106 106),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z3022 57),(R Z6856 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z646,(R Z4260 u90 90),(R Z7768 u28 28),Z646⟩,⟨Z1447,(R (R Z5248 u100 100) u106 106),Z1447,Z1447⟩,⟨Z2336,Z5725,Z2336,Z2336⟩,⟨Z3335,Z6974,Z3335,Z3335⟩⟩,⟨⟨(R Z783 u12 12),(R Z4423 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1654,(R (R Z5361 u90 90) u100 100),Z1654,Z1654⟩,⟨Z2570,Z6029,Z2570,Z2570⟩,⟨Z3563,(R Z7178 u28 28),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36512 ok36512)
